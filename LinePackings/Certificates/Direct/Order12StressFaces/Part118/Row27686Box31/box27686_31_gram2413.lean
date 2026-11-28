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
private def box27686_31_gram2413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2412_left.bind (run row27686Orientation.signs 4 0x98a3a34143719240))).map Grid.toRows)
private def box27686_31_gram2413_run0 : Option (Grid 12) := box27686_31_gram2413_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2413_run0_eq : (box27686_31_gram2412_left.bind (run row27686Orientation.signs 4 0x98a3a34143719240)) = box27686_31_gram2413_run0 := by decide +kernel

private theorem box27686_31_gram2413_run : box27686_31_gram2412_left.bind (run row27686Orientation.signs 4 0x98a3a34143719240) = box27686_31_gram2413_run0 :=
  box27686_31_gram2413_run0_eq

private def box27686_31_gram2413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2413_run0 0 0 1 10 (153676122173985) false).map Grid.toRows)
private def box27686_31_gram2413_left : Option (Grid 12) := box27686_31_gram2413_leftRows.map Grid.ofRows
private theorem box27686_31_gram2413_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2413_run0 0 0 1 10 (153676122173985) false = box27686_31_gram2413_left := by decide +kernel

private def box27686_31_gram2413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2413_run0 0 0 1 10 (153676122173985) true).map Grid.toRows)
private def box27686_31_gram2413_right : Option (Grid 12) := box27686_31_gram2413_rightRows.map Grid.ofRows
private theorem box27686_31_gram2413_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2413_run0 0 0 1 10 (153676122173985) true = box27686_31_gram2413_right := by decide +kernel

private def box27686_31_gram2414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2413_left.bind (run row27686Orientation.signs 7 0x9840807384a787a38493a471a051))).map Grid.toRows)
private def box27686_31_gram2414_run0 : Option (Grid 12) := box27686_31_gram2414_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2414_run0_eq : (box27686_31_gram2413_left.bind (run row27686Orientation.signs 7 0x9840807384a787a38493a471a051)) = box27686_31_gram2414_run0 := by decide +kernel

private theorem box27686_31_gram2414_run : box27686_31_gram2413_left.bind (run row27686Orientation.signs 7 0x9840807384a787a38493a471a051) = box27686_31_gram2414_run0 :=
  box27686_31_gram2414_run0_eq

private def box27686_31_gram2414_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2414_run0 0 0 1 7 (-106546193237363) false).map Grid.toRows)
private def box27686_31_gram2414_left : Option (Grid 12) := box27686_31_gram2414_leftRows.map Grid.ofRows
private theorem box27686_31_gram2414_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2414_run0 0 0 1 7 (-106546193237363) false = box27686_31_gram2414_left := by decide +kernel

private def box27686_31_gram2414_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2414_run0 0 0 1 7 (-106546193237363) true).map Grid.toRows)
private def box27686_31_gram2414_right : Option (Grid 12) := box27686_31_gram2414_rightRows.map Grid.ofRows
private theorem box27686_31_gram2414_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2414_run0 0 0 1 7 (-106546193237363) true = box27686_31_gram2414_right := by decide +kernel

private def box27686_31_gram2415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2414_left.bind (run row27686Orientation.signs 13 0xa9835371a3414031984097408493807375a1a471847143717031))).map Grid.toRows)
private def box27686_31_gram2415_run0 : Option (Grid 12) := box27686_31_gram2415_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2415_run0_eq : (box27686_31_gram2414_left.bind (run row27686Orientation.signs 13 0xa9835371a3414031984097408493807375a1a471847143717031)) = box27686_31_gram2415_run0 := by decide +kernel

private theorem box27686_31_gram2415_run : box27686_31_gram2414_left.bind (run row27686Orientation.signs 13 0xa9835371a3414031984097408493807375a1a471847143717031) = box27686_31_gram2415_run0 :=
  box27686_31_gram2415_run0_eq

private def box27686_31_gram2415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2415_run0 0 0 3 7 (28094819297768) false).map Grid.toRows)
private def box27686_31_gram2415_left : Option (Grid 12) := box27686_31_gram2415_leftRows.map Grid.ofRows
private theorem box27686_31_gram2415_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2415_run0 0 0 3 7 (28094819297768) false = box27686_31_gram2415_left := by decide +kernel

private def box27686_31_gram2415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2415_run0 0 0 3 7 (28094819297768) true).map Grid.toRows)
private def box27686_31_gram2415_right : Option (Grid 12) := box27686_31_gram2415_rightRows.map Grid.ofRows
private theorem box27686_31_gram2415_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2415_run0 0 0 3 7 (28094819297768) true = box27686_31_gram2415_right := by decide +kernel

private def box27686_31_gram2416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2415_left.bind (run row27686Orientation.signs 32 0xa152a25152b6b573b273b732b3a9b7a8b265b573ba81b781a940b3a9b7a8b1988793b1938193ba8398739073a94097409140b3a9b3989873a273527391732173907340313270a940974097a387a3a073907343717031))).map Grid.toRows)
private def box27686_31_gram2416_run0 : Option (Grid 12) := box27686_31_gram2416_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2416_run0_eq : (box27686_31_gram2415_left.bind (run row27686Orientation.signs 32 0xa152a25152b6b573b273b732b3a9b7a8b265b573ba81b781a940b3a9b7a8b1988793b1938193ba8398739073a94097409140b3a9b3989873a273527391732173907340313270a940974097a387a3a073907343717031)) = box27686_31_gram2416_run0 := by decide +kernel

private def box27686_31_gram2416_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2416_run0.bind (run row27686Orientation.signs 11 0xa152a25152b6b573b273b732b3a9b7a8b265b573ba81))).map Grid.toRows)
private def box27686_31_gram2416_run32 : Option (Grid 12) := box27686_31_gram2416_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2416_run32_eq : (box27686_31_gram2416_run0.bind (run row27686Orientation.signs 11 0xa152a25152b6b573b273b732b3a9b7a8b265b573ba81)) = box27686_31_gram2416_run32 := by decide +kernel

private theorem box27686_31_gram2416_run : box27686_31_gram2415_left.bind (run row27686Orientation.signs 43 0xa152a25152b6b573b273b732b3a9b7a8b265b573ba81b781a940b3a9b7a8b1988793b1938193ba8398739073a94097409140b3a9b3989873a273527391732173907340313270a940974097a387a3a073907343717031) = box27686_31_gram2416_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0xa152a25152b6b573b273b732b3a9b7a8b265b573ba81b781a940b3a9b7a8b1988793b1938193ba8398739073a94097409140b3a9b3989873a273527391732173907340313270a940974097a387a3a073907343717031 box27686_31_gram2416_run0_eq (box27686_31_gram2416_run32_eq)

def box27686_31_gram2416 : Tree 12 := .close 43 0xa152a25152b6b573b273b732b3a9b7a8b265b573ba81b781a940b3a9b7a8b1988793b1938193ba8398739073a94097409140b3a9b3989873a273527391732173907340313270a940974097a387a3a073907343717031
private theorem box27686_31_gram2416_checked : box27686_31_gram2416.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2415_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2416_run (by decide +kernel)

private def box27686_31_gram2417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2415_right.bind (run row27686Orientation.signs 32 0x705275323251503132a052b6b26575a3b2a3b573a27352732173ba81b781537132a0b3a9b7a8b398b1988793b1938193ba839873a2739173a9409740b3a9b39897a387a375a390a3a9839873a073a34140313270a940974087a3a07390735371437132717031))).map Grid.toRows)
private def box27686_31_gram2417_run0 : Option (Grid 12) := box27686_31_gram2417_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2417_run0_eq : (box27686_31_gram2415_right.bind (run row27686Orientation.signs 32 0x705275323251503132a052b6b26575a3b2a3b573a27352732173ba81b781537132a0b3a9b7a8b398b1988793b1938193ba839873a2739173a9409740b3a9b39897a387a375a390a3a9839873a073a34140313270a940974087a3a07390735371437132717031)) = box27686_31_gram2417_run0 := by decide +kernel

private def box27686_31_gram2417_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2417_run0.bind (run row27686Orientation.signs 19 0x705275323251503132a052b6b26575a3b2a3b573a27352732173ba81b781537132a0b3a9b7a8))).map Grid.toRows)
private def box27686_31_gram2417_run32 : Option (Grid 12) := box27686_31_gram2417_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2417_run32_eq : (box27686_31_gram2417_run0.bind (run row27686Orientation.signs 19 0x705275323251503132a052b6b26575a3b2a3b573a27352732173ba81b781537132a0b3a9b7a8)) = box27686_31_gram2417_run32 := by decide +kernel

private theorem box27686_31_gram2417_run : box27686_31_gram2415_right.bind (run row27686Orientation.signs 51 0x705275323251503132a052b6b26575a3b2a3b573a27352732173ba81b781537132a0b3a9b7a8b398b1988793b1938193ba839873a2739173a9409740b3a9b39897a387a375a390a3a9839873a073a34140313270a940974087a3a07390735371437132717031) = box27686_31_gram2417_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x705275323251503132a052b6b26575a3b2a3b573a27352732173ba81b781537132a0b3a9b7a8b398b1988793b1938193ba839873a2739173a9409740b3a9b39897a387a375a390a3a9839873a073a34140313270a940974087a3a07390735371437132717031 box27686_31_gram2417_run0_eq (box27686_31_gram2417_run32_eq)

def box27686_31_gram2417 : Tree 12 := .close 51 0x705275323251503132a052b6b26575a3b2a3b573a27352732173ba81b781537132a0b3a9b7a8b398b1988793b1938193ba839873a2739173a9409740b3a9b39897a387a375a390a3a9839873a073a34140313270a940974087a3a07390735371437132717031
private theorem box27686_31_gram2417_checked : box27686_31_gram2417.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2415_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2417_run (by decide +kernel)

def box27686_31_gram2415 : Tree 12 := .split 13 0xa9835371a3414031984097408493807375a1a471847143717031 3 7 (28094819297768) box27686_31_gram2416 box27686_31_gram2417
private theorem box27686_31_gram2415_checked : box27686_31_gram2415.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2414_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2415_run box27686_31_gram2415_left_eq box27686_31_gram2415_right_eq box27686_31_gram2416_checked box27686_31_gram2417_checked

private def box27686_31_gram2418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2414_right.bind (run row27686Orientation.signs 7 0x53719840849375a1a47184716371))).map Grid.toRows)
private def box27686_31_gram2418_run0 : Option (Grid 12) := box27686_31_gram2418_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2418_run0_eq : (box27686_31_gram2414_right.bind (run row27686Orientation.signs 7 0x53719840849375a1a47184716371)) = box27686_31_gram2418_run0 := by decide +kernel

private theorem box27686_31_gram2418_run : box27686_31_gram2414_right.bind (run row27686Orientation.signs 7 0x53719840849375a1a47184716371) = box27686_31_gram2418_run0 :=
  box27686_31_gram2418_run0_eq

private def box27686_31_gram2418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2418_run0 0 0 3 7 (28094819297768) false).map Grid.toRows)
private def box27686_31_gram2418_left : Option (Grid 12) := box27686_31_gram2418_leftRows.map Grid.ofRows
private theorem box27686_31_gram2418_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2418_run0 0 0 3 7 (28094819297768) false = box27686_31_gram2418_left := by decide +kernel

private def box27686_31_gram2418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2418_run0 0 0 3 7 (28094819297768) true).map Grid.toRows)
private def box27686_31_gram2418_right : Option (Grid 12) := box27686_31_gram2418_rightRows.map Grid.ofRows
private theorem box27686_31_gram2418_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2418_run0 0 0 3 7 (28094819297768) true = box27686_31_gram2418_right := by decide +kernel

private def box27686_31_gram2419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2418_left.bind (run row27686Orientation.signs 9 0x217332a0a0736372a3414031327043717031))).map Grid.toRows)
private def box27686_31_gram2419_run0 : Option (Grid 12) := box27686_31_gram2419_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2419_run0_eq : (box27686_31_gram2418_left.bind (run row27686Orientation.signs 9 0x217332a0a0736372a3414031327043717031)) = box27686_31_gram2419_run0 := by decide +kernel

private theorem box27686_31_gram2419_run : box27686_31_gram2418_left.bind (run row27686Orientation.signs 9 0x217332a0a0736372a3414031327043717031) = box27686_31_gram2419_run0 :=
  box27686_31_gram2419_run0_eq

private def box27686_31_gram2419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2419_run0 0 0 1 10 (148073848626440) false).map Grid.toRows)
private def box27686_31_gram2419_left : Option (Grid 12) := box27686_31_gram2419_leftRows.map Grid.ofRows
private theorem box27686_31_gram2419_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2419_run0 0 0 1 10 (148073848626440) false = box27686_31_gram2419_left := by decide +kernel

private def box27686_31_gram2419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2419_run0 0 0 1 10 (148073848626440) true).map Grid.toRows)
private def box27686_31_gram2419_right : Option (Grid 12) := box27686_31_gram2419_rightRows.map Grid.ofRows
private theorem box27686_31_gram2419_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2419_run0 0 0 1 10 (148073848626440) true = box27686_31_gram2419_right := by decide +kernel

private def box27686_31_gram2420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2419_left.bind (run row27686Orientation.signs 32 0x52b6b265b2a3ba73b573b781b7a8b398b19898a38793b1938193ba839873a2735273917332a0a9409740b39887a390a3a9839873a341a940974087a375a1a471a051a341))).map Grid.toRows)
private def box27686_31_gram2420_run0 : Option (Grid 12) := box27686_31_gram2420_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2420_run0_eq : (box27686_31_gram2419_left.bind (run row27686Orientation.signs 32 0x52b6b265b2a3ba73b573b781b7a8b398b19898a38793b1938193ba839873a2735273917332a0a9409740b39887a390a3a9839873a341a940974087a375a1a471a051a341)) = box27686_31_gram2420_run0 := by decide +kernel

private def box27686_31_gram2420_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2420_run0.bind (run row27686Orientation.signs 2 0x52b6b265))).map Grid.toRows)
private def box27686_31_gram2420_run32 : Option (Grid 12) := box27686_31_gram2420_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2420_run32_eq : (box27686_31_gram2420_run0.bind (run row27686Orientation.signs 2 0x52b6b265)) = box27686_31_gram2420_run32 := by decide +kernel

private theorem box27686_31_gram2420_run : box27686_31_gram2419_left.bind (run row27686Orientation.signs 34 0x52b6b265b2a3ba73b573b781b7a8b398b19898a38793b1938193ba839873a2735273917332a0a9409740b39887a390a3a9839873a341a940974087a375a1a471a051a341) = box27686_31_gram2420_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x52b6b265b2a3ba73b573b781b7a8b398b19898a38793b1938193ba839873a2735273917332a0a9409740b39887a390a3a9839873a341a940974087a375a1a471a051a341 box27686_31_gram2420_run0_eq (box27686_31_gram2420_run32_eq)

def box27686_31_gram2420 : Tree 12 := .close 34 0x52b6b265b2a3ba73b573b781b7a8b398b19898a38793b1938193ba839873a2735273917332a0a9409740b39887a390a3a9839873a341a940974087a375a1a471a051a341
private theorem box27686_31_gram2420_checked : box27686_31_gram2420.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2419_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2420_run (by decide +kernel)

private def box27686_31_gram2421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2419_right.bind (run row27686Orientation.signs 32 0x976276919671926196b861a59671a62186217621974086b961a596a392a390a381939873917376a29671a621632192a0a9409740914061a5a62161a590a3a62161a5827391732173a621a940974087a3a2736152a34132a0a6755273a073765375a1a471a051a341))).map Grid.toRows)
private def box27686_31_gram2421_run0 : Option (Grid 12) := box27686_31_gram2421_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2421_run0_eq : (box27686_31_gram2419_right.bind (run row27686Orientation.signs 32 0x976276919671926196b861a59671a62186217621974086b961a596a392a390a381939873917376a29671a621632192a0a9409740914061a5a62161a590a3a62161a5827391732173a621a940974087a3a2736152a34132a0a6755273a073765375a1a471a051a341)) = box27686_31_gram2421_run0 := by decide +kernel

private def box27686_31_gram2421_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2421_run0.bind (run row27686Orientation.signs 20 0x976276919671926196b861a59671a62186217621974086b961a596a392a390a381939873917376a2))).map Grid.toRows)
private def box27686_31_gram2421_run32 : Option (Grid 12) := box27686_31_gram2421_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2421_run32_eq : (box27686_31_gram2421_run0.bind (run row27686Orientation.signs 20 0x976276919671926196b861a59671a62186217621974086b961a596a392a390a381939873917376a2)) = box27686_31_gram2421_run32 := by decide +kernel

private theorem box27686_31_gram2421_run : box27686_31_gram2419_right.bind (run row27686Orientation.signs 52 0x976276919671926196b861a59671a62186217621974086b961a596a392a390a381939873917376a29671a621632192a0a9409740914061a5a62161a590a3a62161a5827391732173a621a940974087a3a2736152a34132a0a6755273a073765375a1a471a051a341) = box27686_31_gram2421_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x976276919671926196b861a59671a62186217621974086b961a596a392a390a381939873917376a29671a621632192a0a9409740914061a5a62161a590a3a62161a5827391732173a621a940974087a3a2736152a34132a0a6755273a073765375a1a471a051a341 box27686_31_gram2421_run0_eq (box27686_31_gram2421_run32_eq)

def box27686_31_gram2421 : Tree 12 := .close 52 0x976276919671926196b861a59671a62186217621974086b961a596a392a390a381939873917376a29671a621632192a0a9409740914061a5a62161a590a3a62161a5827391732173a621a940974087a3a2736152a34132a0a6755273a073765375a1a471a051a341
private theorem box27686_31_gram2421_checked : box27686_31_gram2421.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2419_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2421_run (by decide +kernel)

def box27686_31_gram2419 : Tree 12 := .split 9 0x217332a0a0736372a3414031327043717031 1 10 (148073848626440) box27686_31_gram2420 box27686_31_gram2421
private theorem box27686_31_gram2419_checked : box27686_31_gram2419.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2418_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2419_run box27686_31_gram2419_left_eq box27686_31_gram2419_right_eq box27686_31_gram2420_checked box27686_31_gram2421_checked

private def box27686_31_gram2422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2418_right.bind (run row27686Orientation.signs 19 0xb398987397408793907332a0974087a32173a0739073a3414031327097406371537143717031))).map Grid.toRows)
private def box27686_31_gram2422_run0 : Option (Grid 12) := box27686_31_gram2422_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2422_run0_eq : (box27686_31_gram2418_right.bind (run row27686Orientation.signs 19 0xb398987397408793907332a0974087a32173a0739073a3414031327097406371537143717031)) = box27686_31_gram2422_run0 := by decide +kernel

private theorem box27686_31_gram2422_run : box27686_31_gram2418_right.bind (run row27686Orientation.signs 19 0xb398987397408793907332a0974087a32173a0739073a3414031327097406371537143717031) = box27686_31_gram2422_run0 :=
  box27686_31_gram2422_run0_eq

private def box27686_31_gram2422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2422_run0 0 0 1 10 (148073848626440) false).map Grid.toRows)
private def box27686_31_gram2422_left : Option (Grid 12) := box27686_31_gram2422_leftRows.map Grid.ofRows
private theorem box27686_31_gram2422_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2422_run0 0 0 1 10 (148073848626440) false = box27686_31_gram2422_left := by decide +kernel

private def box27686_31_gram2422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2422_run0 0 0 1 10 (148073848626440) true).map Grid.toRows)
private def box27686_31_gram2422_right : Option (Grid 12) := box27686_31_gram2422_rightRows.map Grid.ofRows
private theorem box27686_31_gram2422_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2422_run0 0 0 1 10 (148073848626440) true = box27686_31_gram2422_right := by decide +kernel

private def box27686_31_gram2423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2422_left.bind (run row27686Orientation.signs 25 0x52b6b265b2a3b573a2735273ba81b781b398b198b79498a397a3b1938193a98398739173a341a940914087a3a471a051a341))).map Grid.toRows)
private def box27686_31_gram2423_run0 : Option (Grid 12) := box27686_31_gram2423_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2423_run0_eq : (box27686_31_gram2422_left.bind (run row27686Orientation.signs 25 0x52b6b265b2a3b573a2735273ba81b781b398b198b79498a397a3b1938193a98398739173a341a940914087a3a471a051a341)) = box27686_31_gram2423_run0 := by decide +kernel

private theorem box27686_31_gram2423_run : box27686_31_gram2422_left.bind (run row27686Orientation.signs 25 0x52b6b265b2a3b573a2735273ba81b781b398b198b79498a397a3b1938193a98398739173a341a940914087a3a471a051a341) = box27686_31_gram2423_run0 :=
  box27686_31_gram2423_run0_eq

def box27686_31_gram2423 : Tree 12 := .close 25 0x52b6b265b2a3b573a2735273ba81b781b398b198b79498a397a3b1938193a98398739173a341a940914087a3a471a051a341
private theorem box27686_31_gram2423_checked : box27686_31_gram2423.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2422_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2423_run (by decide +kernel)

private def box27686_31_gram2424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2422_right.bind (run row27686Orientation.signs 32 0x9762964264a17691926196316431632163a996b861a596a3a6218621632142a086b961a596a392a381939873827391734231a621632132a0a9409740914064a561a590a3a27321736372a62192a032a0a94061a5a62187a3a983a27321736152a34132a0a675a2735273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_31_gram2424_run0 : Option (Grid 12) := box27686_31_gram2424_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2424_run0_eq : (box27686_31_gram2422_right.bind (run row27686Orientation.signs 32 0x9762964264a17691926196316431632163a996b861a596a3a6218621632142a086b961a596a392a381939873827391734231a621632132a0a9409740914064a561a590a3a27321736372a62192a032a0a94061a5a62187a3a983a27321736152a34132a0a675a2735273a07375a1a471a051a341)) = box27686_31_gram2424_run0 := by decide +kernel

private def box27686_31_gram2424_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2424_run0.bind (run row27686Orientation.signs 26 0x9762964264a17691926196316431632163a996b861a596a3a6218621632142a086b961a596a392a381939873827391734231a621))).map Grid.toRows)
private def box27686_31_gram2424_run32 : Option (Grid 12) := box27686_31_gram2424_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2424_run32_eq : (box27686_31_gram2424_run0.bind (run row27686Orientation.signs 26 0x9762964264a17691926196316431632163a996b861a596a3a6218621632142a086b961a596a392a381939873827391734231a621)) = box27686_31_gram2424_run32 := by decide +kernel

private theorem box27686_31_gram2424_run : box27686_31_gram2422_right.bind (run row27686Orientation.signs 58 0x9762964264a17691926196316431632163a996b861a596a3a6218621632142a086b961a596a392a381939873827391734231a621632132a0a9409740914064a561a590a3a27321736372a62192a032a0a94061a5a62187a3a983a27321736152a34132a0a675a2735273a07375a1a471a051a341) = box27686_31_gram2424_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x9762964264a17691926196316431632163a996b861a596a3a6218621632142a086b961a596a392a381939873827391734231a621632132a0a9409740914064a561a590a3a27321736372a62192a032a0a94061a5a62187a3a983a27321736152a34132a0a675a2735273a07375a1a471a051a341 box27686_31_gram2424_run0_eq (box27686_31_gram2424_run32_eq)

def box27686_31_gram2424 : Tree 12 := .close 58 0x9762964264a17691926196316431632163a996b861a596a3a6218621632142a086b961a596a392a381939873827391734231a621632132a0a9409740914064a561a590a3a27321736372a62192a032a0a94061a5a62187a3a983a27321736152a34132a0a675a2735273a07375a1a471a051a341
private theorem box27686_31_gram2424_checked : box27686_31_gram2424.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2422_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2424_run (by decide +kernel)

def box27686_31_gram2422 : Tree 12 := .split 19 0xb398987397408793907332a0974087a32173a0739073a3414031327097406371537143717031 1 10 (148073848626440) box27686_31_gram2423 box27686_31_gram2424
private theorem box27686_31_gram2422_checked : box27686_31_gram2422.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2418_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2422_run box27686_31_gram2422_left_eq box27686_31_gram2422_right_eq box27686_31_gram2423_checked box27686_31_gram2424_checked

def box27686_31_gram2418 : Tree 12 := .split 7 0x53719840849375a1a47184716371 3 7 (28094819297768) box27686_31_gram2419 box27686_31_gram2422
private theorem box27686_31_gram2418_checked : box27686_31_gram2418.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2414_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2418_run box27686_31_gram2418_left_eq box27686_31_gram2418_right_eq box27686_31_gram2419_checked box27686_31_gram2422_checked

def box27686_31_gram2414 : Tree 12 := .split 7 0x9840807384a787a38493a471a051 1 7 (-106546193237363) box27686_31_gram2415 box27686_31_gram2418
private theorem box27686_31_gram2414_checked : box27686_31_gram2414.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2413_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2414_run box27686_31_gram2414_left_eq box27686_31_gram2414_right_eq box27686_31_gram2415_checked box27686_31_gram2418_checked

private def box27686_31_gram2425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2413_right.bind (run row27686Orientation.signs 14 0x984080a38493a073a34184a743a798a387a382a180a1a471a051a341))).map Grid.toRows)
private def box27686_31_gram2425_run0 : Option (Grid 12) := box27686_31_gram2425_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2425_run0_eq : (box27686_31_gram2413_right.bind (run row27686Orientation.signs 14 0x984080a38493a073a34184a743a798a387a382a180a1a471a051a341)) = box27686_31_gram2425_run0 := by decide +kernel

private theorem box27686_31_gram2425_run : box27686_31_gram2413_right.bind (run row27686Orientation.signs 14 0x984080a38493a073a34184a743a798a387a382a180a1a471a051a341) = box27686_31_gram2425_run0 :=
  box27686_31_gram2425_run0_eq

private def box27686_31_gram2425_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2425_run0 0 0 1 7 (-106546193237363) false).map Grid.toRows)
private def box27686_31_gram2425_left : Option (Grid 12) := box27686_31_gram2425_leftRows.map Grid.ofRows
private theorem box27686_31_gram2425_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2425_run0 0 0 1 7 (-106546193237363) false = box27686_31_gram2425_left := by decide +kernel

private def box27686_31_gram2425_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2425_run0 0 0 1 7 (-106546193237363) true).map Grid.toRows)
private def box27686_31_gram2425_right : Option (Grid 12) := box27686_31_gram2425_rightRows.map Grid.ofRows
private theorem box27686_31_gram2425_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2425_run0 0 0 1 7 (-106546193237363) true = box27686_31_gram2425_right := by decide +kernel

private def box27686_31_gram2426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2425_left.bind (run row27686Orientation.signs 24 0xa27332a0a27332a0a27332a0b3989873a27332a09740b3a887a375a390a3a2735371a3414031a94075a3a47143717031))).map Grid.toRows)
private def box27686_31_gram2426_run0 : Option (Grid 12) := box27686_31_gram2426_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2426_run0_eq : (box27686_31_gram2425_left.bind (run row27686Orientation.signs 24 0xa27332a0a27332a0a27332a0b3989873a27332a09740b3a887a375a390a3a2735371a3414031a94075a3a47143717031)) = box27686_31_gram2426_run0 := by decide +kernel

private theorem box27686_31_gram2426_run : box27686_31_gram2425_left.bind (run row27686Orientation.signs 24 0xa27332a0a27332a0a27332a0b3989873a27332a09740b3a887a375a390a3a2735371a3414031a94075a3a47143717031) = box27686_31_gram2426_run0 :=
  box27686_31_gram2426_run0_eq

private def box27686_31_gram2426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2426_run0 0 0 3 7 (28094819297768) false).map Grid.toRows)
private def box27686_31_gram2426_left : Option (Grid 12) := box27686_31_gram2426_leftRows.map Grid.ofRows
private theorem box27686_31_gram2426_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2426_run0 0 0 3 7 (28094819297768) false = box27686_31_gram2426_left := by decide +kernel

private def box27686_31_gram2426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2426_run0 0 0 3 7 (28094819297768) true).map Grid.toRows)
private def box27686_31_gram2426_right : Option (Grid 12) := box27686_31_gram2426_rightRows.map Grid.ofRows
private theorem box27686_31_gram2426_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2426_run0 0 0 3 7 (28094819297768) true = box27686_31_gram2426_right := by decide +kernel

private def box27686_31_gram2427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2426_left.bind (run row27686Orientation.signs 29 0x52b6b573b2735273b73232a0b397b265b573a273b7a8b398879398735273ba81b78132a09740b19887a38793b193819398739173a07390737031))).map Grid.toRows)
private def box27686_31_gram2427_run0 : Option (Grid 12) := box27686_31_gram2427_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2427_run0_eq : (box27686_31_gram2426_left.bind (run row27686Orientation.signs 29 0x52b6b573b2735273b73232a0b397b265b573a273b7a8b398879398735273ba81b78132a09740b19887a38793b193819398739173a07390737031)) = box27686_31_gram2427_run0 := by decide +kernel

private theorem box27686_31_gram2427_run : box27686_31_gram2426_left.bind (run row27686Orientation.signs 29 0x52b6b573b2735273b73232a0b397b265b573a273b7a8b398879398735273ba81b78132a09740b19887a38793b193819398739173a07390737031) = box27686_31_gram2427_run0 :=
  box27686_31_gram2427_run0_eq

def box27686_31_gram2427 : Tree 12 := .close 29 0x52b6b573b2735273b73232a0b397b265b573a273b7a8b398879398735273ba81b78132a09740b19887a38793b193819398739173a07390737031
private theorem box27686_31_gram2427_checked : box27686_31_gram2427.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2426_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2427_run (by decide +kernel)

private def box27686_31_gram2428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2426_right.bind (run row27686Orientation.signs 32 0xb753b562b732b26132a0b2a8b198b39752b691a561a5a675b175b26581939873b5739573a2738273527391732173ba81b78153718271a62132a0a94097409140b7a8b2a8b398b19891a5b18487a375a370a38793819398739573a273827391732173a0736152ba815371a341403132a0a9409740b19887a375a38493b19381939873a273527391732173a073907391435371437132717531703132a0))).map Grid.toRows)
private def box27686_31_gram2428_run0 : Option (Grid 12) := box27686_31_gram2428_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2428_run0_eq : (box27686_31_gram2426_right.bind (run row27686Orientation.signs 32 0xb753b562b732b26132a0b2a8b198b39752b691a561a5a675b175b26581939873b5739573a2738273527391732173ba81b78153718271a62132a0a94097409140b7a8b2a8b398b19891a5b18487a375a370a38793819398739573a273827391732173a0736152ba815371a341403132a0a9409740b19887a375a38493b19381939873a273527391732173a073907391435371437132717531703132a0)) = box27686_31_gram2428_run0 := by decide +kernel

private def box27686_31_gram2428_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2428_run0.bind (run row27686Orientation.signs 32 0xb753b562b732b26132a0b2a8b198b39752b691a561a5a675b175b26581939873b5739573a2738273527391732173ba81b78153718271a62132a0a94097409140b7a8b2a8b398b19891a5b18487a375a370a38793819398739573a273))).map Grid.toRows)
private def box27686_31_gram2428_run32 : Option (Grid 12) := box27686_31_gram2428_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2428_run32_eq : (box27686_31_gram2428_run0.bind (run row27686Orientation.signs 32 0xb753b562b732b26132a0b2a8b198b39752b691a561a5a675b175b26581939873b5739573a2738273527391732173ba81b78153718271a62132a0a94097409140b7a8b2a8b398b19891a5b18487a375a370a38793819398739573a273)) = box27686_31_gram2428_run32 := by decide +kernel

private def box27686_31_gram2428_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2428_run32.bind (run row27686Orientation.signs 14 0xb753b562b732b26132a0b2a8b198b39752b691a561a5a675b175b265))).map Grid.toRows)
private def box27686_31_gram2428_run64 : Option (Grid 12) := box27686_31_gram2428_run64Rows.map Grid.ofRows
private theorem box27686_31_gram2428_run64_eq : (box27686_31_gram2428_run32.bind (run row27686Orientation.signs 14 0xb753b562b732b26132a0b2a8b198b39752b691a561a5a675b175b265)) = box27686_31_gram2428_run64 := by decide +kernel

private theorem box27686_31_gram2428_run : box27686_31_gram2426_right.bind (run row27686Orientation.signs 78 0xb753b562b732b26132a0b2a8b198b39752b691a561a5a675b175b26581939873b5739573a2738273527391732173ba81b78153718271a62132a0a94097409140b7a8b2a8b398b19891a5b18487a375a370a38793819398739573a273827391732173a0736152ba815371a341403132a0a9409740b19887a375a38493b19381939873a273527391732173a073907391435371437132717531703132a0) = box27686_31_gram2428_run64 :=
  run_from_eq row27686Orientation.signs 32 46 0xb753b562b732b26132a0b2a8b198b39752b691a561a5a675b175b26581939873b5739573a2738273527391732173ba81b78153718271a62132a0a94097409140b7a8b2a8b398b19891a5b18487a375a370a38793819398739573a273827391732173a0736152ba815371a341403132a0a9409740b19887a375a38493b19381939873a273527391732173a073907391435371437132717531703132a0 box27686_31_gram2428_run0_eq (run_from_eq row27686Orientation.signs 32 14 0xb753b562b732b26132a0b2a8b198b39752b691a561a5a675b175b26581939873b5739573a2738273527391732173ba81b78153718271a62132a0a94097409140b7a8b2a8b398b19891a5b18487a375a370a38793819398739573a273 box27686_31_gram2428_run32_eq (box27686_31_gram2428_run64_eq))

def box27686_31_gram2428 : Tree 12 := .close 78 0xb753b562b732b26132a0b2a8b198b39752b691a561a5a675b175b26581939873b5739573a2738273527391732173ba81b78153718271a62132a0a94097409140b7a8b2a8b398b19891a5b18487a375a370a38793819398739573a273827391732173a0736152ba815371a341403132a0a9409740b19887a375a38493b19381939873a273527391732173a073907391435371437132717531703132a0
private theorem box27686_31_gram2428_checked : box27686_31_gram2428.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2426_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2428_run (by decide +kernel)

def box27686_31_gram2426 : Tree 12 := .split 24 0xa27332a0a27332a0a27332a0b3989873a27332a09740b3a887a375a390a3a2735371a3414031a94075a3a47143717031 3 7 (28094819297768) box27686_31_gram2427 box27686_31_gram2428
private theorem box27686_31_gram2426_checked : box27686_31_gram2426.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2425_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2426_run box27686_31_gram2426_left_eq box27686_31_gram2426_right_eq box27686_31_gram2427_checked box27686_31_gram2428_checked

private def box27686_31_gram2429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2425_right.bind (run row27686Orientation.signs 19 0x9140b3a8b3989873974087a381a390a3a94090a3a0735371a3414031a94075a1a47143717031))).map Grid.toRows)
private def box27686_31_gram2429_run0 : Option (Grid 12) := box27686_31_gram2429_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2429_run0_eq : (box27686_31_gram2425_right.bind (run row27686Orientation.signs 19 0x9140b3a8b3989873974087a381a390a3a94090a3a0735371a3414031a94075a1a47143717031)) = box27686_31_gram2429_run0 := by decide +kernel

private theorem box27686_31_gram2429_run : box27686_31_gram2425_right.bind (run row27686Orientation.signs 19 0x9140b3a8b3989873974087a381a390a3a94090a3a0735371a3414031a94075a1a47143717031) = box27686_31_gram2429_run0 :=
  box27686_31_gram2429_run0_eq

private def box27686_31_gram2429_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2429_run0 0 0 3 7 (28094819297768) false).map Grid.toRows)
private def box27686_31_gram2429_left : Option (Grid 12) := box27686_31_gram2429_leftRows.map Grid.ofRows
private theorem box27686_31_gram2429_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2429_run0 0 0 3 7 (28094819297768) false = box27686_31_gram2429_left := by decide +kernel

private def box27686_31_gram2429_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2429_run0 0 0 3 7 (28094819297768) true).map Grid.toRows)
private def box27686_31_gram2429_right : Option (Grid 12) := box27686_31_gram2429_rightRows.map Grid.ofRows
private theorem box27686_31_gram2429_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2429_run0 0 0 3 7 (28094819297768) true = box27686_31_gram2429_right := by decide +kernel

private def box27686_31_gram2430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2429_left.bind (run row27686Orientation.signs 32 0xa15252b6b573a27352732173b792b5625371a34192a0a9409740b2a8b39752b6b26592a390a3b57382735273b79292a0a9409740a9b8b7a8b2a8b398b26592a390a39873b573a273ba81b781403132a0a9409740b7a8b3a8b398b19843a787a375a381a390a3b1939873827352739173a073ba81a341403132a03270a9409740b39887a375a3b1939873914343717031))).map Grid.toRows)
private def box27686_31_gram2430_run0 : Option (Grid 12) := box27686_31_gram2430_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2430_run0_eq : (box27686_31_gram2429_left.bind (run row27686Orientation.signs 32 0xa15252b6b573a27352732173b792b5625371a34192a0a9409740b2a8b39752b6b26592a390a3b57382735273b79292a0a9409740a9b8b7a8b2a8b398b26592a390a39873b573a273ba81b781403132a0a9409740b7a8b3a8b398b19843a787a375a381a390a3b1939873827352739173a073ba81a341403132a03270a9409740b39887a375a3b1939873914343717031)) = box27686_31_gram2430_run0 := by decide +kernel

private def box27686_31_gram2430_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2430_run0.bind (run row27686Orientation.signs 32 0xa15252b6b573a27352732173b792b5625371a34192a0a9409740b2a8b39752b6b26592a390a3b57382735273b79292a0a9409740a9b8b7a8b2a8b398b26592a390a39873b573a273ba81b781403132a0))).map Grid.toRows)
private def box27686_31_gram2430_run32 : Option (Grid 12) := box27686_31_gram2430_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2430_run32_eq : (box27686_31_gram2430_run0.bind (run row27686Orientation.signs 32 0xa15252b6b573a27352732173b792b5625371a34192a0a9409740b2a8b39752b6b26592a390a3b57382735273b79292a0a9409740a9b8b7a8b2a8b398b26592a390a39873b573a273ba81b781403132a0)) = box27686_31_gram2430_run32 := by decide +kernel

private def box27686_31_gram2430_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2430_run32.bind (run row27686Orientation.signs 8 0xa15252b6b573a27352732173b792b562))).map Grid.toRows)
private def box27686_31_gram2430_run64 : Option (Grid 12) := box27686_31_gram2430_run64Rows.map Grid.ofRows
private theorem box27686_31_gram2430_run64_eq : (box27686_31_gram2430_run32.bind (run row27686Orientation.signs 8 0xa15252b6b573a27352732173b792b562)) = box27686_31_gram2430_run64 := by decide +kernel

private theorem box27686_31_gram2430_run : box27686_31_gram2429_left.bind (run row27686Orientation.signs 72 0xa15252b6b573a27352732173b792b5625371a34192a0a9409740b2a8b39752b6b26592a390a3b57382735273b79292a0a9409740a9b8b7a8b2a8b398b26592a390a39873b573a273ba81b781403132a0a9409740b7a8b3a8b398b19843a787a375a381a390a3b1939873827352739173a073ba81a341403132a03270a9409740b39887a375a3b1939873914343717031) = box27686_31_gram2430_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0xa15252b6b573a27352732173b792b5625371a34192a0a9409740b2a8b39752b6b26592a390a3b57382735273b79292a0a9409740a9b8b7a8b2a8b398b26592a390a39873b573a273ba81b781403132a0a9409740b7a8b3a8b398b19843a787a375a381a390a3b1939873827352739173a073ba81a341403132a03270a9409740b39887a375a3b1939873914343717031 box27686_31_gram2430_run0_eq (run_from_eq row27686Orientation.signs 32 8 0xa15252b6b573a27352732173b792b5625371a34192a0a9409740b2a8b39752b6b26592a390a3b57382735273b79292a0a9409740a9b8b7a8b2a8b398b26592a390a39873b573a273ba81b781403132a0 box27686_31_gram2430_run32_eq (box27686_31_gram2430_run64_eq))

def box27686_31_gram2430 : Tree 12 := .close 72 0xa15252b6b573a27352732173b792b5625371a34192a0a9409740b2a8b39752b6b26592a390a3b57382735273b79292a0a9409740a9b8b7a8b2a8b398b26592a390a39873b573a273ba81b781403132a0a9409740b7a8b3a8b398b19843a787a375a381a390a3b1939873827352739173a073ba81a341403132a03270a9409740b39887a375a3b1939873914343717031
private theorem box27686_31_gram2430_checked : box27686_31_gram2430.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2429_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2430_run (by decide +kernel)

private def box27686_31_gram2431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2429_right.bind (run row27686Orientation.signs 32 0x52b6b573b562b352b732b261b7a8b2a8b198b39752b661a5b17581939873b57352739173a653b792b16263526152ba81537197409140b7a8b2a8b198b39752b6a675b26575a392a390a3b5739173b792ba81b7a8b2a8b398b198b26581939873b573a27382735273ba81b7815371a341403192a032a0a94097409140b7a8b3a8b398b19843a787a375a392a390a3b19381939873a27391732173a073a940974091406372ba815371a341403132a03270b39843a787a375a3b1939873a073914343717031))).map Grid.toRows)
private def box27686_31_gram2431_run0 : Option (Grid 12) := box27686_31_gram2431_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2431_run0_eq : (box27686_31_gram2429_right.bind (run row27686Orientation.signs 32 0x52b6b573b562b352b732b261b7a8b2a8b198b39752b661a5b17581939873b57352739173a653b792b16263526152ba81537197409140b7a8b2a8b198b39752b6a675b26575a392a390a3b5739173b792ba81b7a8b2a8b398b198b26581939873b573a27382735273ba81b7815371a341403192a032a0a94097409140b7a8b3a8b398b19843a787a375a392a390a3b19381939873a27391732173a073a940974091406372ba815371a341403132a03270b39843a787a375a3b1939873a073914343717031)) = box27686_31_gram2431_run0 := by decide +kernel

private def box27686_31_gram2431_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2431_run0.bind (run row27686Orientation.signs 32 0x52b6b573b562b352b732b261b7a8b2a8b198b39752b661a5b17581939873b57352739173a653b792b16263526152ba81537197409140b7a8b2a8b198b39752b6a675b26575a392a390a3b5739173b792ba81b7a8b2a8b398b198b26581939873b573a27382735273ba81b7815371a341403192a032a0a94097409140b7a8b3a8b398b198))).map Grid.toRows)
private def box27686_31_gram2431_run32 : Option (Grid 12) := box27686_31_gram2431_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2431_run32_eq : (box27686_31_gram2431_run0.bind (run row27686Orientation.signs 32 0x52b6b573b562b352b732b261b7a8b2a8b198b39752b661a5b17581939873b57352739173a653b792b16263526152ba81537197409140b7a8b2a8b198b39752b6a675b26575a392a390a3b5739173b792ba81b7a8b2a8b398b198b26581939873b573a27382735273ba81b7815371a341403192a032a0a94097409140b7a8b3a8b398b198)) = box27686_31_gram2431_run32 := by decide +kernel

private def box27686_31_gram2431_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2431_run32.bind (run row27686Orientation.signs 32 0x52b6b573b562b352b732b261b7a8b2a8b198b39752b661a5b17581939873b57352739173a653b792b16263526152ba81537197409140b7a8b2a8b198b39752b6a675b265))).map Grid.toRows)
private def box27686_31_gram2431_run64 : Option (Grid 12) := box27686_31_gram2431_run64Rows.map Grid.ofRows
private theorem box27686_31_gram2431_run64_eq : (box27686_31_gram2431_run32.bind (run row27686Orientation.signs 32 0x52b6b573b562b352b732b261b7a8b2a8b198b39752b661a5b17581939873b57352739173a653b792b16263526152ba81537197409140b7a8b2a8b198b39752b6a675b265)) = box27686_31_gram2431_run64 := by decide +kernel

private def box27686_31_gram2431_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2431_run64.bind (run row27686Orientation.signs 2 0x52b6b573))).map Grid.toRows)
private def box27686_31_gram2431_run96 : Option (Grid 12) := box27686_31_gram2431_run96Rows.map Grid.ofRows
private theorem box27686_31_gram2431_run96_eq : (box27686_31_gram2431_run64.bind (run row27686Orientation.signs 2 0x52b6b573)) = box27686_31_gram2431_run96 := by decide +kernel

private theorem box27686_31_gram2431_run : box27686_31_gram2429_right.bind (run row27686Orientation.signs 98 0x52b6b573b562b352b732b261b7a8b2a8b198b39752b661a5b17581939873b57352739173a653b792b16263526152ba81537197409140b7a8b2a8b198b39752b6a675b26575a392a390a3b5739173b792ba81b7a8b2a8b398b198b26581939873b573a27382735273ba81b7815371a341403192a032a0a94097409140b7a8b3a8b398b19843a787a375a392a390a3b19381939873a27391732173a073a940974091406372ba815371a341403132a03270b39843a787a375a3b1939873a073914343717031) = box27686_31_gram2431_run96 :=
  run_from_eq row27686Orientation.signs 32 66 0x52b6b573b562b352b732b261b7a8b2a8b198b39752b661a5b17581939873b57352739173a653b792b16263526152ba81537197409140b7a8b2a8b198b39752b6a675b26575a392a390a3b5739173b792ba81b7a8b2a8b398b198b26581939873b573a27382735273ba81b7815371a341403192a032a0a94097409140b7a8b3a8b398b19843a787a375a392a390a3b19381939873a27391732173a073a940974091406372ba815371a341403132a03270b39843a787a375a3b1939873a073914343717031 box27686_31_gram2431_run0_eq (run_from_eq row27686Orientation.signs 32 34 0x52b6b573b562b352b732b261b7a8b2a8b198b39752b661a5b17581939873b57352739173a653b792b16263526152ba81537197409140b7a8b2a8b198b39752b6a675b26575a392a390a3b5739173b792ba81b7a8b2a8b398b198b26581939873b573a27382735273ba81b7815371a341403192a032a0a94097409140b7a8b3a8b398b198 box27686_31_gram2431_run32_eq (run_from_eq row27686Orientation.signs 32 2 0x52b6b573b562b352b732b261b7a8b2a8b198b39752b661a5b17581939873b57352739173a653b792b16263526152ba81537197409140b7a8b2a8b198b39752b6a675b265 box27686_31_gram2431_run64_eq (box27686_31_gram2431_run96_eq)))

def box27686_31_gram2431 : Tree 12 := .close 98 0x52b6b573b562b352b732b261b7a8b2a8b198b39752b661a5b17581939873b57352739173a653b792b16263526152ba81537197409140b7a8b2a8b198b39752b6a675b26575a392a390a3b5739173b792ba81b7a8b2a8b398b198b26581939873b573a27382735273ba81b7815371a341403192a032a0a94097409140b7a8b3a8b398b19843a787a375a392a390a3b19381939873a27391732173a073a940974091406372ba815371a341403132a03270b39843a787a375a3b1939873a073914343717031
private theorem box27686_31_gram2431_checked : box27686_31_gram2431.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2429_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2431_run (by decide +kernel)

def box27686_31_gram2429 : Tree 12 := .split 19 0x9140b3a8b3989873974087a381a390a3a94090a3a0735371a3414031a94075a1a47143717031 3 7 (28094819297768) box27686_31_gram2430 box27686_31_gram2431
private theorem box27686_31_gram2429_checked : box27686_31_gram2429.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2425_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2429_run box27686_31_gram2429_left_eq box27686_31_gram2429_right_eq box27686_31_gram2430_checked box27686_31_gram2431_checked

def box27686_31_gram2425 : Tree 12 := .split 14 0x984080a38493a073a34184a743a798a387a382a180a1a471a051a341 1 7 (-106546193237363) box27686_31_gram2426 box27686_31_gram2429
private theorem box27686_31_gram2425_checked : box27686_31_gram2425.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2413_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2425_run box27686_31_gram2425_left_eq box27686_31_gram2425_right_eq box27686_31_gram2426_checked box27686_31_gram2429_checked

def box27686_31_gram2413 : Tree 12 := .split 4 0x98a3a34143719240 1 10 (153676122173985) box27686_31_gram2414 box27686_31_gram2425
theorem box27686_31_gram2413_checked : box27686_31_gram2413.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2412_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2413_run box27686_31_gram2413_left_eq box27686_31_gram2413_right_eq box27686_31_gram2414_checked box27686_31_gram2425_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
