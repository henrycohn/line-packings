module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

/-! # Gram checks for row 27686 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_27_gram1850_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1836_right.bind (run row27686Orientation.signs 5 0x91404031923043713270))).map Grid.toRows)
private def box27686_27_gram1850_run0 : Option (Grid 12) := box27686_27_gram1850_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1850_run0_eq : (box27686_27_gram1836_right.bind (run row27686Orientation.signs 5 0x91404031923043713270)) = box27686_27_gram1850_run0 := by decide +kernel

private theorem box27686_27_gram1850_run : box27686_27_gram1836_right.bind (run row27686Orientation.signs 5 0x91404031923043713270) = box27686_27_gram1850_run0 :=
  box27686_27_gram1850_run0_eq

private def box27686_27_gram1850_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1850_run0 0 0 1 10 (129890654105473) false).map Grid.toRows)
private def box27686_27_gram1850_left : Option (Grid 12) := box27686_27_gram1850_leftRows.map Grid.ofRows
private theorem box27686_27_gram1850_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1850_run0 0 0 1 10 (129890654105473) false = box27686_27_gram1850_left := by decide +kernel

private def box27686_27_gram1850_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1850_run0 0 0 1 10 (129890654105473) true).map Grid.toRows)
private def box27686_27_gram1850_right : Option (Grid 12) := box27686_27_gram1850_rightRows.map Grid.ofRows
private theorem box27686_27_gram1850_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1850_run0 0 0 1 10 (129890654105473) true = box27686_27_gram1850_right := by decide +kernel

private def box27686_27_gram1851_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1850_left.bind (run row27686Orientation.signs 2 0xa341a471))).map Grid.toRows)
private def box27686_27_gram1851_run0 : Option (Grid 12) := box27686_27_gram1851_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1851_run0_eq : (box27686_27_gram1850_left.bind (run row27686Orientation.signs 2 0xa341a471)) = box27686_27_gram1851_run0 := by decide +kernel

private theorem box27686_27_gram1851_run : box27686_27_gram1850_left.bind (run row27686Orientation.signs 2 0xa341a471) = box27686_27_gram1851_run0 :=
  box27686_27_gram1851_run0_eq

private def box27686_27_gram1851_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1851_run0 0 0 1 7 (-84162388267941) false).map Grid.toRows)
private def box27686_27_gram1851_left : Option (Grid 12) := box27686_27_gram1851_leftRows.map Grid.ofRows
private theorem box27686_27_gram1851_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1851_run0 0 0 1 7 (-84162388267941) false = box27686_27_gram1851_left := by decide +kernel

private def box27686_27_gram1851_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1851_run0 0 0 1 7 (-84162388267941) true).map Grid.toRows)
private def box27686_27_gram1851_right : Option (Grid 12) := box27686_27_gram1851_rightRows.map Grid.ofRows
private theorem box27686_27_gram1851_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1851_run0 0 0 1 7 (-84162388267941) true = box27686_27_gram1851_right := by decide +kernel

private def box27686_27_gram1852_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1851_left.bind (run row27686Orientation.signs 29 0x93a898a3a940a0848073a0918091847190319140917497a387a38493a98398739871a3414031a940974087a3a0739143a471a371437197417031))).map Grid.toRows)
private def box27686_27_gram1852_run0 : Option (Grid 12) := box27686_27_gram1852_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1852_run0_eq : (box27686_27_gram1851_left.bind (run row27686Orientation.signs 29 0x93a898a3a940a0848073a0918091847190319140917497a387a38493a98398739871a3414031a940974087a3a0739143a471a371437197417031)) = box27686_27_gram1852_run0 := by decide +kernel

private theorem box27686_27_gram1852_run : box27686_27_gram1851_left.bind (run row27686Orientation.signs 29 0x93a898a3a940a0848073a0918091847190319140917497a387a38493a98398739871a3414031a940974087a3a0739143a471a371437197417031) = box27686_27_gram1852_run0 :=
  box27686_27_gram1852_run0_eq

def box27686_27_gram1852 : Tree 12 := .close 29 0x93a898a3a940a0848073a0918091847190319140917497a387a38493a98398739871a3414031a940974087a3a0739143a471a371437197417031
private theorem box27686_27_gram1852_checked : box27686_27_gram1852.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1851_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1852_run (by decide +kernel)

private def box27686_27_gram1853_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1851_right.bind (run row27686Orientation.signs 28 0x9873705150415031a94098409740914087a3a0738073847154715371a3419731403184a7a67587a3914387a175a1a471a371637143717031))).map Grid.toRows)
private def box27686_27_gram1853_run0 : Option (Grid 12) := box27686_27_gram1853_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1853_run0_eq : (box27686_27_gram1851_right.bind (run row27686Orientation.signs 28 0x9873705150415031a94098409740914087a3a0738073847154715371a3419731403184a7a67587a3914387a175a1a471a371637143717031)) = box27686_27_gram1853_run0 := by decide +kernel

private theorem box27686_27_gram1853_run : box27686_27_gram1851_right.bind (run row27686Orientation.signs 28 0x9873705150415031a94098409740914087a3a0738073847154715371a3419731403184a7a67587a3914387a175a1a471a371637143717031) = box27686_27_gram1853_run0 :=
  box27686_27_gram1853_run0_eq

private def box27686_27_gram1853_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1853_run0 0 0 3 7 (38196065456498) false).map Grid.toRows)
private def box27686_27_gram1853_left : Option (Grid 12) := box27686_27_gram1853_leftRows.map Grid.ofRows
private theorem box27686_27_gram1853_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1853_run0 0 0 3 7 (38196065456498) false = box27686_27_gram1853_left := by decide +kernel

private def box27686_27_gram1853_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1853_run0 0 0 3 7 (38196065456498) true).map Grid.toRows)
private def box27686_27_gram1853_right : Option (Grid 12) := box27686_27_gram1853_rightRows.map Grid.ofRows
private theorem box27686_27_gram1853_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1853_run0 0 0 3 7 (38196065456498) true = box27686_27_gram1853_right := by decide +kernel

private def box27686_27_gram1854_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1853_left.bind (run row27686Orientation.signs 32 0x8762873276327691968182618621974086b963a996b861a5a685917498a396a39783857382738173635285718741a6218621a94086b961a598a387a396a390a3a983a2738273527381732173a073a653635284718741a34140313270a94087a390a384938193a9835273a0736372a3715371437170313270))).map Grid.toRows)
private def box27686_27_gram1854_run0 : Option (Grid 12) := box27686_27_gram1854_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1854_run0_eq : (box27686_27_gram1853_left.bind (run row27686Orientation.signs 32 0x8762873276327691968182618621974086b963a996b861a5a685917498a396a39783857382738173635285718741a6218621a94086b961a598a387a396a390a3a983a2738273527381732173a073a653635284718741a34140313270a94087a390a384938193a9835273a0736372a3715371437170313270)) = box27686_27_gram1854_run0 := by decide +kernel

private def box27686_27_gram1854_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1854_run0.bind (run row27686Orientation.signs 28 0x8762873276327691968182618621974086b963a996b861a5a685917498a396a39783857382738173635285718741a6218621a94086b961a5))).map Grid.toRows)
private def box27686_27_gram1854_run32 : Option (Grid 12) := box27686_27_gram1854_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1854_run32_eq : (box27686_27_gram1854_run0.bind (run row27686Orientation.signs 28 0x8762873276327691968182618621974086b963a996b861a5a685917498a396a39783857382738173635285718741a6218621a94086b961a5)) = box27686_27_gram1854_run32 := by decide +kernel

private theorem box27686_27_gram1854_run : box27686_27_gram1853_left.bind (run row27686Orientation.signs 60 0x8762873276327691968182618621974086b963a996b861a5a685917498a396a39783857382738173635285718741a6218621a94086b961a598a387a396a390a3a983a2738273527381732173a073a653635284718741a34140313270a94087a390a384938193a9835273a0736372a3715371437170313270) = box27686_27_gram1854_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x8762873276327691968182618621974086b963a996b861a5a685917498a396a39783857382738173635285718741a6218621a94086b961a598a387a396a390a3a983a2738273527381732173a073a653635284718741a34140313270a94087a390a384938193a9835273a0736372a3715371437170313270 box27686_27_gram1854_run0_eq (box27686_27_gram1854_run32_eq)

def box27686_27_gram1854 : Tree 12 := .close 60 0x8762873276327691968182618621974086b963a996b861a5a685917498a396a39783857382738173635285718741a6218621a94086b961a598a387a396a390a3a983a2738273527381732173a073a653635284718741a34140313270a94087a390a384938193a9835273a0736372a3715371437170313270
private theorem box27686_27_gram1854_checked : box27686_27_gram1854.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1853_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1854_run (by decide +kernel)

private def box27686_27_gram1855_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1853_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b792b562b781b2818261974086b996b8b398b19861a5b265b18498a396a392a38193b57391736352b7818741a621862192a0a94086b9b398b19861a5b794917498a396a390a3b19381939783a273827352732173a65363528471874140313270a940b39898a387a384938193a9835273a073914390436372a37163715371437170313270))).map Grid.toRows)
private def box27686_27_gram1855_run0 : Option (Grid 12) := box27686_27_gram1855_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1855_run0_eq : (box27686_27_gram1853_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b792b562b781b2818261974086b996b8b398b19861a5b265b18498a396a392a38193b57391736352b7818741a621862192a0a94086b9b398b19861a5b794917498a396a390a3b19381939783a273827352732173a65363528471874140313270a940b39898a387a384938193a9835273a073914390436372a37163715371437170313270)) = box27686_27_gram1855_run0 := by decide +kernel

private def box27686_27_gram1855_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1855_run0.bind (run row27686Orientation.signs 32 0xb265b573b273b753b792b562b781b2818261974086b996b8b398b19861a5b265b18498a396a392a38193b57391736352b7818741a621862192a0a94086b9b398b19861a5b794917498a396a3))).map Grid.toRows)
private def box27686_27_gram1855_run32 : Option (Grid 12) := box27686_27_gram1855_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1855_run32_eq : (box27686_27_gram1855_run0.bind (run row27686Orientation.signs 32 0xb265b573b273b753b792b562b781b2818261974086b996b8b398b19861a5b265b18498a396a392a38193b57391736352b7818741a621862192a0a94086b9b398b19861a5b794917498a396a3)) = box27686_27_gram1855_run32 := by decide +kernel

private def box27686_27_gram1855_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1855_run32.bind (run row27686Orientation.signs 6 0xb265b573b273b753b792b562))).map Grid.toRows)
private def box27686_27_gram1855_run64 : Option (Grid 12) := box27686_27_gram1855_run64Rows.map Grid.ofRows
private theorem box27686_27_gram1855_run64_eq : (box27686_27_gram1855_run32.bind (run row27686Orientation.signs 6 0xb265b573b273b753b792b562)) = box27686_27_gram1855_run64 := by decide +kernel

private theorem box27686_27_gram1855_run : box27686_27_gram1853_right.bind (run row27686Orientation.signs 70 0xb265b573b273b753b792b562b781b2818261974086b996b8b398b19861a5b265b18498a396a392a38193b57391736352b7818741a621862192a0a94086b9b398b19861a5b794917498a396a390a3b19381939783a273827352732173a65363528471874140313270a940b39898a387a384938193a9835273a073914390436372a37163715371437170313270) = box27686_27_gram1855_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0xb265b573b273b753b792b562b781b2818261974086b996b8b398b19861a5b265b18498a396a392a38193b57391736352b7818741a621862192a0a94086b9b398b19861a5b794917498a396a390a3b19381939783a273827352732173a65363528471874140313270a940b39898a387a384938193a9835273a073914390436372a37163715371437170313270 box27686_27_gram1855_run0_eq (run_from_eq row27686Orientation.signs 32 6 0xb265b573b273b753b792b562b781b2818261974086b996b8b398b19861a5b265b18498a396a392a38193b57391736352b7818741a621862192a0a94086b9b398b19861a5b794917498a396a3 box27686_27_gram1855_run32_eq (box27686_27_gram1855_run64_eq))

def box27686_27_gram1855 : Tree 12 := .close 70 0xb265b573b273b753b792b562b781b2818261974086b996b8b398b19861a5b265b18498a396a392a38193b57391736352b7818741a621862192a0a94086b9b398b19861a5b794917498a396a390a3b19381939783a273827352732173a65363528471874140313270a940b39898a387a384938193a9835273a073914390436372a37163715371437170313270
private theorem box27686_27_gram1855_checked : box27686_27_gram1855.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1853_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1855_run (by decide +kernel)

def box27686_27_gram1853 : Tree 12 := .split 28 0x9873705150415031a94098409740914087a3a0738073847154715371a3419731403184a7a67587a3914387a175a1a471a371637143717031 3 7 (38196065456498) box27686_27_gram1854 box27686_27_gram1855
private theorem box27686_27_gram1853_checked : box27686_27_gram1853.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1851_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1853_run box27686_27_gram1853_left_eq box27686_27_gram1853_right_eq box27686_27_gram1854_checked box27686_27_gram1855_checked

def box27686_27_gram1851 : Tree 12 := .split 2 0xa341a471 1 7 (-84162388267941) box27686_27_gram1852 box27686_27_gram1853
private theorem box27686_27_gram1851_checked : box27686_27_gram1851.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1850_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1851_run box27686_27_gram1851_left_eq box27686_27_gram1851_right_eq box27686_27_gram1852_checked box27686_27_gram1853_checked

private theorem box27686_27_gram1856_run : box27686_27_gram1850_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram1850_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram1850_right

private def box27686_27_gram1856_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1850_right 0 0 1 7 (-84162388267941) false).map Grid.toRows)
private def box27686_27_gram1856_left : Option (Grid 12) := box27686_27_gram1856_leftRows.map Grid.ofRows
private theorem box27686_27_gram1856_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1850_right 0 0 1 7 (-84162388267941) false = box27686_27_gram1856_left := by decide +kernel

private def box27686_27_gram1856_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1850_right 0 0 1 7 (-84162388267941) true).map Grid.toRows)
private def box27686_27_gram1856_right : Option (Grid 12) := box27686_27_gram1856_rightRows.map Grid.ofRows
private theorem box27686_27_gram1856_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1850_right 0 0 1 7 (-84162388267941) true = box27686_27_gram1856_right := by decide +kernel

private def box27686_27_gram1857_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1856_left.bind (run row27686Orientation.signs 14 0x9840974084a787a380a3a051a3414031507375a1a471437197417031))).map Grid.toRows)
private def box27686_27_gram1857_run0 : Option (Grid 12) := box27686_27_gram1857_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1857_run0_eq : (box27686_27_gram1856_left.bind (run row27686Orientation.signs 14 0x9840974084a787a380a3a051a3414031507375a1a471437197417031)) = box27686_27_gram1857_run0 := by decide +kernel

private theorem box27686_27_gram1857_run : box27686_27_gram1856_left.bind (run row27686Orientation.signs 14 0x9840974084a787a380a3a051a3414031507375a1a471437197417031) = box27686_27_gram1857_run0 :=
  box27686_27_gram1857_run0_eq

private def box27686_27_gram1857_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1857_run0 0 0 3 7 (38196065456498) false).map Grid.toRows)
private def box27686_27_gram1857_left : Option (Grid 12) := box27686_27_gram1857_leftRows.map Grid.ofRows
private theorem box27686_27_gram1857_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1857_run0 0 0 3 7 (38196065456498) false = box27686_27_gram1857_left := by decide +kernel

private def box27686_27_gram1857_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1857_run0 0 0 3 7 (38196065456498) true).map Grid.toRows)
private def box27686_27_gram1857_right : Option (Grid 12) := box27686_27_gram1857_rightRows.map Grid.ofRows
private theorem box27686_27_gram1857_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1857_run0 0 0 3 7 (38196065456498) true = box27686_27_gram1857_right := by decide +kernel

private def box27686_27_gram1858_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1857_left.bind (run row27686Orientation.signs 32 0x52b6b573b732b781b7a8b2a8b398b198b26587939873b5738273ba81b7819740b398b19887a3b7938793b193819397839873a27352739073a3414031327097409140b39887a398739143537143717031))).map Grid.toRows)
private def box27686_27_gram1858_run0 : Option (Grid 12) := box27686_27_gram1858_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1858_run0_eq : (box27686_27_gram1857_left.bind (run row27686Orientation.signs 32 0x52b6b573b732b781b7a8b2a8b398b198b26587939873b5738273ba81b7819740b398b19887a3b7938793b193819397839873a27352739073a3414031327097409140b39887a398739143537143717031)) = box27686_27_gram1858_run0 := by decide +kernel

private def box27686_27_gram1858_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1858_run0.bind (run row27686Orientation.signs 8 0x52b6b573b732b781b7a8b2a8b398b198))).map Grid.toRows)
private def box27686_27_gram1858_run32 : Option (Grid 12) := box27686_27_gram1858_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1858_run32_eq : (box27686_27_gram1858_run0.bind (run row27686Orientation.signs 8 0x52b6b573b732b781b7a8b2a8b398b198)) = box27686_27_gram1858_run32 := by decide +kernel

private theorem box27686_27_gram1858_run : box27686_27_gram1857_left.bind (run row27686Orientation.signs 40 0x52b6b573b732b781b7a8b2a8b398b198b26587939873b5738273ba81b7819740b398b19887a3b7938793b193819397839873a27352739073a3414031327097409140b39887a398739143537143717031) = box27686_27_gram1858_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x52b6b573b732b781b7a8b2a8b398b198b26587939873b5738273ba81b7819740b398b19887a3b7938793b193819397839873a27352739073a3414031327097409140b39887a398739143537143717031 box27686_27_gram1858_run0_eq (box27686_27_gram1858_run32_eq)

def box27686_27_gram1858 : Tree 12 := .close 40 0x52b6b573b732b781b7a8b2a8b398b198b26587939873b5738273ba81b7819740b398b19887a3b7938793b193819397839873a27352739073a3414031327097409140b39887a398739143537143717031
private theorem box27686_27_gram1858_checked : box27686_27_gram1858.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1857_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1858_run (by decide +kernel)

private def box27686_27_gram1859_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1857_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b281b7a8b398b19852b6b265b1849174b2a38793819397839873b573a273827352739173ba81b781847187419740b398b19884a7917498a397a387a3b793b1938193a9839173a34140313270a940b3988493978398732173a07391435371437170313270))).map Grid.toRows)
private def box27686_27_gram1859_run0 : Option (Grid 12) := box27686_27_gram1859_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1859_run0_eq : (box27686_27_gram1857_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b281b7a8b398b19852b6b265b1849174b2a38793819397839873b573a273827352739173ba81b781847187419740b398b19884a7917498a397a387a3b793b1938193a9839173a34140313270a940b3988493978398732173a07391435371437170313270)) = box27686_27_gram1859_run0 := by decide +kernel

private def box27686_27_gram1859_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1859_run0.bind (run row27686Orientation.signs 24 0xb265b573b273b753b562b732b281b7a8b398b19852b6b265b1849174b2a38793819397839873b573a273827352739173))).map Grid.toRows)
private def box27686_27_gram1859_run32 : Option (Grid 12) := box27686_27_gram1859_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1859_run32_eq : (box27686_27_gram1859_run0.bind (run row27686Orientation.signs 24 0xb265b573b273b753b562b732b281b7a8b398b19852b6b265b1849174b2a38793819397839873b573a273827352739173)) = box27686_27_gram1859_run32 := by decide +kernel

private theorem box27686_27_gram1859_run : box27686_27_gram1857_right.bind (run row27686Orientation.signs 56 0xb265b573b273b753b562b732b281b7a8b398b19852b6b265b1849174b2a38793819397839873b573a273827352739173ba81b781847187419740b398b19884a7917498a397a387a3b793b1938193a9839173a34140313270a940b3988493978398732173a07391435371437170313270) = box27686_27_gram1859_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0xb265b573b273b753b562b732b281b7a8b398b19852b6b265b1849174b2a38793819397839873b573a273827352739173ba81b781847187419740b398b19884a7917498a397a387a3b793b1938193a9839173a34140313270a940b3988493978398732173a07391435371437170313270 box27686_27_gram1859_run0_eq (box27686_27_gram1859_run32_eq)

def box27686_27_gram1859 : Tree 12 := .close 56 0xb265b573b273b753b562b732b281b7a8b398b19852b6b265b1849174b2a38793819397839873b573a273827352739173ba81b781847187419740b398b19884a7917498a397a387a3b793b1938193a9839173a34140313270a940b3988493978398732173a07391435371437170313270
private theorem box27686_27_gram1859_checked : box27686_27_gram1859.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1857_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1859_run (by decide +kernel)

def box27686_27_gram1857 : Tree 12 := .split 14 0x9840974084a787a380a3a051a3414031507375a1a471437197417031 3 7 (38196065456498) box27686_27_gram1858 box27686_27_gram1859
private theorem box27686_27_gram1857_checked : box27686_27_gram1857.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1856_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1857_run box27686_27_gram1857_left_eq box27686_27_gram1857_right_eq box27686_27_gram1858_checked box27686_27_gram1859_checked

private def box27686_27_gram1860_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1856_right.bind (run row27686Orientation.signs 13 0x98408073a341403184a787a3914375a1a471a371437197417031))).map Grid.toRows)
private def box27686_27_gram1860_run0 : Option (Grid 12) := box27686_27_gram1860_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1860_run0_eq : (box27686_27_gram1856_right.bind (run row27686Orientation.signs 13 0x98408073a341403184a787a3914375a1a471a371437197417031)) = box27686_27_gram1860_run0 := by decide +kernel

private theorem box27686_27_gram1860_run : box27686_27_gram1856_right.bind (run row27686Orientation.signs 13 0x98408073a341403184a787a3914375a1a471a371437197417031) = box27686_27_gram1860_run0 :=
  box27686_27_gram1860_run0_eq

private def box27686_27_gram1860_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1860_run0 0 0 3 7 (38196065456498) false).map Grid.toRows)
private def box27686_27_gram1860_left : Option (Grid 12) := box27686_27_gram1860_leftRows.map Grid.ofRows
private theorem box27686_27_gram1860_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1860_run0 0 0 3 7 (38196065456498) false = box27686_27_gram1860_left := by decide +kernel

private def box27686_27_gram1860_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1860_run0 0 0 3 7 (38196065456498) true).map Grid.toRows)
private def box27686_27_gram1860_right : Option (Grid 12) := box27686_27_gram1860_rightRows.map Grid.ofRows
private theorem box27686_27_gram1860_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1860_run0 0 0 3 7 (38196065456498) true = box27686_27_gram1860_right := by decide +kernel

private def box27686_27_gram1861_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1860_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6987396718621762163219740914086b996b861a590a3827396718741a621862161a581939783987382737692967284718741a62192a0a9409740914061a597a387a392a390a384938193a9839873a2732173a073a65363528471a34140313270a94098409740914084a787a380a384935273a073914390436372a37153714371973170313270))).map Grid.toRows)
private def box27686_27_gram1861_run0 : Option (Grid 12) := box27686_27_gram1861_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1861_run0_eq : (box27686_27_gram1860_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6987396718621762163219740914086b996b861a590a3827396718741a621862161a581939783987382737692967284718741a62192a0a9409740914061a597a387a392a390a384938193a9839873a2732173a073a65363528471a34140313270a94098409740914084a787a380a384935273a073914390436372a37153714371973170313270)) = box27686_27_gram1861_run0 := by decide +kernel

private def box27686_27_gram1861_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1861_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6987396718621762163219740914086b996b861a590a3827396718741a621862161a581939783987382737692967284718741a62192a0a9409740914061a597a387a392a390a3))).map Grid.toRows)
private def box27686_27_gram1861_run32 : Option (Grid 12) := box27686_27_gram1861_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1861_run32_eq : (box27686_27_gram1861_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6987396718621762163219740914086b996b861a590a3827396718741a621862161a581939783987382737692967284718741a62192a0a9409740914061a597a387a392a390a3)) = box27686_27_gram1861_run32 := by decide +kernel

private def box27686_27_gram1861_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1861_run32.bind (run row27686Orientation.signs 7 0x63b996b8b39898b6987396718621))).map Grid.toRows)
private def box27686_27_gram1861_run64 : Option (Grid 12) := box27686_27_gram1861_run64Rows.map Grid.ofRows
private theorem box27686_27_gram1861_run64_eq : (box27686_27_gram1861_run32.bind (run row27686Orientation.signs 7 0x63b996b8b39898b6987396718621)) = box27686_27_gram1861_run64 := by decide +kernel

private theorem box27686_27_gram1861_run : box27686_27_gram1860_left.bind (run row27686Orientation.signs 71 0x63b996b8b39898b6987396718621762163219740914086b996b861a590a3827396718741a621862161a581939783987382737692967284718741a62192a0a9409740914061a597a387a392a390a384938193a9839873a2732173a073a65363528471a34140313270a94098409740914084a787a380a384935273a073914390436372a37153714371973170313270) = box27686_27_gram1861_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0x63b996b8b39898b6987396718621762163219740914086b996b861a590a3827396718741a621862161a581939783987382737692967284718741a62192a0a9409740914061a597a387a392a390a384938193a9839873a2732173a073a65363528471a34140313270a94098409740914084a787a380a384935273a073914390436372a37153714371973170313270 box27686_27_gram1861_run0_eq (run_from_eq row27686Orientation.signs 32 7 0x63b996b8b39898b6987396718621762163219740914086b996b861a590a3827396718741a621862161a581939783987382737692967284718741a62192a0a9409740914061a597a387a392a390a3 box27686_27_gram1861_run32_eq (box27686_27_gram1861_run64_eq))

def box27686_27_gram1861 : Tree 12 := .close 71 0x63b996b8b39898b6987396718621762163219740914086b996b861a590a3827396718741a621862161a581939783987382737692967284718741a62192a0a9409740914061a597a387a392a390a384938193a9839873a2732173a073a65363528471a34140313270a94098409740914084a787a380a384935273a073914390436372a37153714371973170313270
private theorem box27686_27_gram1861_checked : box27686_27_gram1861.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1860_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1861_run (by decide +kernel)

private def box27686_27_gram1862_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1860_right.bind (run row27686Orientation.signs 32 0x218661a5216582a3a2738173a382618287328261a621862186b996b861a59671a6218621762161a582738741a621914061a58193987376929031a6219740914061a592a390a38493a9839783a27352732173a65363528471403192a03270a940984084a787a380a384935273a073914390436372a3715371437170313270))).map Grid.toRows)
private def box27686_27_gram1862_run0 : Option (Grid 12) := box27686_27_gram1862_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1862_run0_eq : (box27686_27_gram1860_right.bind (run row27686Orientation.signs 32 0x218661a5216582a3a2738173a382618287328261a621862186b996b861a59671a6218621762161a582738741a621914061a58193987376929031a6219740914061a592a390a38493a9839783a27352732173a65363528471403192a03270a940984084a787a380a384935273a073914390436372a3715371437170313270)) = box27686_27_gram1862_run0 := by decide +kernel

private def box27686_27_gram1862_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1862_run0.bind (run row27686Orientation.signs 31 0x218661a5216582a3a2738173a382618287328261a621862186b996b861a59671a6218621762161a582738741a621914061a58193987376929031a6219740))).map Grid.toRows)
private def box27686_27_gram1862_run32 : Option (Grid 12) := box27686_27_gram1862_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1862_run32_eq : (box27686_27_gram1862_run0.bind (run row27686Orientation.signs 31 0x218661a5216582a3a2738173a382618287328261a621862186b996b861a59671a6218621762161a582738741a621914061a58193987376929031a6219740)) = box27686_27_gram1862_run32 := by decide +kernel

private theorem box27686_27_gram1862_run : box27686_27_gram1860_right.bind (run row27686Orientation.signs 63 0x218661a5216582a3a2738173a382618287328261a621862186b996b861a59671a6218621762161a582738741a621914061a58193987376929031a6219740914061a592a390a38493a9839783a27352732173a65363528471403192a03270a940984084a787a380a384935273a073914390436372a3715371437170313270) = box27686_27_gram1862_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x218661a5216582a3a2738173a382618287328261a621862186b996b861a59671a6218621762161a582738741a621914061a58193987376929031a6219740914061a592a390a38493a9839783a27352732173a65363528471403192a03270a940984084a787a380a384935273a073914390436372a3715371437170313270 box27686_27_gram1862_run0_eq (box27686_27_gram1862_run32_eq)

def box27686_27_gram1862 : Tree 12 := .close 63 0x218661a5216582a3a2738173a382618287328261a621862186b996b861a59671a6218621762161a582738741a621914061a58193987376929031a6219740914061a592a390a38493a9839783a27352732173a65363528471403192a03270a940984084a787a380a384935273a073914390436372a3715371437170313270
private theorem box27686_27_gram1862_checked : box27686_27_gram1862.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1860_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1862_run (by decide +kernel)

def box27686_27_gram1860 : Tree 12 := .split 13 0x98408073a341403184a787a3914375a1a471a371437197417031 3 7 (38196065456498) box27686_27_gram1861 box27686_27_gram1862
private theorem box27686_27_gram1860_checked : box27686_27_gram1860.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1856_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1860_run box27686_27_gram1860_left_eq box27686_27_gram1860_right_eq box27686_27_gram1861_checked box27686_27_gram1862_checked

def box27686_27_gram1856 : Tree 12 := .split 0 0x0 1 7 (-84162388267941) box27686_27_gram1857 box27686_27_gram1860
private theorem box27686_27_gram1856_checked : box27686_27_gram1856.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1850_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1856_run box27686_27_gram1856_left_eq box27686_27_gram1856_right_eq box27686_27_gram1857_checked box27686_27_gram1860_checked

def box27686_27_gram1850 : Tree 12 := .split 5 0x91404031923043713270 1 10 (129890654105473) box27686_27_gram1851 box27686_27_gram1856
theorem box27686_27_gram1850_checked : box27686_27_gram1850.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1836_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1850_run box27686_27_gram1850_left_eq box27686_27_gram1850_right_eq box27686_27_gram1851_checked box27686_27_gram1856_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
