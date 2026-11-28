module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

/-! # Gram checks for row 27686 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_25_gram754_run : box27686_25_gram732_right.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram732_right :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram732_right

private def box27686_25_gram754_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram732_right 0 0 1 7 (-83839848594067) false).map Grid.toRows)
private def box27686_25_gram754_left : Option (Grid 12) := box27686_25_gram754_leftRows.map Grid.ofRows
private theorem box27686_25_gram754_left_eq : splitChild? row27686Orientation.signs box27686_25_gram732_right 0 0 1 7 (-83839848594067) false = box27686_25_gram754_left := by decide +kernel

private def box27686_25_gram754_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram732_right 0 0 1 7 (-83839848594067) true).map Grid.toRows)
private def box27686_25_gram754_right : Option (Grid 12) := box27686_25_gram754_rightRows.map Grid.ofRows
private theorem box27686_25_gram754_right_eq : splitChild? row27686Orientation.signs box27686_25_gram732_right 0 0 1 7 (-83839848594067) true = box27686_25_gram754_right := by decide +kernel

private def box27686_25_gram755_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram754_left.bind (run row27686Orientation.signs 10 0x849398319731403187a39143a471a37143717031))).map Grid.toRows)
private def box27686_25_gram755_run0 : Option (Grid 12) := box27686_25_gram755_run0Rows.map Grid.ofRows
private theorem box27686_25_gram755_run0_eq : (box27686_25_gram754_left.bind (run row27686Orientation.signs 10 0x849398319731403187a39143a471a37143717031)) = box27686_25_gram755_run0 := by decide +kernel

private theorem box27686_25_gram755_run : box27686_25_gram754_left.bind (run row27686Orientation.signs 10 0x849398319731403187a39143a471a37143717031) = box27686_25_gram755_run0 :=
  box27686_25_gram755_run0_eq

private def box27686_25_gram755_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram755_run0 0 0 1 10 (129175673960916) false).map Grid.toRows)
private def box27686_25_gram755_left : Option (Grid 12) := box27686_25_gram755_leftRows.map Grid.ofRows
private theorem box27686_25_gram755_left_eq : splitChild? row27686Orientation.signs box27686_25_gram755_run0 0 0 1 10 (129175673960916) false = box27686_25_gram755_left := by decide +kernel

private def box27686_25_gram755_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram755_run0 0 0 1 10 (129175673960916) true).map Grid.toRows)
private def box27686_25_gram755_right : Option (Grid 12) := box27686_25_gram755_rightRows.map Grid.ofRows
private theorem box27686_25_gram755_right_eq : splitChild? row27686Orientation.signs box27686_25_gram755_run0 0 0 1 10 (129175673960916) true = box27686_25_gram755_right := by decide +kernel

private def box27686_25_gram756_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram755_left.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b7818741b7a8b398b198b26598a3b2a3b573a27352738173ba81b78184718741a3413270a940b398b198b794917498a3b193978391738173a073a0517051874150415031a9409740b39890a38493a9839873987154715371a940974087a3a07375a1a471a371a341))).map Grid.toRows)
private def box27686_25_gram756_run0 : Option (Grid 12) := box27686_25_gram756_run0Rows.map Grid.ofRows
private theorem box27686_25_gram756_run0_eq : (box27686_25_gram755_left.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b7818741b7a8b398b198b26598a3b2a3b573a27352738173ba81b78184718741a3413270a940b398b198b794917498a3b193978391738173a073a0517051874150415031a9409740b39890a38493a9839873987154715371a940974087a3a07375a1a471a371a341)) = box27686_25_gram756_run0 := by decide +kernel

private def box27686_25_gram756_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram756_run0.bind (run row27686Orientation.signs 24 0x52b6b573b273b732b7818741b7a8b398b198b26598a3b2a3b573a27352738173ba81b78184718741a3413270a940b398))).map Grid.toRows)
private def box27686_25_gram756_run32 : Option (Grid 12) := box27686_25_gram756_run32Rows.map Grid.ofRows
private theorem box27686_25_gram756_run32_eq : (box27686_25_gram756_run0.bind (run row27686Orientation.signs 24 0x52b6b573b273b732b7818741b7a8b398b198b26598a3b2a3b573a27352738173ba81b78184718741a3413270a940b398)) = box27686_25_gram756_run32 := by decide +kernel

private theorem box27686_25_gram756_run : box27686_25_gram755_left.bind (run row27686Orientation.signs 56 0x52b6b573b273b732b7818741b7a8b398b198b26598a3b2a3b573a27352738173ba81b78184718741a3413270a940b398b198b794917498a3b193978391738173a073a0517051874150415031a9409740b39890a38493a9839873987154715371a940974087a3a07375a1a471a371a341) = box27686_25_gram756_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x52b6b573b273b732b7818741b7a8b398b198b26598a3b2a3b573a27352738173ba81b78184718741a3413270a940b398b198b794917498a3b193978391738173a073a0517051874150415031a9409740b39890a38493a9839873987154715371a940974087a3a07375a1a471a371a341 box27686_25_gram756_run0_eq (box27686_25_gram756_run32_eq)

def box27686_25_gram756 : Tree 12 := .close 56 0x52b6b573b273b732b7818741b7a8b398b198b26598a3b2a3b573a27352738173ba81b78184718741a3413270a940b398b198b794917498a3b193978391738173a073a0517051874150415031a9409740b39890a38493a9839873987154715371a940974087a3a07375a1a471a371a341
private theorem box27686_25_gram756_checked : box27686_25_gram756.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram755_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram756_run (by decide +kernel)

private def box27686_25_gram757_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram755_right.bind (run row27686Orientation.signs 23 0x97a38793a9839840974087a390a38493a98380738471a341a940984084a7a67587a3a073807387a175a1a471a341))).map Grid.toRows)
private def box27686_25_gram757_run0 : Option (Grid 12) := box27686_25_gram757_run0Rows.map Grid.ofRows
private theorem box27686_25_gram757_run0_eq : (box27686_25_gram755_right.bind (run row27686Orientation.signs 23 0x97a38793a9839840974087a390a38493a98380738471a341a940984084a7a67587a3a073807387a175a1a471a341)) = box27686_25_gram757_run0 := by decide +kernel

private theorem box27686_25_gram757_run : box27686_25_gram755_right.bind (run row27686Orientation.signs 23 0x97a38793a9839840974087a390a38493a98380738471a341a940984084a7a67587a3a073807387a175a1a471a341) = box27686_25_gram757_run0 :=
  box27686_25_gram757_run0_eq

private def box27686_25_gram757_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram757_run0 0 0 3 7 (13781092813378) false).map Grid.toRows)
private def box27686_25_gram757_left : Option (Grid 12) := box27686_25_gram757_leftRows.map Grid.ofRows
private theorem box27686_25_gram757_left_eq : splitChild? row27686Orientation.signs box27686_25_gram757_run0 0 0 3 7 (13781092813378) false = box27686_25_gram757_left := by decide +kernel

private def box27686_25_gram757_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram757_run0 0 0 3 7 (13781092813378) true).map Grid.toRows)
private def box27686_25_gram757_right : Option (Grid 12) := box27686_25_gram757_rightRows.map Grid.ofRows
private theorem box27686_25_gram757_right_eq : splitChild? row27686Orientation.signs box27686_25_gram757_run0 0 0 3 7 (13781092813378) true = box27686_25_gram757_right := by decide +kernel

private def box27686_25_gram758_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram757_left.bind (run row27686Orientation.signs 32 0x529696a5a69395739562967196b861a598737692a621862192a0a940974061a5978382738173a653635287a392a390a38793a9839873a27352732173a0736372a3414031327097409143a371537143717031))).map Grid.toRows)
private def box27686_25_gram758_run0 : Option (Grid 12) := box27686_25_gram758_run0Rows.map Grid.ofRows
private theorem box27686_25_gram758_run0_eq : (box27686_25_gram757_left.bind (run row27686Orientation.signs 32 0x529696a5a69395739562967196b861a598737692a621862192a0a940974061a5978382738173a653635287a392a390a38793a9839873a27352732173a0736372a3414031327097409143a371537143717031)) = box27686_25_gram758_run0 := by decide +kernel

private def box27686_25_gram758_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram758_run0.bind (run row27686Orientation.signs 9 0x529696a5a69395739562967196b861a59873))).map Grid.toRows)
private def box27686_25_gram758_run32 : Option (Grid 12) := box27686_25_gram758_run32Rows.map Grid.ofRows
private theorem box27686_25_gram758_run32_eq : (box27686_25_gram758_run0.bind (run row27686Orientation.signs 9 0x529696a5a69395739562967196b861a59873)) = box27686_25_gram758_run32 := by decide +kernel

private theorem box27686_25_gram758_run : box27686_25_gram757_left.bind (run row27686Orientation.signs 41 0x529696a5a69395739562967196b861a598737692a621862192a0a940974061a5978382738173a653635287a392a390a38793a9839873a27352732173a0736372a3414031327097409143a371537143717031) = box27686_25_gram758_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x529696a5a69395739562967196b861a598737692a621862192a0a940974061a5978382738173a653635287a392a390a38793a9839873a27352732173a0736372a3414031327097409143a371537143717031 box27686_25_gram758_run0_eq (box27686_25_gram758_run32_eq)

def box27686_25_gram758 : Tree 12 := .close 41 0x529696a5a69395739562967196b861a598737692a621862192a0a940974061a5978382738173a653635287a392a390a38793a9839873a27352732173a0736372a3414031327097409143a371537143717031
private theorem box27686_25_gram758_checked : box27686_25_gram758.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram757_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram758_run (by decide +kernel)

private def box27686_25_gram759_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram757_right.bind (run row27686Orientation.signs 32 0xa165a693a3826182826186b963b996b8b39861a596a39873817396718741a6218621a940974061a590a382738173a65363528741a27352739173817321737692637284718741403192a03270a94097a387a392a38493a9839873a273a073a37163715371437170313270))).map Grid.toRows)
private def box27686_25_gram759_run0 : Option (Grid 12) := box27686_25_gram759_run0Rows.map Grid.ofRows
private theorem box27686_25_gram759_run0_eq : (box27686_25_gram757_right.bind (run row27686Orientation.signs 32 0xa165a693a3826182826186b963b996b8b39861a596a39873817396718741a6218621a940974061a590a382738173a65363528741a27352739173817321737692637284718741403192a03270a94097a387a392a38493a9839873a273a073a37163715371437170313270)) = box27686_25_gram759_run0 := by decide +kernel

private def box27686_25_gram759_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram759_run0.bind (run row27686Orientation.signs 21 0xa165a693a3826182826186b963b996b8b39861a596a39873817396718741a6218621a940974061a590a3))).map Grid.toRows)
private def box27686_25_gram759_run32 : Option (Grid 12) := box27686_25_gram759_run32Rows.map Grid.ofRows
private theorem box27686_25_gram759_run32_eq : (box27686_25_gram759_run0.bind (run row27686Orientation.signs 21 0xa165a693a3826182826186b963b996b8b39861a596a39873817396718741a6218621a940974061a590a3)) = box27686_25_gram759_run32 := by decide +kernel

private theorem box27686_25_gram759_run : box27686_25_gram757_right.bind (run row27686Orientation.signs 53 0xa165a693a3826182826186b963b996b8b39861a596a39873817396718741a6218621a940974061a590a382738173a65363528741a27352739173817321737692637284718741403192a03270a94097a387a392a38493a9839873a273a073a37163715371437170313270) = box27686_25_gram759_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0xa165a693a3826182826186b963b996b8b39861a596a39873817396718741a6218621a940974061a590a382738173a65363528741a27352739173817321737692637284718741403192a03270a94097a387a392a38493a9839873a273a073a37163715371437170313270 box27686_25_gram759_run0_eq (box27686_25_gram759_run32_eq)

def box27686_25_gram759 : Tree 12 := .close 53 0xa165a693a3826182826186b963b996b8b39861a596a39873817396718741a6218621a940974061a590a382738173a65363528741a27352739173817321737692637284718741403192a03270a94097a387a392a38493a9839873a273a073a37163715371437170313270
private theorem box27686_25_gram759_checked : box27686_25_gram759.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram757_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram759_run (by decide +kernel)

def box27686_25_gram757 : Tree 12 := .split 23 0x97a38793a9839840974087a390a38493a98380738471a341a940984084a7a67587a3a073807387a175a1a471a341 3 7 (13781092813378) box27686_25_gram758 box27686_25_gram759
private theorem box27686_25_gram757_checked : box27686_25_gram757.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram755_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram757_run box27686_25_gram757_left_eq box27686_25_gram757_right_eq box27686_25_gram758_checked box27686_25_gram759_checked

def box27686_25_gram755 : Tree 12 := .split 10 0x849398319731403187a39143a471a37143717031 1 10 (129175673960916) box27686_25_gram756 box27686_25_gram757
private theorem box27686_25_gram755_checked : box27686_25_gram755.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram754_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram755_run box27686_25_gram755_left_eq box27686_25_gram755_right_eq box27686_25_gram756_checked box27686_25_gram757_checked

private def box27686_25_gram760_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram754_right.bind (run row27686Orientation.signs 8 0x503140313270a3716371537143717031))).map Grid.toRows)
private def box27686_25_gram760_run0 : Option (Grid 12) := box27686_25_gram760_run0Rows.map Grid.ofRows
private theorem box27686_25_gram760_run0_eq : (box27686_25_gram754_right.bind (run row27686Orientation.signs 8 0x503140313270a3716371537143717031)) = box27686_25_gram760_run0 := by decide +kernel

private theorem box27686_25_gram760_run : box27686_25_gram754_right.bind (run row27686Orientation.signs 8 0x503140313270a3716371537143717031) = box27686_25_gram760_run0 :=
  box27686_25_gram760_run0_eq

private def box27686_25_gram760_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram760_run0 0 0 1 10 (129175673960916) false).map Grid.toRows)
private def box27686_25_gram760_left : Option (Grid 12) := box27686_25_gram760_leftRows.map Grid.ofRows
private theorem box27686_25_gram760_left_eq : splitChild? row27686Orientation.signs box27686_25_gram760_run0 0 0 1 10 (129175673960916) false = box27686_25_gram760_left := by decide +kernel

private def box27686_25_gram760_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram760_run0 0 0 1 10 (129175673960916) true).map Grid.toRows)
private def box27686_25_gram760_right : Option (Grid 12) := box27686_25_gram760_rightRows.map Grid.ofRows
private theorem box27686_25_gram760_right_eq : splitChild? row27686Orientation.signs box27686_25_gram760_run0 0 0 1 10 (129175673960916) true = box27686_25_gram760_right := by decide +kernel

private def box27686_25_gram761_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram760_left.bind (run row27686Orientation.signs 32 0xa9408741527381738471a05170518741327090a38493a9838173a073507370515031a9409840632087a3a0738073507364726052847154715371a34184a742a7a67587a3a273527387a175a1a471a371))).map Grid.toRows)
private def box27686_25_gram761_run0 : Option (Grid 12) := box27686_25_gram761_run0Rows.map Grid.ofRows
private theorem box27686_25_gram761_run0_eq : (box27686_25_gram760_left.bind (run row27686Orientation.signs 32 0xa9408741527381738471a05170518741327090a38493a9838173a073507370515031a9409840632087a3a0738073507364726052847154715371a34184a742a7a67587a3a273527387a175a1a471a371)) = box27686_25_gram761_run0 := by decide +kernel

private def box27686_25_gram761_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram761_run0.bind (run row27686Orientation.signs 8 0xa9408741527381738471a05170518741))).map Grid.toRows)
private def box27686_25_gram761_run32 : Option (Grid 12) := box27686_25_gram761_run32Rows.map Grid.ofRows
private theorem box27686_25_gram761_run32_eq : (box27686_25_gram761_run0.bind (run row27686Orientation.signs 8 0xa9408741527381738471a05170518741)) = box27686_25_gram761_run32 := by decide +kernel

private theorem box27686_25_gram761_run : box27686_25_gram760_left.bind (run row27686Orientation.signs 40 0xa9408741527381738471a05170518741327090a38493a9838173a073507370515031a9409840632087a3a0738073507364726052847154715371a34184a742a7a67587a3a273527387a175a1a471a371) = box27686_25_gram761_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0xa9408741527381738471a05170518741327090a38493a9838173a073507370515031a9409840632087a3a0738073507364726052847154715371a34184a742a7a67587a3a273527387a175a1a471a371 box27686_25_gram761_run0_eq (box27686_25_gram761_run32_eq)

private def box27686_25_gram761_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram761_run32 0 0 3 7 (13781092813378) false).map Grid.toRows)
private def box27686_25_gram761_left : Option (Grid 12) := box27686_25_gram761_leftRows.map Grid.ofRows
private theorem box27686_25_gram761_left_eq : splitChild? row27686Orientation.signs box27686_25_gram761_run32 0 0 3 7 (13781092813378) false = box27686_25_gram761_left := by decide +kernel

private def box27686_25_gram761_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram761_run32 0 0 3 7 (13781092813378) true).map Grid.toRows)
private def box27686_25_gram761_right : Option (Grid 12) := box27686_25_gram761_rightRows.map Grid.ofRows
private theorem box27686_25_gram761_right_eq : splitChild? row27686Orientation.signs box27686_25_gram761_run32 0 0 3 7 (13781092813378) true = box27686_25_gram761_right := by decide +kernel

private def box27686_25_gram762_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram761_left.bind (run row27686Orientation.signs 32 0x529696a59574a693978395626352967192a0a940914096b861a5917487a392a390a3a983a2735273a073a65376536352a341403186213270a940984061a597a382a390a38493a983a2738273527381732173a0738073a6536352a3715371437170313270))).map Grid.toRows)
private def box27686_25_gram762_run0 : Option (Grid 12) := box27686_25_gram762_run0Rows.map Grid.ofRows
private theorem box27686_25_gram762_run0_eq : (box27686_25_gram761_left.bind (run row27686Orientation.signs 32 0x529696a59574a693978395626352967192a0a940914096b861a5917487a392a390a3a983a2735273a073a65376536352a341403186213270a940984061a597a382a390a38493a983a2738273527381732173a0738073a6536352a3715371437170313270)) = box27686_25_gram762_run0 := by decide +kernel

private def box27686_25_gram762_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram762_run0.bind (run row27686Orientation.signs 18 0x529696a59574a693978395626352967192a0a940914096b861a5917487a392a390a3a983))).map Grid.toRows)
private def box27686_25_gram762_run32 : Option (Grid 12) := box27686_25_gram762_run32Rows.map Grid.ofRows
private theorem box27686_25_gram762_run32_eq : (box27686_25_gram762_run0.bind (run row27686Orientation.signs 18 0x529696a59574a693978395626352967192a0a940914096b861a5917487a392a390a3a983)) = box27686_25_gram762_run32 := by decide +kernel

private theorem box27686_25_gram762_run : box27686_25_gram761_left.bind (run row27686Orientation.signs 50 0x529696a59574a693978395626352967192a0a940914096b861a5917487a392a390a3a983a2735273a073a65376536352a341403186213270a940984061a597a382a390a38493a983a2738273527381732173a0738073a6536352a3715371437170313270) = box27686_25_gram762_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x529696a59574a693978395626352967192a0a940914096b861a5917487a392a390a3a983a2735273a073a65376536352a341403186213270a940984061a597a382a390a38493a983a2738273527381732173a0738073a6536352a3715371437170313270 box27686_25_gram762_run0_eq (box27686_25_gram762_run32_eq)

def box27686_25_gram762 : Tree 12 := .close 50 0x529696a59574a693978395626352967192a0a940914096b861a5917487a392a390a3a983a2735273a073a65376536352a341403186213270a940984061a597a382a390a38493a983a2738273527381732173a0738073a6536352a3715371437170313270
private theorem box27686_25_gram762_checked : box27686_25_gram762.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram761_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram762_run (by decide +kernel)

private def box27686_25_gram763_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram761_right.bind (run row27686Orientation.signs 32 0x765476a375a3a693649354939683a9536492a382956263526481428195718471826186b963b996b8b39861a598a396a392a3a2738273527381736352967187419731a621862192a03270a9409840914061a597a387a382a390a38493a983a2738273527381732173a0738073a653765391436352a3716371437170313270))).map Grid.toRows)
private def box27686_25_gram763_run0 : Option (Grid 12) := box27686_25_gram763_run0Rows.map Grid.ofRows
private theorem box27686_25_gram763_run0_eq : (box27686_25_gram761_right.bind (run row27686Orientation.signs 32 0x765476a375a3a693649354939683a9536492a382956263526481428195718471826186b963b996b8b39861a598a396a392a3a2738273527381736352967187419731a621862192a03270a9409840914061a597a387a382a390a38493a983a2738273527381732173a0738073a653765391436352a3716371437170313270)) = box27686_25_gram763_run0 := by decide +kernel

private def box27686_25_gram763_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram763_run0.bind (run row27686Orientation.signs 31 0x765476a375a3a693649354939683a9536492a382956263526481428195718471826186b963b996b8b39861a598a396a392a3a27382735273817363529671))).map Grid.toRows)
private def box27686_25_gram763_run32 : Option (Grid 12) := box27686_25_gram763_run32Rows.map Grid.ofRows
private theorem box27686_25_gram763_run32_eq : (box27686_25_gram763_run0.bind (run row27686Orientation.signs 31 0x765476a375a3a693649354939683a9536492a382956263526481428195718471826186b963b996b8b39861a598a396a392a3a27382735273817363529671)) = box27686_25_gram763_run32 := by decide +kernel

private theorem box27686_25_gram763_run : box27686_25_gram761_right.bind (run row27686Orientation.signs 63 0x765476a375a3a693649354939683a9536492a382956263526481428195718471826186b963b996b8b39861a598a396a392a3a2738273527381736352967187419731a621862192a03270a9409840914061a597a387a382a390a38493a983a2738273527381732173a0738073a653765391436352a3716371437170313270) = box27686_25_gram763_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x765476a375a3a693649354939683a9536492a382956263526481428195718471826186b963b996b8b39861a598a396a392a3a2738273527381736352967187419731a621862192a03270a9409840914061a597a387a382a390a38493a983a2738273527381732173a0738073a653765391436352a3716371437170313270 box27686_25_gram763_run0_eq (box27686_25_gram763_run32_eq)

def box27686_25_gram763 : Tree 12 := .close 63 0x765476a375a3a693649354939683a9536492a382956263526481428195718471826186b963b996b8b39861a598a396a392a3a2738273527381736352967187419731a621862192a03270a9409840914061a597a387a382a390a38493a983a2738273527381732173a0738073a653765391436352a3716371437170313270
private theorem box27686_25_gram763_checked : box27686_25_gram763.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram761_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram763_run (by decide +kernel)

def box27686_25_gram761 : Tree 12 := .split 40 0xa9408741527381738471a05170518741327090a38493a9838173a073507370515031a9409840632087a3a0738073507364726052847154715371a34184a742a7a67587a3a273527387a175a1a471a371 3 7 (13781092813378) box27686_25_gram762 box27686_25_gram763
private theorem box27686_25_gram761_checked : box27686_25_gram761.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram760_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram761_run box27686_25_gram761_left_eq box27686_25_gram761_right_eq box27686_25_gram762_checked box27686_25_gram763_checked

private def box27686_25_gram764_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram760_right.bind (run row27686Orientation.signs 20 0x527332708471705150319840632087a380735073605254715371a34184a787a3527387a175a1a471))).map Grid.toRows)
private def box27686_25_gram764_run0 : Option (Grid 12) := box27686_25_gram764_run0Rows.map Grid.ofRows
private theorem box27686_25_gram764_run0_eq : (box27686_25_gram760_right.bind (run row27686Orientation.signs 20 0x527332708471705150319840632087a380735073605254715371a34184a787a3527387a175a1a471)) = box27686_25_gram764_run0 := by decide +kernel

private theorem box27686_25_gram764_run : box27686_25_gram760_right.bind (run row27686Orientation.signs 20 0x527332708471705150319840632087a380735073605254715371a34184a787a3527387a175a1a471) = box27686_25_gram764_run0 :=
  box27686_25_gram764_run0_eq

private def box27686_25_gram764_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram764_run0 0 0 3 7 (13781092813378) false).map Grid.toRows)
private def box27686_25_gram764_left : Option (Grid 12) := box27686_25_gram764_leftRows.map Grid.ofRows
private theorem box27686_25_gram764_left_eq : splitChild? row27686Orientation.signs box27686_25_gram764_run0 0 0 3 7 (13781092813378) false = box27686_25_gram764_left := by decide +kernel

private def box27686_25_gram764_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram764_run0 0 0 3 7 (13781092813378) true).map Grid.toRows)
private def box27686_25_gram764_right : Option (Grid 12) := box27686_25_gram764_rightRows.map Grid.ofRows
private theorem box27686_25_gram764_right_eq : splitChild? row27686Orientation.signs box27686_25_gram764_run0 0 0 3 7 (13781092813378) true = box27686_25_gram764_right := by decide +kernel

private def box27686_25_gram765_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram764_left.bind (run row27686Orientation.signs 32 0x61a576a2a62161a5a62161a5a62161a5a621a9409840914061a587a375a390a38493a983a27382732173a0738073a653635284715371a3413270a940984087a375a3a07380739143a37143717031))).map Grid.toRows)
private def box27686_25_gram765_run0 : Option (Grid 12) := box27686_25_gram765_run0Rows.map Grid.ofRows
private theorem box27686_25_gram765_run0_eq : (box27686_25_gram764_left.bind (run row27686Orientation.signs 32 0x61a576a2a62161a5a62161a5a62161a5a621a9409840914061a587a375a390a38493a983a27382732173a0738073a653635284715371a3413270a940984087a375a3a07380739143a37143717031)) = box27686_25_gram765_run0 := by decide +kernel

private def box27686_25_gram765_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram765_run0.bind (run row27686Orientation.signs 7 0x61a576a2a62161a5a62161a5a621))).map Grid.toRows)
private def box27686_25_gram765_run32 : Option (Grid 12) := box27686_25_gram765_run32Rows.map Grid.ofRows
private theorem box27686_25_gram765_run32_eq : (box27686_25_gram765_run0.bind (run row27686Orientation.signs 7 0x61a576a2a62161a5a62161a5a621)) = box27686_25_gram765_run32 := by decide +kernel

private theorem box27686_25_gram765_run : box27686_25_gram764_left.bind (run row27686Orientation.signs 39 0x61a576a2a62161a5a62161a5a62161a5a621a9409840914061a587a375a390a38493a983a27382732173a0738073a653635284715371a3413270a940984087a375a3a07380739143a37143717031) = box27686_25_gram765_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x61a576a2a62161a5a62161a5a62161a5a621a9409840914061a587a375a390a38493a983a27382732173a0738073a653635284715371a3413270a940984087a375a3a07380739143a37143717031 box27686_25_gram765_run0_eq (box27686_25_gram765_run32_eq)

private def box27686_25_gram765_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram765_run32 0 0 1 7 (-78169362169768) false).map Grid.toRows)
private def box27686_25_gram765_left : Option (Grid 12) := box27686_25_gram765_leftRows.map Grid.ofRows
private theorem box27686_25_gram765_left_eq : splitChild? row27686Orientation.signs box27686_25_gram765_run32 0 0 1 7 (-78169362169768) false = box27686_25_gram765_left := by decide +kernel

private def box27686_25_gram765_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram765_run32 0 0 1 7 (-78169362169768) true).map Grid.toRows)
private def box27686_25_gram765_right : Option (Grid 12) := box27686_25_gram765_rightRows.map Grid.ofRows
private theorem box27686_25_gram765_right_eq : splitChild? row27686Orientation.signs box27686_25_gram765_run32 0 0 1 7 (-78169362169768) true = box27686_25_gram765_right := by decide +kernel

private def box27686_25_gram766_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram765_left.bind (run row27686Orientation.signs 32 0x96b898b696a59873956296719571a6218621762192a08270a9409740914086b961a597a387a375a390a380a3a9839873a273527381732173a0738073914375a19671a471a37153714371974197317031a621))).map Grid.toRows)
private def box27686_25_gram766_run0 : Option (Grid 12) := box27686_25_gram766_run0Rows.map Grid.ofRows
private theorem box27686_25_gram766_run0_eq : (box27686_25_gram765_left.bind (run row27686Orientation.signs 32 0x96b898b696a59873956296719571a6218621762192a08270a9409740914086b961a597a387a375a390a380a3a9839873a273527381732173a0738073914375a19671a471a37153714371974197317031a621)) = box27686_25_gram766_run0 := by decide +kernel

private def box27686_25_gram766_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram766_run0.bind (run row27686Orientation.signs 9 0x96b898b696a59873956296719571a6218621))).map Grid.toRows)
private def box27686_25_gram766_run32 : Option (Grid 12) := box27686_25_gram766_run32Rows.map Grid.ofRows
private theorem box27686_25_gram766_run32_eq : (box27686_25_gram766_run0.bind (run row27686Orientation.signs 9 0x96b898b696a59873956296719571a6218621)) = box27686_25_gram766_run32 := by decide +kernel

private theorem box27686_25_gram766_run : box27686_25_gram765_left.bind (run row27686Orientation.signs 41 0x96b898b696a59873956296719571a6218621762192a08270a9409740914086b961a597a387a375a390a380a3a9839873a273527381732173a0738073914375a19671a471a37153714371974197317031a621) = box27686_25_gram766_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x96b898b696a59873956296719571a6218621762192a08270a9409740914086b961a597a387a375a390a380a3a9839873a273527381732173a0738073914375a19671a471a37153714371974197317031a621 box27686_25_gram766_run0_eq (box27686_25_gram766_run32_eq)

def box27686_25_gram766 : Tree 12 := .close 41 0x96b898b696a59873956296719571a6218621762192a08270a9409740914086b961a597a387a375a390a380a3a9839873a273527381732173a0738073914375a19671a471a37153714371974197317031a621
private theorem box27686_25_gram766_checked : box27686_25_gram766.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram765_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram766_run (by decide +kernel)

private def box27686_25_gram767_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram765_right.bind (run row27686Orientation.signs 32 0x63a996b898b6a6859873857363529671857153719731862182703270a94086b997a387a375a390a380a3a9838273527381732173a0738073914387a175a19671a471a37153714371973170317621))).map Grid.toRows)
private def box27686_25_gram767_run0 : Option (Grid 12) := box27686_25_gram767_run0Rows.map Grid.ofRows
private theorem box27686_25_gram767_run0_eq : (box27686_25_gram765_right.bind (run row27686Orientation.signs 32 0x63a996b898b6a6859873857363529671857153719731862182703270a94086b997a387a375a390a380a3a9838273527381732173a0738073914387a175a19671a471a37153714371973170317621)) = box27686_25_gram767_run0 := by decide +kernel

private def box27686_25_gram767_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram767_run0.bind (run row27686Orientation.signs 7 0x63a996b898b6a685987385736352))).map Grid.toRows)
private def box27686_25_gram767_run32 : Option (Grid 12) := box27686_25_gram767_run32Rows.map Grid.ofRows
private theorem box27686_25_gram767_run32_eq : (box27686_25_gram767_run0.bind (run row27686Orientation.signs 7 0x63a996b898b6a685987385736352)) = box27686_25_gram767_run32 := by decide +kernel

private theorem box27686_25_gram767_run : box27686_25_gram765_right.bind (run row27686Orientation.signs 39 0x63a996b898b6a6859873857363529671857153719731862182703270a94086b997a387a375a390a380a3a9838273527381732173a0738073914387a175a19671a471a37153714371973170317621) = box27686_25_gram767_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x63a996b898b6a6859873857363529671857153719731862182703270a94086b997a387a375a390a380a3a9838273527381732173a0738073914387a175a19671a471a37153714371973170317621 box27686_25_gram767_run0_eq (box27686_25_gram767_run32_eq)

def box27686_25_gram767 : Tree 12 := .close 39 0x63a996b898b6a6859873857363529671857153719731862182703270a94086b997a387a375a390a380a3a9838273527381732173a0738073914387a175a19671a471a37153714371973170317621
private theorem box27686_25_gram767_checked : box27686_25_gram767.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram765_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram767_run (by decide +kernel)

def box27686_25_gram765 : Tree 12 := .split 39 0x61a576a2a62161a5a62161a5a62161a5a621a9409840914061a587a375a390a38493a983a27382732173a0738073a653635284715371a3413270a940984087a375a3a07380739143a37143717031 1 7 (-78169362169768) box27686_25_gram766 box27686_25_gram767
private theorem box27686_25_gram765_checked : box27686_25_gram765.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram764_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram765_run box27686_25_gram765_left_eq box27686_25_gram765_right_eq box27686_25_gram766_checked box27686_25_gram767_checked

private def box27686_25_gram768_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram764_right.bind (run row27686Orientation.signs 32 0x765476a375a3a6936493a98396836492a38263727691648196718471826186b996b898b661a598739671a6218621762186b996b861a58273817387a196716451a62186219740914061a590a398738273817376a287a1a621a9409840974061a592a390a38493a983a27381732173a051973142314031a6213270a940984061a587a38493a2732173a07380735073a65391436352a37163715371437170313270))).map Grid.toRows)
private def box27686_25_gram768_run0 : Option (Grid 12) := box27686_25_gram768_run0Rows.map Grid.ofRows
private theorem box27686_25_gram768_run0_eq : (box27686_25_gram764_right.bind (run row27686Orientation.signs 32 0x765476a375a3a6936493a98396836492a38263727691648196718471826186b996b898b661a598739671a6218621762186b996b861a58273817387a196716451a62186219740914061a590a398738273817376a287a1a621a9409840974061a592a390a38493a983a27381732173a051973142314031a6213270a940984061a587a38493a2732173a07380735073a65391436352a37163715371437170313270)) = box27686_25_gram768_run0 := by decide +kernel

private def box27686_25_gram768_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram768_run0.bind (run row27686Orientation.signs 32 0x765476a375a3a6936493a98396836492a38263727691648196718471826186b996b898b661a598739671a6218621762186b996b861a58273817387a196716451a62186219740914061a590a398738273817376a287a1a621a9409840974061a5))).map Grid.toRows)
private def box27686_25_gram768_run32 : Option (Grid 12) := box27686_25_gram768_run32Rows.map Grid.ofRows
private theorem box27686_25_gram768_run32_eq : (box27686_25_gram768_run0.bind (run row27686Orientation.signs 32 0x765476a375a3a6936493a98396836492a38263727691648196718471826186b996b898b661a598739671a6218621762186b996b861a58273817387a196716451a62186219740914061a590a398738273817376a287a1a621a9409840974061a5)) = box27686_25_gram768_run32 := by decide +kernel

private def box27686_25_gram768_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram768_run32.bind (run row27686Orientation.signs 16 0x765476a375a3a6936493a98396836492a38263727691648196718471826186b9))).map Grid.toRows)
private def box27686_25_gram768_run64 : Option (Grid 12) := box27686_25_gram768_run64Rows.map Grid.ofRows
private theorem box27686_25_gram768_run64_eq : (box27686_25_gram768_run32.bind (run row27686Orientation.signs 16 0x765476a375a3a6936493a98396836492a38263727691648196718471826186b9)) = box27686_25_gram768_run64 := by decide +kernel

private theorem box27686_25_gram768_run : box27686_25_gram764_right.bind (run row27686Orientation.signs 80 0x765476a375a3a6936493a98396836492a38263727691648196718471826186b996b898b661a598739671a6218621762186b996b861a58273817387a196716451a62186219740914061a590a398738273817376a287a1a621a9409840974061a592a390a38493a983a27381732173a051973142314031a6213270a940984061a587a38493a2732173a07380735073a65391436352a37163715371437170313270) = box27686_25_gram768_run64 :=
  run_from_eq row27686Orientation.signs 32 48 0x765476a375a3a6936493a98396836492a38263727691648196718471826186b996b898b661a598739671a6218621762186b996b861a58273817387a196716451a62186219740914061a590a398738273817376a287a1a621a9409840974061a592a390a38493a983a27381732173a051973142314031a6213270a940984061a587a38493a2732173a07380735073a65391436352a37163715371437170313270 box27686_25_gram768_run0_eq (run_from_eq row27686Orientation.signs 32 16 0x765476a375a3a6936493a98396836492a38263727691648196718471826186b996b898b661a598739671a6218621762186b996b861a58273817387a196716451a62186219740914061a590a398738273817376a287a1a621a9409840974061a5 box27686_25_gram768_run32_eq (box27686_25_gram768_run64_eq))

def box27686_25_gram768 : Tree 12 := .close 80 0x765476a375a3a6936493a98396836492a38263727691648196718471826186b996b898b661a598739671a6218621762186b996b861a58273817387a196716451a62186219740914061a590a398738273817376a287a1a621a9409840974061a592a390a38493a983a27381732173a051973142314031a6213270a940984061a587a38493a2732173a07380735073a65391436352a37163715371437170313270
private theorem box27686_25_gram768_checked : box27686_25_gram768.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram764_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram768_run (by decide +kernel)

def box27686_25_gram764 : Tree 12 := .split 20 0x527332708471705150319840632087a380735073605254715371a34184a787a3527387a175a1a471 3 7 (13781092813378) box27686_25_gram765 box27686_25_gram768
private theorem box27686_25_gram764_checked : box27686_25_gram764.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram760_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram764_run box27686_25_gram764_left_eq box27686_25_gram764_right_eq box27686_25_gram765_checked box27686_25_gram768_checked

def box27686_25_gram760 : Tree 12 := .split 8 0x503140313270a3716371537143717031 1 10 (129175673960916) box27686_25_gram761 box27686_25_gram764
private theorem box27686_25_gram760_checked : box27686_25_gram760.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram754_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram760_run box27686_25_gram760_left_eq box27686_25_gram760_right_eq box27686_25_gram761_checked box27686_25_gram764_checked

def box27686_25_gram754 : Tree 12 := .split 0 0x0 1 7 (-83839848594067) box27686_25_gram755 box27686_25_gram760
theorem box27686_25_gram754_checked : box27686_25_gram754.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram732_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram754_run box27686_25_gram754_left_eq box27686_25_gram754_right_eq box27686_25_gram755_checked box27686_25_gram760_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
