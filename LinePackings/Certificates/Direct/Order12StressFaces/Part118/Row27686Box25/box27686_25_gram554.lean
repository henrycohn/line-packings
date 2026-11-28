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
private theorem box27686_25_gram554_run : box27686_25_gram540_right.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram540_right :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram540_right

private def box27686_25_gram554_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram540_right 0 0 1 7 (-106521794291262) false).map Grid.toRows)
private def box27686_25_gram554_left : Option (Grid 12) := box27686_25_gram554_leftRows.map Grid.ofRows
private theorem box27686_25_gram554_left_eq : splitChild? row27686Orientation.signs box27686_25_gram540_right 0 0 1 7 (-106521794291262) false = box27686_25_gram554_left := by decide +kernel

private def box27686_25_gram554_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram540_right 0 0 1 7 (-106521794291262) true).map Grid.toRows)
private def box27686_25_gram554_right : Option (Grid 12) := box27686_25_gram554_rightRows.map Grid.ofRows
private theorem box27686_25_gram554_right_eq : splitChild? row27686Orientation.signs box27686_25_gram540_right 0 0 1 7 (-106521794291262) true = box27686_25_gram554_right := by decide +kernel

private def box27686_25_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram554_left.bind (run row27686Orientation.signs 18 0x8493984084939840847187938493807398714031974087a3a073a471a371437197417031))).map Grid.toRows)
private def box27686_25_gram555_run0 : Option (Grid 12) := box27686_25_gram555_run0Rows.map Grid.ofRows
private theorem box27686_25_gram555_run0_eq : (box27686_25_gram554_left.bind (run row27686Orientation.signs 18 0x8493984084939840847187938493807398714031974087a3a073a471a371437197417031)) = box27686_25_gram555_run0 := by decide +kernel

private theorem box27686_25_gram555_run : box27686_25_gram554_left.bind (run row27686Orientation.signs 18 0x8493984084939840847187938493807398714031974087a3a073a471a371437197417031) = box27686_25_gram555_run0 :=
  box27686_25_gram555_run0_eq

private def box27686_25_gram555_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram555_run0 0 0 1 10 (129175673960916) false).map Grid.toRows)
private def box27686_25_gram555_left : Option (Grid 12) := box27686_25_gram555_leftRows.map Grid.ofRows
private theorem box27686_25_gram555_left_eq : splitChild? row27686Orientation.signs box27686_25_gram555_run0 0 0 1 10 (129175673960916) false = box27686_25_gram555_left := by decide +kernel

private def box27686_25_gram555_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram555_run0 0 0 1 10 (129175673960916) true).map Grid.toRows)
private def box27686_25_gram555_right : Option (Grid 12) := box27686_25_gram555_rightRows.map Grid.ofRows
private theorem box27686_25_gram555_right_eq : splitChild? row27686Orientation.signs box27686_25_gram555_run0 0 0 1 10 (129175673960916) true = box27686_25_gram555_right := by decide +kernel

private def box27686_25_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram555_left.bind (run row27686Orientation.signs 18 0x40a880a7a0948793a98398738073a341a490a94090a4a09487a3a983a471a371a341a041))).map Grid.toRows)
private def box27686_25_gram556_run0 : Option (Grid 12) := box27686_25_gram556_run0Rows.map Grid.ofRows
private theorem box27686_25_gram556_run0_eq : (box27686_25_gram555_left.bind (run row27686Orientation.signs 18 0x40a880a7a0948793a98398738073a341a490a94090a4a09487a3a983a471a371a341a041)) = box27686_25_gram556_run0 := by decide +kernel

private theorem box27686_25_gram556_run : box27686_25_gram555_left.bind (run row27686Orientation.signs 18 0x40a880a7a0948793a98398738073a341a490a94090a4a09487a3a983a471a371a341a041) = box27686_25_gram556_run0 :=
  box27686_25_gram556_run0_eq

def box27686_25_gram556 : Tree 12 := .close 18 0x40a880a7a0948793a98398738073a341a490a94090a4a09487a3a983a471a371a341a041
private theorem box27686_25_gram556_checked : box27686_25_gram556.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram555_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram556_run (by decide +kernel)

private def box27686_25_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram555_right.bind (run row27686Orientation.signs 6 0xa940974087a375a1a471a371))).map Grid.toRows)
private def box27686_25_gram557_run0 : Option (Grid 12) := box27686_25_gram557_run0Rows.map Grid.ofRows
private theorem box27686_25_gram557_run0_eq : (box27686_25_gram555_right.bind (run row27686Orientation.signs 6 0xa940974087a375a1a471a371)) = box27686_25_gram557_run0 := by decide +kernel

private theorem box27686_25_gram557_run : box27686_25_gram555_right.bind (run row27686Orientation.signs 6 0xa940974087a375a1a471a371) = box27686_25_gram557_run0 :=
  box27686_25_gram557_run0_eq

private def box27686_25_gram557_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram557_run0 0 0 3 7 (-9832174715745) false).map Grid.toRows)
private def box27686_25_gram557_left : Option (Grid 12) := box27686_25_gram557_leftRows.map Grid.ofRows
private theorem box27686_25_gram557_left_eq : splitChild? row27686Orientation.signs box27686_25_gram557_run0 0 0 3 7 (-9832174715745) false = box27686_25_gram557_left := by decide +kernel

private def box27686_25_gram557_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram557_run0 0 0 3 7 (-9832174715745) true).map Grid.toRows)
private def box27686_25_gram557_right : Option (Grid 12) := box27686_25_gram557_rightRows.map Grid.ofRows
private theorem box27686_25_gram557_right_eq : splitChild? row27686Orientation.signs box27686_25_gram557_run0 0 0 3 7 (-9832174715745) true = box27686_25_gram557_right := by decide +kernel

private def box27686_25_gram558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram557_left.bind (run row27686Orientation.signs 31 0x52b6b573b273b732b781b7a8b2658793b573ba81b398b198b193b783987352739173817332709740b398b79497a387a390a38793a9839873a37153717031))).map Grid.toRows)
private def box27686_25_gram558_run0 : Option (Grid 12) := box27686_25_gram558_run0Rows.map Grid.ofRows
private theorem box27686_25_gram558_run0_eq : (box27686_25_gram557_left.bind (run row27686Orientation.signs 31 0x52b6b573b273b732b781b7a8b2658793b573ba81b398b198b193b783987352739173817332709740b398b79497a387a390a38793a9839873a37153717031)) = box27686_25_gram558_run0 := by decide +kernel

private theorem box27686_25_gram558_run : box27686_25_gram557_left.bind (run row27686Orientation.signs 31 0x52b6b573b273b732b781b7a8b2658793b573ba81b398b198b193b783987352739173817332709740b398b79497a387a390a38793a9839873a37153717031) = box27686_25_gram558_run0 :=
  box27686_25_gram558_run0_eq

def box27686_25_gram558 : Tree 12 := .close 31 0x52b6b573b273b732b781b7a8b2658793b573ba81b398b198b193b783987352739173817332709740b398b79497a387a390a38793a9839873a37153717031
private theorem box27686_25_gram558_checked : box27686_25_gram558.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram557_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram558_run (by decide +kernel)

private def box27686_25_gram559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram557_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b352b732b281b7a8b398b19852b6b1a5b265917497a387a3b2a38793a9839873b573a27382738173ba81b781a341a4909740b398b198b794917497a387a38793b193a983987352739173817321739073a051a341a041403132709740b39897a387a390a38793a98398735073a371537143717031))).map Grid.toRows)
private def box27686_25_gram559_run0 : Option (Grid 12) := box27686_25_gram559_run0Rows.map Grid.ofRows
private theorem box27686_25_gram559_run0_eq : (box27686_25_gram557_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b352b732b281b7a8b398b19852b6b1a5b265917497a387a3b2a38793a9839873b573a27382738173ba81b781a341a4909740b398b198b794917497a387a38793b193a983987352739173817321739073a051a341a041403132709740b39897a387a390a38793a98398735073a371537143717031)) = box27686_25_gram559_run0 := by decide +kernel

private def box27686_25_gram559_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram559_run0.bind (run row27686Orientation.signs 31 0xb265b573b273b753b562b352b732b281b7a8b398b19852b6b1a5b265917497a387a3b2a38793a9839873b573a27382738173ba81b781a341a4909740b398))).map Grid.toRows)
private def box27686_25_gram559_run32 : Option (Grid 12) := box27686_25_gram559_run32Rows.map Grid.ofRows
private theorem box27686_25_gram559_run32_eq : (box27686_25_gram559_run0.bind (run row27686Orientation.signs 31 0xb265b573b273b753b562b352b732b281b7a8b398b19852b6b1a5b265917497a387a3b2a38793a9839873b573a27382738173ba81b781a341a4909740b398)) = box27686_25_gram559_run32 := by decide +kernel

private theorem box27686_25_gram559_run : box27686_25_gram557_right.bind (run row27686Orientation.signs 63 0xb265b573b273b753b562b352b732b281b7a8b398b19852b6b1a5b265917497a387a3b2a38793a9839873b573a27382738173ba81b781a341a4909740b398b198b794917497a387a38793b193a983987352739173817321739073a051a341a041403132709740b39897a387a390a38793a98398735073a371537143717031) = box27686_25_gram559_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0xb265b573b273b753b562b352b732b281b7a8b398b19852b6b1a5b265917497a387a3b2a38793a9839873b573a27382738173ba81b781a341a4909740b398b198b794917497a387a38793b193a983987352739173817321739073a051a341a041403132709740b39897a387a390a38793a98398735073a371537143717031 box27686_25_gram559_run0_eq (box27686_25_gram559_run32_eq)

def box27686_25_gram559 : Tree 12 := .close 63 0xb265b573b273b753b562b352b732b281b7a8b398b19852b6b1a5b265917497a387a3b2a38793a9839873b573a27382738173ba81b781a341a4909740b398b198b794917497a387a38793b193a983987352739173817321739073a051a341a041403132709740b39897a387a390a38793a98398735073a371537143717031
private theorem box27686_25_gram559_checked : box27686_25_gram559.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram557_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram559_run (by decide +kernel)

def box27686_25_gram557 : Tree 12 := .split 6 0xa940974087a375a1a471a371 3 7 (-9832174715745) box27686_25_gram558 box27686_25_gram559
private theorem box27686_25_gram557_checked : box27686_25_gram557.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram555_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram557_run box27686_25_gram557_left_eq box27686_25_gram557_right_eq box27686_25_gram558_checked box27686_25_gram559_checked

def box27686_25_gram555 : Tree 12 := .split 18 0x8493984084939840847187938493807398714031974087a3a073a471a371437197417031 1 10 (129175673960916) box27686_25_gram556 box27686_25_gram557
private theorem box27686_25_gram555_checked : box27686_25_gram555.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram554_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram555_run box27686_25_gram555_left_eq box27686_25_gram555_right_eq box27686_25_gram556_checked box27686_25_gram557_checked

private def box27686_25_gram560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram554_right.bind (run row27686Orientation.signs 13 0x8471879384939871974091409741403187a39143a37143717031))).map Grid.toRows)
private def box27686_25_gram560_run0 : Option (Grid 12) := box27686_25_gram560_run0Rows.map Grid.ofRows
private theorem box27686_25_gram560_run0_eq : (box27686_25_gram554_right.bind (run row27686Orientation.signs 13 0x8471879384939871974091409741403187a39143a37143717031)) = box27686_25_gram560_run0 := by decide +kernel

private theorem box27686_25_gram560_run : box27686_25_gram554_right.bind (run row27686Orientation.signs 13 0x8471879384939871974091409741403187a39143a37143717031) = box27686_25_gram560_run0 :=
  box27686_25_gram560_run0_eq

private def box27686_25_gram560_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram560_run0 0 0 1 10 (129175673960916) false).map Grid.toRows)
private def box27686_25_gram560_left : Option (Grid 12) := box27686_25_gram560_leftRows.map Grid.ofRows
private theorem box27686_25_gram560_left_eq : splitChild? row27686Orientation.signs box27686_25_gram560_run0 0 0 1 10 (129175673960916) false = box27686_25_gram560_left := by decide +kernel

private def box27686_25_gram560_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram560_run0 0 0 1 10 (129175673960916) true).map Grid.toRows)
private def box27686_25_gram560_right : Option (Grid 12) := box27686_25_gram560_rightRows.map Grid.ofRows
private theorem box27686_25_gram560_right_eq : splitChild? row27686Orientation.signs box27686_25_gram560_run0 0 0 1 10 (129175673960916) true = box27686_25_gram560_right := by decide +kernel

private def box27686_25_gram561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram560_left.bind (run row27686Orientation.signs 32 0xb562b28152b6b175b265b5738273b1738173b352b7328741b7a8b265b573b792ba3284a18741b7a8b265b5738173b7928741b398b26592a39873b573a273527381732173ba81b781847132709740b398b198b193978398737051503192a0a940b398b794917487a390a387938493a98397839873a2735371a341a041a940984087a380a3a073507375a1a471a371))).map Grid.toRows)
private def box27686_25_gram561_run0 : Option (Grid 12) := box27686_25_gram561_run0Rows.map Grid.ofRows
private theorem box27686_25_gram561_run0_eq : (box27686_25_gram560_left.bind (run row27686Orientation.signs 32 0xb562b28152b6b175b265b5738273b1738173b352b7328741b7a8b265b573b792ba3284a18741b7a8b265b5738173b7928741b398b26592a39873b573a273527381732173ba81b781847132709740b398b198b193978398737051503192a0a940b398b794917487a390a387938493a98397839873a2735371a341a041a940984087a380a3a073507375a1a471a371)) = box27686_25_gram561_run0 := by decide +kernel

private def box27686_25_gram561_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram561_run0.bind (run row27686Orientation.signs 32 0xb562b28152b6b175b265b5738273b1738173b352b7328741b7a8b265b573b792ba3284a18741b7a8b265b5738173b7928741b398b26592a39873b573a273527381732173ba81b781847132709740))).map Grid.toRows)
private def box27686_25_gram561_run32 : Option (Grid 12) := box27686_25_gram561_run32Rows.map Grid.ofRows
private theorem box27686_25_gram561_run32_eq : (box27686_25_gram561_run0.bind (run row27686Orientation.signs 32 0xb562b28152b6b175b265b5738273b1738173b352b7328741b7a8b265b573b792ba3284a18741b7a8b265b5738173b7928741b398b26592a39873b573a273527381732173ba81b781847132709740)) = box27686_25_gram561_run32 := by decide +kernel

private def box27686_25_gram561_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram561_run32.bind (run row27686Orientation.signs 7 0xb562b28152b6b175b265b5738273))).map Grid.toRows)
private def box27686_25_gram561_run64 : Option (Grid 12) := box27686_25_gram561_run64Rows.map Grid.ofRows
private theorem box27686_25_gram561_run64_eq : (box27686_25_gram561_run32.bind (run row27686Orientation.signs 7 0xb562b28152b6b175b265b5738273)) = box27686_25_gram561_run64 := by decide +kernel

private theorem box27686_25_gram561_run : box27686_25_gram560_left.bind (run row27686Orientation.signs 71 0xb562b28152b6b175b265b5738273b1738173b352b7328741b7a8b265b573b792ba3284a18741b7a8b265b5738173b7928741b398b26592a39873b573a273527381732173ba81b781847132709740b398b198b193978398737051503192a0a940b398b794917487a390a387938493a98397839873a2735371a341a041a940984087a380a3a073507375a1a471a371) = box27686_25_gram561_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0xb562b28152b6b175b265b5738273b1738173b352b7328741b7a8b265b573b792ba3284a18741b7a8b265b5738173b7928741b398b26592a39873b573a273527381732173ba81b781847132709740b398b198b193978398737051503192a0a940b398b794917487a390a387938493a98397839873a2735371a341a041a940984087a380a3a073507375a1a471a371 box27686_25_gram561_run0_eq (run_from_eq row27686Orientation.signs 32 7 0xb562b28152b6b175b265b5738273b1738173b352b7328741b7a8b265b573b792ba3284a18741b7a8b265b5738173b7928741b398b26592a39873b573a273527381732173ba81b781847132709740 box27686_25_gram561_run32_eq (box27686_25_gram561_run64_eq))

def box27686_25_gram561 : Tree 12 := .close 71 0xb562b28152b6b175b265b5738273b1738173b352b7328741b7a8b265b573b792ba3284a18741b7a8b265b5738173b7928741b398b26592a39873b573a273527381732173ba81b781847132709740b398b198b193978398737051503192a0a940b398b794917487a390a387938493a98397839873a2735371a341a041a940984087a380a3a073507375a1a471a371
private theorem box27686_25_gram561_checked : box27686_25_gram561.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram560_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram561_run (by decide +kernel)

private def box27686_25_gram562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram560_right.bind (run row27686Orientation.signs 9 0xa94098408073a05187a375a1a471a371a041))).map Grid.toRows)
private def box27686_25_gram562_run0 : Option (Grid 12) := box27686_25_gram562_run0Rows.map Grid.ofRows
private theorem box27686_25_gram562_run0_eq : (box27686_25_gram560_right.bind (run row27686Orientation.signs 9 0xa94098408073a05187a375a1a471a371a041)) = box27686_25_gram562_run0 := by decide +kernel

private theorem box27686_25_gram562_run : box27686_25_gram560_right.bind (run row27686Orientation.signs 9 0xa94098408073a05187a375a1a471a371a041) = box27686_25_gram562_run0 :=
  box27686_25_gram562_run0_eq

private def box27686_25_gram562_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram562_run0 0 0 3 7 (-9832174715745) false).map Grid.toRows)
private def box27686_25_gram562_left : Option (Grid 12) := box27686_25_gram562_leftRows.map Grid.ofRows
private theorem box27686_25_gram562_left_eq : splitChild? row27686Orientation.signs box27686_25_gram562_run0 0 0 3 7 (-9832174715745) false = box27686_25_gram562_left := by decide +kernel

private def box27686_25_gram562_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram562_run0 0 0 3 7 (-9832174715745) true).map Grid.toRows)
private def box27686_25_gram562_right : Option (Grid 12) := box27686_25_gram562_rightRows.map Grid.ofRows
private theorem box27686_25_gram562_right_eq : splitChild? row27686Orientation.signs box27686_25_gram562_run0 0 0 3 7 (-9832174715745) true = box27686_25_gram562_right := by decide +kernel

private def box27686_25_gram563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram562_left.bind (run row27686Orientation.signs 25 0xb7836320b398879398738273527360525031403132709740b79497a387a390a38793a9835273a073a3715371437170313270))).map Grid.toRows)
private def box27686_25_gram563_run0 : Option (Grid 12) := box27686_25_gram563_run0Rows.map Grid.ofRows
private theorem box27686_25_gram563_run0_eq : (box27686_25_gram562_left.bind (run row27686Orientation.signs 25 0xb7836320b398879398738273527360525031403132709740b79497a387a390a38793a9835273a073a3715371437170313270)) = box27686_25_gram563_run0 := by decide +kernel

private theorem box27686_25_gram563_run : box27686_25_gram562_left.bind (run row27686Orientation.signs 25 0xb7836320b398879398738273527360525031403132709740b79497a387a390a38793a9835273a073a3715371437170313270) = box27686_25_gram563_run0 :=
  box27686_25_gram563_run0_eq

private def box27686_25_gram563_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram563_run0 0 0 1 7 (-100851307866963) false).map Grid.toRows)
private def box27686_25_gram563_left : Option (Grid 12) := box27686_25_gram563_leftRows.map Grid.ofRows
private theorem box27686_25_gram563_left_eq : splitChild? row27686Orientation.signs box27686_25_gram563_run0 0 0 1 7 (-100851307866963) false = box27686_25_gram563_left := by decide +kernel

private def box27686_25_gram563_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram563_run0 0 0 1 7 (-100851307866963) true).map Grid.toRows)
private def box27686_25_gram563_right : Option (Grid 12) := box27686_25_gram563_rightRows.map Grid.ofRows
private theorem box27686_25_gram563_right_eq : splitChild? row27686Orientation.signs box27686_25_gram563_run0 0 0 1 7 (-100851307866963) true = box27686_25_gram563_right := by decide +kernel

private def box27686_25_gram564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram563_left.bind (run row27686Orientation.signs 31 0x529696a5a67592a396735273a65376926352957192a096703270a9409740917497a395a392a390a3a983a2735273a073765375a1a471a371637153717031))).map Grid.toRows)
private def box27686_25_gram564_run0 : Option (Grid 12) := box27686_25_gram564_run0Rows.map Grid.ofRows
private theorem box27686_25_gram564_run0_eq : (box27686_25_gram563_left.bind (run row27686Orientation.signs 31 0x529696a5a67592a396735273a65376926352957192a096703270a9409740917497a395a392a390a3a983a2735273a073765375a1a471a371637153717031)) = box27686_25_gram564_run0 := by decide +kernel

private theorem box27686_25_gram564_run : box27686_25_gram563_left.bind (run row27686Orientation.signs 31 0x529696a5a67592a396735273a65376926352957192a096703270a9409740917497a395a392a390a3a983a2735273a073765375a1a471a371637153717031) = box27686_25_gram564_run0 :=
  box27686_25_gram564_run0_eq

def box27686_25_gram564 : Tree 12 := .close 31 0x529696a5a67592a396735273a65376926352957192a096703270a9409740917497a395a392a390a3a983a2735273a073765375a1a471a371637153717031
private theorem box27686_25_gram564_checked : box27686_25_gram564.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram563_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram564_run (by decide +kernel)

private def box27686_25_gram565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram563_right.bind (run row27686Orientation.signs 32 0x63b996b8b398b37575a398739673b573b79276926352763296a15371862192a082703270a940974061a5a675b265b794917497a387a392a380a3a983b573a273527381732173a0738073a653635275a1a471a371637153717031))).map Grid.toRows)
private def box27686_25_gram565_run0 : Option (Grid 12) := box27686_25_gram565_run0Rows.map Grid.ofRows
private theorem box27686_25_gram565_run0_eq : (box27686_25_gram563_right.bind (run row27686Orientation.signs 32 0x63b996b8b398b37575a398739673b573b79276926352763296a15371862192a082703270a940974061a5a675b265b794917497a387a392a380a3a983b573a273527381732173a0738073a653635275a1a471a371637153717031)) = box27686_25_gram565_run0 := by decide +kernel

private def box27686_25_gram565_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram565_run0.bind (run row27686Orientation.signs 13 0x63b996b8b398b37575a398739673b573b79276926352763296a1))).map Grid.toRows)
private def box27686_25_gram565_run32 : Option (Grid 12) := box27686_25_gram565_run32Rows.map Grid.ofRows
private theorem box27686_25_gram565_run32_eq : (box27686_25_gram565_run0.bind (run row27686Orientation.signs 13 0x63b996b8b398b37575a398739673b573b79276926352763296a1)) = box27686_25_gram565_run32 := by decide +kernel

private theorem box27686_25_gram565_run : box27686_25_gram563_right.bind (run row27686Orientation.signs 45 0x63b996b8b398b37575a398739673b573b79276926352763296a15371862192a082703270a940974061a5a675b265b794917497a387a392a380a3a983b573a273527381732173a0738073a653635275a1a471a371637153717031) = box27686_25_gram565_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x63b996b8b398b37575a398739673b573b79276926352763296a15371862192a082703270a940974061a5a675b265b794917497a387a392a380a3a983b573a273527381732173a0738073a653635275a1a471a371637153717031 box27686_25_gram565_run0_eq (box27686_25_gram565_run32_eq)

def box27686_25_gram565 : Tree 12 := .close 45 0x63b996b8b398b37575a398739673b573b79276926352763296a15371862192a082703270a940974061a5a675b265b794917497a387a392a380a3a983b573a273527381732173a0738073a653635275a1a471a371637153717031
private theorem box27686_25_gram565_checked : box27686_25_gram565.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram563_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram565_run (by decide +kernel)

def box27686_25_gram563 : Tree 12 := .split 25 0xb7836320b398879398738273527360525031403132709740b79497a387a390a38793a9835273a073a3715371437170313270 1 7 (-100851307866963) box27686_25_gram564 box27686_25_gram565
private theorem box27686_25_gram563_checked : box27686_25_gram563.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram562_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram563_run box27686_25_gram563_left_eq box27686_25_gram563_right_eq box27686_25_gram564_checked box27686_25_gram565_checked

private def box27686_25_gram566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram562_right.bind (run row27686Orientation.signs 26 0xb7838273b398879398736052a94097406320b79497a387a390a3a98352736052a0514031327052735073a3715371437170313270))).map Grid.toRows)
private def box27686_25_gram566_run0 : Option (Grid 12) := box27686_25_gram566_run0Rows.map Grid.ofRows
private theorem box27686_25_gram566_run0_eq : (box27686_25_gram562_right.bind (run row27686Orientation.signs 26 0xb7838273b398879398736052a94097406320b79497a387a390a3a98352736052a0514031327052735073a3715371437170313270)) = box27686_25_gram566_run0 := by decide +kernel

private theorem box27686_25_gram566_run : box27686_25_gram562_right.bind (run row27686Orientation.signs 26 0xb7838273b398879398736052a94097406320b79497a387a390a3a98352736052a0514031327052735073a3715371437170313270) = box27686_25_gram566_run0 :=
  box27686_25_gram566_run0_eq

private def box27686_25_gram566_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram566_run0 0 0 1 7 (-100851307866963) false).map Grid.toRows)
private def box27686_25_gram566_left : Option (Grid 12) := box27686_25_gram566_leftRows.map Grid.ofRows
private theorem box27686_25_gram566_left_eq : splitChild? row27686Orientation.signs box27686_25_gram566_run0 0 0 1 7 (-100851307866963) false = box27686_25_gram566_left := by decide +kernel

private def box27686_25_gram566_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram566_run0 0 0 1 7 (-100851307866963) true).map Grid.toRows)
private def box27686_25_gram566_right : Option (Grid 12) := box27686_25_gram566_rightRows.map Grid.ofRows
private theorem box27686_25_gram566_right_eq : splitChild? row27686Orientation.signs box27686_25_gram566_run0 0 0 1 7 (-100851307866963) true = box27686_25_gram566_right := by decide +kernel

private def box27686_25_gram567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram566_left.bind (run row27686Orientation.signs 29 0x92659562965295719731962192a09670a940974061a5917497a392a390a3a9839573a27352732173a073a6537653635275a1a471a37153717031))).map Grid.toRows)
private def box27686_25_gram567_run0 : Option (Grid 12) := box27686_25_gram567_run0Rows.map Grid.ofRows
private theorem box27686_25_gram567_run0_eq : (box27686_25_gram566_left.bind (run row27686Orientation.signs 29 0x92659562965295719731962192a09670a940974061a5917497a392a390a3a9839573a27352732173a073a6537653635275a1a471a37153717031)) = box27686_25_gram567_run0 := by decide +kernel

private theorem box27686_25_gram567_run : box27686_25_gram566_left.bind (run row27686Orientation.signs 29 0x92659562965295719731962192a09670a940974061a5917497a392a390a3a9839573a27352732173a073a6537653635275a1a471a37153717031) = box27686_25_gram567_run0 :=
  box27686_25_gram567_run0_eq

def box27686_25_gram567 : Tree 12 := .close 29 0x92659562965295719731962192a09670a940974061a5917497a392a390a3a9839573a27352732173a073a6537653635275a1a471a37153717031
private theorem box27686_25_gram567_checked : box27686_25_gram567.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram566_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram567_run (by decide +kernel)

private def box27686_25_gram568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram566_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696a5b37598a398739573a653b792635296a195715371862192a082703270a940974061a5a675b265917497a387a390a380a3a983b573a273527381732173a0738073a653635275a1a471a37153717031))).map Grid.toRows)
private def box27686_25_gram568_run0 : Option (Grid 12) := box27686_25_gram568_run0Rows.map Grid.ofRows
private theorem box27686_25_gram568_run0_eq : (box27686_25_gram566_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696a5b37598a398739573a653b792635296a195715371862192a082703270a940974061a5a675b265917497a387a390a380a3a983b573a273527381732173a0738073a653635275a1a471a37153717031)) = box27686_25_gram568_run0 := by decide +kernel

private def box27686_25_gram568_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram568_run0.bind (run row27686Orientation.signs 12 0x63b996b8b39898b696a5b37598a398739573a653b7926352))).map Grid.toRows)
private def box27686_25_gram568_run32 : Option (Grid 12) := box27686_25_gram568_run32Rows.map Grid.ofRows
private theorem box27686_25_gram568_run32_eq : (box27686_25_gram568_run0.bind (run row27686Orientation.signs 12 0x63b996b8b39898b696a5b37598a398739573a653b7926352)) = box27686_25_gram568_run32 := by decide +kernel

private theorem box27686_25_gram568_run : box27686_25_gram566_right.bind (run row27686Orientation.signs 44 0x63b996b8b39898b696a5b37598a398739573a653b792635296a195715371862192a082703270a940974061a5a675b265917497a387a390a380a3a983b573a273527381732173a0738073a653635275a1a471a37153717031) = box27686_25_gram568_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x63b996b8b39898b696a5b37598a398739573a653b792635296a195715371862192a082703270a940974061a5a675b265917497a387a390a380a3a983b573a273527381732173a0738073a653635275a1a471a37153717031 box27686_25_gram568_run0_eq (box27686_25_gram568_run32_eq)

def box27686_25_gram568 : Tree 12 := .close 44 0x63b996b8b39898b696a5b37598a398739573a653b792635296a195715371862192a082703270a940974061a5a675b265917497a387a390a380a3a983b573a273527381732173a0738073a653635275a1a471a37153717031
private theorem box27686_25_gram568_checked : box27686_25_gram568.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram566_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram568_run (by decide +kernel)

def box27686_25_gram566 : Tree 12 := .split 26 0xb7838273b398879398736052a94097406320b79497a387a390a3a98352736052a0514031327052735073a3715371437170313270 1 7 (-100851307866963) box27686_25_gram567 box27686_25_gram568
private theorem box27686_25_gram566_checked : box27686_25_gram566.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram562_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram566_run box27686_25_gram566_left_eq box27686_25_gram566_right_eq box27686_25_gram567_checked box27686_25_gram568_checked

def box27686_25_gram562 : Tree 12 := .split 9 0xa94098408073a05187a375a1a471a371a041 3 7 (-9832174715745) box27686_25_gram563 box27686_25_gram566
private theorem box27686_25_gram562_checked : box27686_25_gram562.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram560_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram562_run box27686_25_gram562_left_eq box27686_25_gram562_right_eq box27686_25_gram563_checked box27686_25_gram566_checked

def box27686_25_gram560 : Tree 12 := .split 13 0x8471879384939871974091409741403187a39143a37143717031 1 10 (129175673960916) box27686_25_gram561 box27686_25_gram562
private theorem box27686_25_gram560_checked : box27686_25_gram560.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram554_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram560_run box27686_25_gram560_left_eq box27686_25_gram560_right_eq box27686_25_gram561_checked box27686_25_gram562_checked

def box27686_25_gram554 : Tree 12 := .split 0 0x0 1 7 (-106521794291262) box27686_25_gram555 box27686_25_gram560
theorem box27686_25_gram554_checked : box27686_25_gram554.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram540_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram554_run box27686_25_gram554_left_eq box27686_25_gram554_right_eq box27686_25_gram555_checked box27686_25_gram560_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
