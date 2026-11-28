module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box09.Bounds

/-! # Gram checks for row 27686 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_9_gram733_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram732_left.bind (run row27686Orientation.signs 12 0x954197405041403143714351a94197419173a47154717031))).map Grid.toRows)
private def box27686_9_gram733_run0 : Option (Grid 12) := box27686_9_gram733_run0Rows.map Grid.ofRows
private theorem box27686_9_gram733_run0_eq : (box27686_9_gram732_left.bind (run row27686Orientation.signs 12 0x954197405041403143714351a94197419173a47154717031)) = box27686_9_gram733_run0 := by decide +kernel

private theorem box27686_9_gram733_run : box27686_9_gram732_left.bind (run row27686Orientation.signs 12 0x954197405041403143714351a94197419173a47154717031) = box27686_9_gram733_run0 :=
  box27686_9_gram733_run0_eq

private def box27686_9_gram733_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram733_run0 0 0 1 10 (135438415910916) false).map Grid.toRows)
private def box27686_9_gram733_left : Option (Grid 12) := box27686_9_gram733_leftRows.map Grid.ofRows
private theorem box27686_9_gram733_left_eq : splitChild? row27686Orientation.signs box27686_9_gram733_run0 0 0 1 10 (135438415910916) false = box27686_9_gram733_left := by decide +kernel

private def box27686_9_gram733_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram733_run0 0 0 1 10 (135438415910916) true).map Grid.toRows)
private def box27686_9_gram733_right : Option (Grid 12) := box27686_9_gram733_rightRows.map Grid.ofRows
private theorem box27686_9_gram733_right_eq : splitChild? row27686Orientation.signs box27686_9_gram733_run0 0 0 1 10 (135438415910916) true = box27686_9_gram733_right := by decide +kernel

private def box27686_9_gram734_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram733_left.bind (run row27686Orientation.signs 32 0xa98398a087a3a983a341a490984084a5a98385738073a341a49087a3a983a341a490a983a341a490a98398408493984084a58493857380739871a94087a3a0735471a34175a1a471a051))).map Grid.toRows)
private def box27686_9_gram734_run0 : Option (Grid 12) := box27686_9_gram734_run0Rows.map Grid.ofRows
private theorem box27686_9_gram734_run0_eq : (box27686_9_gram733_left.bind (run row27686Orientation.signs 32 0xa98398a087a3a983a341a490984084a5a98385738073a341a49087a3a983a341a490a983a341a490a98398408493984084a58493857380739871a94087a3a0735471a34175a1a471a051)) = box27686_9_gram734_run0 := by decide +kernel

private def box27686_9_gram734_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram734_run0.bind (run row27686Orientation.signs 5 0xa98398a087a3a983a341))).map Grid.toRows)
private def box27686_9_gram734_run32 : Option (Grid 12) := box27686_9_gram734_run32Rows.map Grid.ofRows
private theorem box27686_9_gram734_run32_eq : (box27686_9_gram734_run0.bind (run row27686Orientation.signs 5 0xa98398a087a3a983a341)) = box27686_9_gram734_run32 := by decide +kernel

private theorem box27686_9_gram734_run : box27686_9_gram733_left.bind (run row27686Orientation.signs 37 0xa98398a087a3a983a341a490984084a5a98385738073a341a49087a3a983a341a490a983a341a490a98398408493984084a58493857380739871a94087a3a0735471a34175a1a471a051) = box27686_9_gram734_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0xa98398a087a3a983a341a490984084a5a98385738073a341a49087a3a983a341a490a983a341a490a98398408493984084a58493857380739871a94087a3a0735471a34175a1a471a051 box27686_9_gram734_run0_eq (box27686_9_gram734_run32_eq)

private def box27686_9_gram734_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram734_run32 0 0 3 7 (49173824121917) false).map Grid.toRows)
private def box27686_9_gram734_left : Option (Grid 12) := box27686_9_gram734_leftRows.map Grid.ofRows
private theorem box27686_9_gram734_left_eq : splitChild? row27686Orientation.signs box27686_9_gram734_run32 0 0 3 7 (49173824121917) false = box27686_9_gram734_left := by decide +kernel

private def box27686_9_gram734_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram734_run32 0 0 3 7 (49173824121917) true).map Grid.toRows)
private def box27686_9_gram734_right : Option (Grid 12) := box27686_9_gram734_rightRows.map Grid.ofRows
private theorem box27686_9_gram734_right_eq : splitChild? row27686Orientation.signs box27686_9_gram734_run32 0 0 3 7 (49173824121917) true = box27686_9_gram734_right := by decide +kernel

private def box27686_9_gram735_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram734_left.bind (run row27686Orientation.signs 16 0xa981a9719731819091749783807387a18193987391739740917497a387a37031))).map Grid.toRows)
private def box27686_9_gram735_run0 : Option (Grid 12) := box27686_9_gram735_run0Rows.map Grid.ofRows
private theorem box27686_9_gram735_run0_eq : (box27686_9_gram734_left.bind (run row27686Orientation.signs 16 0xa981a9719731819091749783807387a18193987391739740917497a387a37031)) = box27686_9_gram735_run0 := by decide +kernel

private theorem box27686_9_gram735_run : box27686_9_gram734_left.bind (run row27686Orientation.signs 16 0xa981a9719731819091749783807387a18193987391739740917497a387a37031) = box27686_9_gram735_run0 :=
  box27686_9_gram735_run0_eq

def box27686_9_gram735 : Tree 12 := .close 16 0xa981a9719731819091749783807387a18193987391739740917497a387a37031
private theorem box27686_9_gram735_checked : box27686_9_gram735.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram734_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram735_run (by decide +kernel)

private def box27686_9_gram736_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram734_right.bind (run row27686Orientation.signs 27 0x93a8a398a983987387a1a341a940974043a7a08487a3819391738073a341403198a084a0a490917487a384939783a073807343717031))).map Grid.toRows)
private def box27686_9_gram736_run0 : Option (Grid 12) := box27686_9_gram736_run0Rows.map Grid.ofRows
private theorem box27686_9_gram736_run0_eq : (box27686_9_gram734_right.bind (run row27686Orientation.signs 27 0x93a8a398a983987387a1a341a940974043a7a08487a3819391738073a341403198a084a0a490917487a384939783a073807343717031)) = box27686_9_gram736_run0 := by decide +kernel

private theorem box27686_9_gram736_run : box27686_9_gram734_right.bind (run row27686Orientation.signs 27 0x93a8a398a983987387a1a341a940974043a7a08487a3819391738073a341403198a084a0a490917487a384939783a073807343717031) = box27686_9_gram736_run0 :=
  box27686_9_gram736_run0_eq

def box27686_9_gram736 : Tree 12 := .close 27 0x93a8a398a983987387a1a341a940974043a7a08487a3819391738073a341403198a084a0a490917487a384939783a073807343717031
private theorem box27686_9_gram736_checked : box27686_9_gram736.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram734_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram736_run (by decide +kernel)

def box27686_9_gram734 : Tree 12 := .split 37 0xa98398a087a3a983a341a490984084a5a98385738073a341a49087a3a983a341a490a983a341a490a98398408493984084a58493857380739871a94087a3a0735471a34175a1a471a051 3 7 (49173824121917) box27686_9_gram735 box27686_9_gram736
private theorem box27686_9_gram734_checked : box27686_9_gram734.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram733_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram734_run box27686_9_gram734_left_eq box27686_9_gram734_right_eq box27686_9_gram735_checked box27686_9_gram736_checked

private def box27686_9_gram737_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram733_right.bind (run row27686Orientation.signs 8 0x98a3a341a940a07375a1a471a051a341))).map Grid.toRows)
private def box27686_9_gram737_run0 : Option (Grid 12) := box27686_9_gram737_run0Rows.map Grid.ofRows
private theorem box27686_9_gram737_run0_eq : (box27686_9_gram733_right.bind (run row27686Orientation.signs 8 0x98a3a341a940a07375a1a471a051a341)) = box27686_9_gram737_run0 := by decide +kernel

private theorem box27686_9_gram737_run : box27686_9_gram733_right.bind (run row27686Orientation.signs 8 0x98a3a341a940a07375a1a471a051a341) = box27686_9_gram737_run0 :=
  box27686_9_gram737_run0_eq

private def box27686_9_gram737_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram737_run0 0 0 3 7 (49173824121917) false).map Grid.toRows)
private def box27686_9_gram737_left : Option (Grid 12) := box27686_9_gram737_leftRows.map Grid.ofRows
private theorem box27686_9_gram737_left_eq : splitChild? row27686Orientation.signs box27686_9_gram737_run0 0 0 3 7 (49173824121917) false = box27686_9_gram737_left := by decide +kernel

private def box27686_9_gram737_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram737_run0 0 0 3 7 (49173824121917) true).map Grid.toRows)
private def box27686_9_gram737_right : Option (Grid 12) := box27686_9_gram737_rightRows.map Grid.ofRows
private theorem box27686_9_gram737_right_eq : splitChild? row27686Orientation.signs box27686_9_gram737_run0 0 0 3 7 (49173824121917) true = box27686_9_gram737_right := by decide +kernel

private def box27686_9_gram738_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram737_left.bind (run row27686Orientation.signs 21 0x80738493a27398408493984084a787a38493a34140313270a940984084a787a380a38493a07343717031))).map Grid.toRows)
private def box27686_9_gram738_run0 : Option (Grid 12) := box27686_9_gram738_run0Rows.map Grid.ofRows
private theorem box27686_9_gram738_run0_eq : (box27686_9_gram737_left.bind (run row27686Orientation.signs 21 0x80738493a27398408493984084a787a38493a34140313270a940984084a787a380a38493a07343717031)) = box27686_9_gram738_run0 := by decide +kernel

private theorem box27686_9_gram738_run : box27686_9_gram737_left.bind (run row27686Orientation.signs 21 0x80738493a27398408493984084a787a38493a34140313270a940984084a787a380a38493a07343717031) = box27686_9_gram738_run0 :=
  box27686_9_gram738_run0_eq

private def box27686_9_gram738_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram738_run0 0 0 1 10 (147137857037959) false).map Grid.toRows)
private def box27686_9_gram738_left : Option (Grid 12) := box27686_9_gram738_leftRows.map Grid.ofRows
private theorem box27686_9_gram738_left_eq : splitChild? row27686Orientation.signs box27686_9_gram738_run0 0 0 1 10 (147137857037959) false = box27686_9_gram738_left := by decide +kernel

private def box27686_9_gram738_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram738_run0 0 0 1 10 (147137857037959) true).map Grid.toRows)
private def box27686_9_gram738_right : Option (Grid 12) := box27686_9_gram738_rightRows.map Grid.ofRows
private theorem box27686_9_gram738_right_eq : splitChild? row27686Orientation.signs box27686_9_gram738_run0 0 0 1 10 (147137857037959) true = box27686_9_gram738_right := by decide +kernel

private def box27686_9_gram739_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram738_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b5735273b79292a032a0b39898a397a3a9839873a273a34132a0a490a9409840974084a7b79487a390a3a983a2739273a07375a1a471a051a34132a0))).map Grid.toRows)
private def box27686_9_gram739_run0 : Option (Grid 12) := box27686_9_gram739_run0Rows.map Grid.ofRows
private theorem box27686_9_gram739_run0_eq : (box27686_9_gram738_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b5735273b79292a032a0b39898a397a3a9839873a273a34132a0a490a9409840974084a7b79487a390a3a983a2739273a07375a1a471a051a34132a0)) = box27686_9_gram739_run0 := by decide +kernel

private theorem box27686_9_gram739_run : box27686_9_gram738_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b5735273b79292a032a0b39898a397a3a9839873a273a34132a0a490a9409840974084a7b79487a390a3a983a2739273a07375a1a471a051a34132a0) = box27686_9_gram739_run0 :=
  box27686_9_gram739_run0_eq

def box27686_9_gram739 : Tree 12 := .close 32 0x52b6b2a3b5735273b79292a032a0b39898a397a3a9839873a273a34132a0a490a9409840974084a7b79487a390a3a983a2739273a07375a1a471a051a34132a0
private theorem box27686_9_gram739_checked : box27686_9_gram739.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram738_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram739_run (by decide +kernel)

private def box27686_9_gram740_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram738_right.bind (run row27686Orientation.signs 32 0x63a996b898b696a595a3a9839873957396715371a651a6218621632132a0a940974061a5a67597a387a375a390a370a38793a983a27382732173a07376a25371a3414031a62132a043a761a5a27321736372a341a62132a0a490a940974090a370a38793a983a2732173a073a34132a0a9409840974084a761a587a390a3a983a273a073a471a051a34132a0))).map Grid.toRows)
private def box27686_9_gram740_run0 : Option (Grid 12) := box27686_9_gram740_run0Rows.map Grid.ofRows
private theorem box27686_9_gram740_run0_eq : (box27686_9_gram738_right.bind (run row27686Orientation.signs 32 0x63a996b898b696a595a3a9839873957396715371a651a6218621632132a0a940974061a5a67597a387a375a390a370a38793a983a27382732173a07376a25371a3414031a62132a043a761a5a27321736372a341a62132a0a490a940974090a370a38793a983a2732173a073a34132a0a9409840974084a761a587a390a3a983a273a073a471a051a34132a0)) = box27686_9_gram740_run0 := by decide +kernel

private def box27686_9_gram740_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram740_run0.bind (run row27686Orientation.signs 32 0x63a996b898b696a595a3a9839873957396715371a651a6218621632132a0a940974061a5a67597a387a375a390a370a38793a983a27382732173a07376a25371a3414031a62132a043a761a5))).map Grid.toRows)
private def box27686_9_gram740_run32 : Option (Grid 12) := box27686_9_gram740_run32Rows.map Grid.ofRows
private theorem box27686_9_gram740_run32_eq : (box27686_9_gram740_run0.bind (run row27686Orientation.signs 32 0x63a996b898b696a595a3a9839873957396715371a651a6218621632132a0a940974061a5a67597a387a375a390a370a38793a983a27382732173a07376a25371a3414031a62132a043a761a5)) = box27686_9_gram740_run32 := by decide +kernel

private def box27686_9_gram740_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram740_run32.bind (run row27686Orientation.signs 6 0x63a996b898b696a595a3a983))).map Grid.toRows)
private def box27686_9_gram740_run64 : Option (Grid 12) := box27686_9_gram740_run64Rows.map Grid.ofRows
private theorem box27686_9_gram740_run64_eq : (box27686_9_gram740_run32.bind (run row27686Orientation.signs 6 0x63a996b898b696a595a3a983)) = box27686_9_gram740_run64 := by decide +kernel

private theorem box27686_9_gram740_run : box27686_9_gram738_right.bind (run row27686Orientation.signs 70 0x63a996b898b696a595a3a9839873957396715371a651a6218621632132a0a940974061a5a67597a387a375a390a370a38793a983a27382732173a07376a25371a3414031a62132a043a761a5a27321736372a341a62132a0a490a940974090a370a38793a983a2732173a073a34132a0a9409840974084a761a587a390a3a983a273a073a471a051a34132a0) = box27686_9_gram740_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x63a996b898b696a595a3a9839873957396715371a651a6218621632132a0a940974061a5a67597a387a375a390a370a38793a983a27382732173a07376a25371a3414031a62132a043a761a5a27321736372a341a62132a0a490a940974090a370a38793a983a2732173a073a34132a0a9409840974084a761a587a390a3a983a273a073a471a051a34132a0 box27686_9_gram740_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x63a996b898b696a595a3a9839873957396715371a651a6218621632132a0a940974061a5a67597a387a375a390a370a38793a983a27382732173a07376a25371a3414031a62132a043a761a5 box27686_9_gram740_run32_eq (box27686_9_gram740_run64_eq))

def box27686_9_gram740 : Tree 12 := .close 70 0x63a996b898b696a595a3a9839873957396715371a651a6218621632132a0a940974061a5a67597a387a375a390a370a38793a983a27382732173a07376a25371a3414031a62132a043a761a5a27321736372a341a62132a0a490a940974090a370a38793a983a2732173a073a34132a0a9409840974084a761a587a390a3a983a273a073a471a051a34132a0
private theorem box27686_9_gram740_checked : box27686_9_gram740.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram738_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram740_run (by decide +kernel)

def box27686_9_gram738 : Tree 12 := .split 21 0x80738493a27398408493984084a787a38493a34140313270a940984084a787a380a38493a07343717031 1 10 (147137857037959) box27686_9_gram739 box27686_9_gram740
private theorem box27686_9_gram738_checked : box27686_9_gram738.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram737_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram738_run box27686_9_gram738_left_eq box27686_9_gram738_right_eq box27686_9_gram739_checked box27686_9_gram740_checked

private def box27686_9_gram741_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram737_right.bind (run row27686Orientation.signs 29 0xa27332a0a27332a0a27332a087938493a27332a0984097408493a273917380735431403132a0984084a787a38493a27380735371437175317031))).map Grid.toRows)
private def box27686_9_gram741_run0 : Option (Grid 12) := box27686_9_gram741_run0Rows.map Grid.ofRows
private theorem box27686_9_gram741_run0_eq : (box27686_9_gram737_right.bind (run row27686Orientation.signs 29 0xa27332a0a27332a0a27332a087938493a27332a0984097408493a273917380735431403132a0984084a787a38493a27380735371437175317031)) = box27686_9_gram741_run0 := by decide +kernel

private theorem box27686_9_gram741_run : box27686_9_gram737_right.bind (run row27686Orientation.signs 29 0xa27332a0a27332a0a27332a087938493a27332a0984097408493a273917380735431403132a0984084a787a38493a27380735371437175317031) = box27686_9_gram741_run0 :=
  box27686_9_gram741_run0_eq

private def box27686_9_gram741_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram741_run0 0 0 1 10 (147137857037959) false).map Grid.toRows)
private def box27686_9_gram741_left : Option (Grid 12) := box27686_9_gram741_leftRows.map Grid.ofRows
private theorem box27686_9_gram741_left_eq : splitChild? row27686Orientation.signs box27686_9_gram741_run0 0 0 1 10 (147137857037959) false = box27686_9_gram741_left := by decide +kernel

private def box27686_9_gram741_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram741_run0 0 0 1 10 (147137857037959) true).map Grid.toRows)
private def box27686_9_gram741_right : Option (Grid 12) := box27686_9_gram741_rightRows.map Grid.ofRows
private theorem box27686_9_gram741_right_eq : splitChild? row27686Orientation.signs box27686_9_gram741_run0 0 0 1 10 (147137857037959) true = box27686_9_gram741_right := by decide +kernel

private def box27686_9_gram742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram741_left.bind (run row27686Orientation.signs 17 0x93a8a39898a3a983a34198a0a490a9408073435187a3a983a07354a1a471a051a341))).map Grid.toRows)
private def box27686_9_gram742_run0 : Option (Grid 12) := box27686_9_gram742_run0Rows.map Grid.ofRows
private theorem box27686_9_gram742_run0_eq : (box27686_9_gram741_left.bind (run row27686Orientation.signs 17 0x93a8a39898a3a983a34198a0a490a9408073435187a3a983a07354a1a471a051a341)) = box27686_9_gram742_run0 := by decide +kernel

private theorem box27686_9_gram742_run : box27686_9_gram741_left.bind (run row27686Orientation.signs 17 0x93a8a39898a3a983a34198a0a490a9408073435187a3a983a07354a1a471a051a341) = box27686_9_gram742_run0 :=
  box27686_9_gram742_run0_eq

def box27686_9_gram742 : Tree 12 := .close 17 0x93a8a39898a3a983a34198a0a490a9408073435187a3a983a07354a1a471a051a341
private theorem box27686_9_gram742_checked : box27686_9_gram742.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram741_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram742_run (by decide +kernel)

private def box27686_9_gram743_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram741_right.bind (run row27686Orientation.signs 32 0x81628132826182a032a086b996b898b696a561a595a380a38193a9839873a2732173a073a341a621862182a032a0a490a9409740954043a782a761a5a675437587a375a390a370a387938193a9839873a2732173a07380735371a341543150314031a62132a0a490a940974043a791a561a5a67587a375a390a370a3a9839573a2732173a07353714351a341403132a0a940984084a743a7437587a3a273a07375a154a1a471a051a34132a0))).map Grid.toRows)
private def box27686_9_gram743_run0 : Option (Grid 12) := box27686_9_gram743_run0Rows.map Grid.ofRows
private theorem box27686_9_gram743_run0_eq : (box27686_9_gram741_right.bind (run row27686Orientation.signs 32 0x81628132826182a032a086b996b898b696a561a595a380a38193a9839873a2732173a073a341a621862182a032a0a490a9409740954043a782a761a5a675437587a375a390a370a387938193a9839873a2732173a07380735371a341543150314031a62132a0a490a940974043a791a561a5a67587a375a390a370a3a9839573a2732173a07353714351a341403132a0a940984084a743a7437587a3a273a07375a154a1a471a051a34132a0)) = box27686_9_gram743_run0 := by decide +kernel

private def box27686_9_gram743_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram743_run0.bind (run row27686Orientation.signs 32 0x81628132826182a032a086b996b898b696a561a595a380a38193a9839873a2732173a073a341a621862182a032a0a490a9409740954043a782a761a5a675437587a375a390a370a387938193a9839873a2732173a07380735371a341543150314031a62132a0a490a9409740))).map Grid.toRows)
private def box27686_9_gram743_run32 : Option (Grid 12) := box27686_9_gram743_run32Rows.map Grid.ofRows
private theorem box27686_9_gram743_run32_eq : (box27686_9_gram743_run0.bind (run row27686Orientation.signs 32 0x81628132826182a032a086b996b898b696a561a595a380a38193a9839873a2732173a073a341a621862182a032a0a490a9409740954043a782a761a5a675437587a375a390a370a387938193a9839873a2732173a07380735371a341543150314031a62132a0a490a9409740)) = box27686_9_gram743_run32 := by decide +kernel

private def box27686_9_gram743_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram743_run32.bind (run row27686Orientation.signs 22 0x81628132826182a032a086b996b898b696a561a595a380a38193a9839873a2732173a073a341a621862182a0))).map Grid.toRows)
private def box27686_9_gram743_run64 : Option (Grid 12) := box27686_9_gram743_run64Rows.map Grid.ofRows
private theorem box27686_9_gram743_run64_eq : (box27686_9_gram743_run32.bind (run row27686Orientation.signs 22 0x81628132826182a032a086b996b898b696a561a595a380a38193a9839873a2732173a073a341a621862182a0)) = box27686_9_gram743_run64 := by decide +kernel

private theorem box27686_9_gram743_run : box27686_9_gram741_right.bind (run row27686Orientation.signs 86 0x81628132826182a032a086b996b898b696a561a595a380a38193a9839873a2732173a073a341a621862182a032a0a490a9409740954043a782a761a5a675437587a375a390a370a387938193a9839873a2732173a07380735371a341543150314031a62132a0a490a940974043a791a561a5a67587a375a390a370a3a9839573a2732173a07353714351a341403132a0a940984084a743a7437587a3a273a07375a154a1a471a051a34132a0) = box27686_9_gram743_run64 :=
  run_from_eq row27686Orientation.signs 32 54 0x81628132826182a032a086b996b898b696a561a595a380a38193a9839873a2732173a073a341a621862182a032a0a490a9409740954043a782a761a5a675437587a375a390a370a387938193a9839873a2732173a07380735371a341543150314031a62132a0a490a940974043a791a561a5a67587a375a390a370a3a9839573a2732173a07353714351a341403132a0a940984084a743a7437587a3a273a07375a154a1a471a051a34132a0 box27686_9_gram743_run0_eq (run_from_eq row27686Orientation.signs 32 22 0x81628132826182a032a086b996b898b696a561a595a380a38193a9839873a2732173a073a341a621862182a032a0a490a9409740954043a782a761a5a675437587a375a390a370a387938193a9839873a2732173a07380735371a341543150314031a62132a0a490a9409740 box27686_9_gram743_run32_eq (box27686_9_gram743_run64_eq))

def box27686_9_gram743 : Tree 12 := .close 86 0x81628132826182a032a086b996b898b696a561a595a380a38193a9839873a2732173a073a341a621862182a032a0a490a9409740954043a782a761a5a675437587a375a390a370a387938193a9839873a2732173a07380735371a341543150314031a62132a0a490a940974043a791a561a5a67587a375a390a370a3a9839573a2732173a07353714351a341403132a0a940984084a743a7437587a3a273a07375a154a1a471a051a34132a0
private theorem box27686_9_gram743_checked : box27686_9_gram743.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram741_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram743_run (by decide +kernel)

def box27686_9_gram741 : Tree 12 := .split 29 0xa27332a0a27332a0a27332a087938493a27332a0984097408493a273917380735431403132a0984084a787a38493a27380735371437175317031 1 10 (147137857037959) box27686_9_gram742 box27686_9_gram743
private theorem box27686_9_gram741_checked : box27686_9_gram741.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram737_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram741_run box27686_9_gram741_left_eq box27686_9_gram741_right_eq box27686_9_gram742_checked box27686_9_gram743_checked

def box27686_9_gram737 : Tree 12 := .split 8 0x98a3a341a940a07375a1a471a051a341 3 7 (49173824121917) box27686_9_gram738 box27686_9_gram741
private theorem box27686_9_gram737_checked : box27686_9_gram737.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram733_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram737_run box27686_9_gram737_left_eq box27686_9_gram737_right_eq box27686_9_gram738_checked box27686_9_gram741_checked

def box27686_9_gram733 : Tree 12 := .split 12 0x954197405041403143714351a94197419173a47154717031 1 10 (135438415910916) box27686_9_gram734 box27686_9_gram737
theorem box27686_9_gram733_checked : box27686_9_gram733.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram732_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram733_run box27686_9_gram733_left_eq box27686_9_gram733_right_eq box27686_9_gram734_checked box27686_9_gram737_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
