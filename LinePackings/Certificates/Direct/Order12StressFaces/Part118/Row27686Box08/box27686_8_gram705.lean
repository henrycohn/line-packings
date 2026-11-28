module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

/-! # Gram checks for row 27686 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_8_gram705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram704_left.bind (run row27686Orientation.signs 11 0x9740974191405041403143714351a941a47154717031))).map Grid.toRows)
private def box27686_8_gram705_run0 : Option (Grid 12) := box27686_8_gram705_run0Rows.map Grid.ofRows
private theorem box27686_8_gram705_run0_eq : (box27686_8_gram704_left.bind (run row27686Orientation.signs 11 0x9740974191405041403143714351a941a47154717031)) = box27686_8_gram705_run0 := by decide +kernel

private theorem box27686_8_gram705_run : box27686_8_gram704_left.bind (run row27686Orientation.signs 11 0x9740974191405041403143714351a941a47154717031) = box27686_8_gram705_run0 :=
  box27686_8_gram705_run0_eq

private def box27686_8_gram705_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram705_run0 0 0 1 10 (135120817922785) false).map Grid.toRows)
private def box27686_8_gram705_left : Option (Grid 12) := box27686_8_gram705_leftRows.map Grid.ofRows
private theorem box27686_8_gram705_left_eq : splitChild? row27686Orientation.signs box27686_8_gram705_run0 0 0 1 10 (135120817922785) false = box27686_8_gram705_left := by decide +kernel

private def box27686_8_gram705_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram705_run0 0 0 1 10 (135120817922785) true).map Grid.toRows)
private def box27686_8_gram705_right : Option (Grid 12) := box27686_8_gram705_rightRows.map Grid.ofRows
private theorem box27686_8_gram705_right_eq : splitChild? row27686Orientation.signs box27686_8_gram705_run0 0 0 1 10 (135120817922785) true = box27686_8_gram705_right := by decide +kernel

private def box27686_8_gram706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram705_left.bind (run row27686Orientation.signs 14 0xa98398a098408493a98380739871a94084a787a3a073a341a471a051))).map Grid.toRows)
private def box27686_8_gram706_run0 : Option (Grid 12) := box27686_8_gram706_run0Rows.map Grid.ofRows
private theorem box27686_8_gram706_run0_eq : (box27686_8_gram705_left.bind (run row27686Orientation.signs 14 0xa98398a098408493a98380739871a94084a787a3a073a341a471a051)) = box27686_8_gram706_run0 := by decide +kernel

private theorem box27686_8_gram706_run : box27686_8_gram705_left.bind (run row27686Orientation.signs 14 0xa98398a098408493a98380739871a94084a787a3a073a341a471a051) = box27686_8_gram706_run0 :=
  box27686_8_gram706_run0_eq

private def box27686_8_gram706_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram706_run0 0 0 3 7 (48810529857805) false).map Grid.toRows)
private def box27686_8_gram706_left : Option (Grid 12) := box27686_8_gram706_leftRows.map Grid.ofRows
private theorem box27686_8_gram706_left_eq : splitChild? row27686Orientation.signs box27686_8_gram706_run0 0 0 3 7 (48810529857805) false = box27686_8_gram706_left := by decide +kernel

private def box27686_8_gram706_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram706_run0 0 0 3 7 (48810529857805) true).map Grid.toRows)
private def box27686_8_gram706_right : Option (Grid 12) := box27686_8_gram706_rightRows.map Grid.ofRows
private theorem box27686_8_gram706_right_eq : splitChild? row27686Orientation.signs box27686_8_gram706_run0 0 0 3 7 (48810529857805) true = box27686_8_gram706_right := by decide +kernel

private def box27686_8_gram707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram706_left.bind (run row27686Orientation.signs 19 0x93a8a398a983987387a1a9409740819398739173a073a34140319740917497a387a343717031))).map Grid.toRows)
private def box27686_8_gram707_run0 : Option (Grid 12) := box27686_8_gram707_run0Rows.map Grid.ofRows
private theorem box27686_8_gram707_run0_eq : (box27686_8_gram706_left.bind (run row27686Orientation.signs 19 0x93a8a398a983987387a1a9409740819398739173a073a34140319740917497a387a343717031)) = box27686_8_gram707_run0 := by decide +kernel

private theorem box27686_8_gram707_run : box27686_8_gram706_left.bind (run row27686Orientation.signs 19 0x93a8a398a983987387a1a9409740819398739173a073a34140319740917497a387a343717031) = box27686_8_gram707_run0 :=
  box27686_8_gram707_run0_eq

def box27686_8_gram707 : Tree 12 := .close 19 0x93a8a398a983987387a1a9409740819398739173a073a34140319740917497a387a343717031
private theorem box27686_8_gram707_checked : box27686_8_gram707.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram706_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram707_run (by decide +kernel)

private def box27686_8_gram708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram706_right.bind (run row27686Orientation.signs 14 0x91749783917387a181939783917398a0917487a39783a07380737031))).map Grid.toRows)
private def box27686_8_gram708_run0 : Option (Grid 12) := box27686_8_gram708_run0Rows.map Grid.ofRows
private theorem box27686_8_gram708_run0_eq : (box27686_8_gram706_right.bind (run row27686Orientation.signs 14 0x91749783917387a181939783917398a0917487a39783a07380737031)) = box27686_8_gram708_run0 := by decide +kernel

private theorem box27686_8_gram708_run : box27686_8_gram706_right.bind (run row27686Orientation.signs 14 0x91749783917387a181939783917398a0917487a39783a07380737031) = box27686_8_gram708_run0 :=
  box27686_8_gram708_run0_eq

def box27686_8_gram708 : Tree 12 := .close 14 0x91749783917387a181939783917398a0917487a39783a07380737031
private theorem box27686_8_gram708_checked : box27686_8_gram708.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram706_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram708_run (by decide +kernel)

def box27686_8_gram706 : Tree 12 := .split 14 0xa98398a098408493a98380739871a94084a787a3a073a341a471a051 3 7 (48810529857805) box27686_8_gram707 box27686_8_gram708
private theorem box27686_8_gram706_checked : box27686_8_gram706.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram705_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram706_run box27686_8_gram706_left_eq box27686_8_gram706_right_eq box27686_8_gram707_checked box27686_8_gram708_checked

private def box27686_8_gram709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram705_right.bind (run row27686Orientation.signs 7 0x98a3a341a940a073a471a051a341))).map Grid.toRows)
private def box27686_8_gram709_run0 : Option (Grid 12) := box27686_8_gram709_run0Rows.map Grid.ofRows
private theorem box27686_8_gram709_run0_eq : (box27686_8_gram705_right.bind (run row27686Orientation.signs 7 0x98a3a341a940a073a471a051a341)) = box27686_8_gram709_run0 := by decide +kernel

private theorem box27686_8_gram709_run : box27686_8_gram705_right.bind (run row27686Orientation.signs 7 0x98a3a341a940a073a471a051a341) = box27686_8_gram709_run0 :=
  box27686_8_gram709_run0_eq

private def box27686_8_gram709_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram709_run0 0 0 3 7 (48810529857805) false).map Grid.toRows)
private def box27686_8_gram709_left : Option (Grid 12) := box27686_8_gram709_leftRows.map Grid.ofRows
private theorem box27686_8_gram709_left_eq : splitChild? row27686Orientation.signs box27686_8_gram709_run0 0 0 3 7 (48810529857805) false = box27686_8_gram709_left := by decide +kernel

private def box27686_8_gram709_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram709_run0 0 0 3 7 (48810529857805) true).map Grid.toRows)
private def box27686_8_gram709_right : Option (Grid 12) := box27686_8_gram709_rightRows.map Grid.ofRows
private theorem box27686_8_gram709_right_eq : splitChild? row27686Orientation.signs box27686_8_gram709_run0 0 0 3 7 (48810529857805) true = box27686_8_gram709_right := by decide +kernel

private theorem box27686_8_gram710_run : box27686_8_gram709_left.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram709_left :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram709_left

private def box27686_8_gram710_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram709_left 0 0 1 7 (-99956054524324) false).map Grid.toRows)
private def box27686_8_gram710_left : Option (Grid 12) := box27686_8_gram710_leftRows.map Grid.ofRows
private theorem box27686_8_gram710_left_eq : splitChild? row27686Orientation.signs box27686_8_gram709_left 0 0 1 7 (-99956054524324) false = box27686_8_gram710_left := by decide +kernel

private def box27686_8_gram710_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram709_left 0 0 1 7 (-99956054524324) true).map Grid.toRows)
private def box27686_8_gram710_right : Option (Grid 12) := box27686_8_gram710_rightRows.map Grid.ofRows
private theorem box27686_8_gram710_right_eq : splitChild? row27686Orientation.signs box27686_8_gram709_left 0 0 1 7 (-99956054524324) true = box27686_8_gram710_right := by decide +kernel

private def box27686_8_gram711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram710_left.bind (run row27686Orientation.signs 28 0x93a8a38798a387a38793a9839873a341a490a9409840974084a787a390a3a983a3414031a940984084a787a38493a0738073a47143717031))).map Grid.toRows)
private def box27686_8_gram711_run0 : Option (Grid 12) := box27686_8_gram711_run0Rows.map Grid.ofRows
private theorem box27686_8_gram711_run0_eq : (box27686_8_gram710_left.bind (run row27686Orientation.signs 28 0x93a8a38798a387a38793a9839873a341a490a9409840974084a787a390a3a983a3414031a940984084a787a38493a0738073a47143717031)) = box27686_8_gram711_run0 := by decide +kernel

private theorem box27686_8_gram711_run : box27686_8_gram710_left.bind (run row27686Orientation.signs 28 0x93a8a38798a387a38793a9839873a341a490a9409840974084a787a390a3a983a3414031a940984084a787a38493a0738073a47143717031) = box27686_8_gram711_run0 :=
  box27686_8_gram711_run0_eq

def box27686_8_gram711 : Tree 12 := .close 28 0x93a8a38798a387a38793a9839873a341a490a9409840974084a787a390a3a983a3414031a940984084a787a38493a0738073a47143717031
private theorem box27686_8_gram711_checked : box27686_8_gram711.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram710_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram711_run (by decide +kernel)

private def box27686_8_gram712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram710_right.bind (run row27686Orientation.signs 25 0x90a3a9839873a94097a38793a9839840974084a787a39273a073807376536372a3414031327087a38493a471a37143717031))).map Grid.toRows)
private def box27686_8_gram712_run0 : Option (Grid 12) := box27686_8_gram712_run0Rows.map Grid.ofRows
private theorem box27686_8_gram712_run0_eq : (box27686_8_gram710_right.bind (run row27686Orientation.signs 25 0x90a3a9839873a94097a38793a9839840974084a787a39273a073807376536372a3414031327087a38493a471a37143717031)) = box27686_8_gram712_run0 := by decide +kernel

private theorem box27686_8_gram712_run : box27686_8_gram710_right.bind (run row27686Orientation.signs 25 0x90a3a9839873a94097a38793a9839840974084a787a39273a073807376536372a3414031327087a38493a471a37143717031) = box27686_8_gram712_run0 :=
  box27686_8_gram712_run0_eq

private def box27686_8_gram712_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram712_run0 0 0 1 10 (146842405722272) false).map Grid.toRows)
private def box27686_8_gram712_left : Option (Grid 12) := box27686_8_gram712_leftRows.map Grid.ofRows
private theorem box27686_8_gram712_left_eq : splitChild? row27686Orientation.signs box27686_8_gram712_run0 0 0 1 10 (146842405722272) false = box27686_8_gram712_left := by decide +kernel

private def box27686_8_gram712_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram712_run0 0 0 1 10 (146842405722272) true).map Grid.toRows)
private def box27686_8_gram712_right : Option (Grid 12) := box27686_8_gram712_rightRows.map Grid.ofRows
private theorem box27686_8_gram712_right_eq : splitChild? row27686Orientation.signs box27686_8_gram712_run0 0 0 1 10 (146842405722272) true = box27686_8_gram712_right := by decide +kernel

private def box27686_8_gram713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram712_left.bind (run row27686Orientation.signs 4 0xa094a983a471a341))).map Grid.toRows)
private def box27686_8_gram713_run0 : Option (Grid 12) := box27686_8_gram713_run0Rows.map Grid.ofRows
private theorem box27686_8_gram713_run0_eq : (box27686_8_gram712_left.bind (run row27686Orientation.signs 4 0xa094a983a471a341)) = box27686_8_gram713_run0 := by decide +kernel

private theorem box27686_8_gram713_run : box27686_8_gram712_left.bind (run row27686Orientation.signs 4 0xa094a983a471a341) = box27686_8_gram713_run0 :=
  box27686_8_gram713_run0_eq

def box27686_8_gram713 : Tree 12 := .close 4 0xa094a983a471a341
private theorem box27686_8_gram713_checked : box27686_8_gram713.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram712_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram713_run (by decide +kernel)

private def box27686_8_gram714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram712_right.bind (run row27686Orientation.signs 32 0x21b6b1a56175b26575a3b2a3b573a27352732173ba92b792769296725371a34192a032a0a490a940b3a9b39861a5b79497a390a3a9839873a273a07375a1a471a051a341a490a9409740))).map Grid.toRows)
private def box27686_8_gram714_run0 : Option (Grid 12) := box27686_8_gram714_run0Rows.map Grid.ofRows
private theorem box27686_8_gram714_run0_eq : (box27686_8_gram712_right.bind (run row27686Orientation.signs 32 0x21b6b1a56175b26575a3b2a3b573a27352732173ba92b792769296725371a34192a032a0a490a940b3a9b39861a5b79497a390a3a9839873a273a07375a1a471a051a341a490a9409740)) = box27686_8_gram714_run0 := by decide +kernel

private def box27686_8_gram714_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram714_run0.bind (run row27686Orientation.signs 5 0x21b6b1a56175b26575a3))).map Grid.toRows)
private def box27686_8_gram714_run32 : Option (Grid 12) := box27686_8_gram714_run32Rows.map Grid.ofRows
private theorem box27686_8_gram714_run32_eq : (box27686_8_gram714_run0.bind (run row27686Orientation.signs 5 0x21b6b1a56175b26575a3)) = box27686_8_gram714_run32 := by decide +kernel

private theorem box27686_8_gram714_run : box27686_8_gram712_right.bind (run row27686Orientation.signs 37 0x21b6b1a56175b26575a3b2a3b573a27352732173ba92b792769296725371a34192a032a0a490a940b3a9b39861a5b79497a390a3a9839873a273a07375a1a471a051a341a490a9409740) = box27686_8_gram714_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x21b6b1a56175b26575a3b2a3b573a27352732173ba92b792769296725371a34192a032a0a490a940b3a9b39861a5b79497a390a3a9839873a273a07375a1a471a051a341a490a9409740 box27686_8_gram714_run0_eq (box27686_8_gram714_run32_eq)

def box27686_8_gram714 : Tree 12 := .close 37 0x21b6b1a56175b26575a3b2a3b573a27352732173ba92b792769296725371a34192a032a0a490a940b3a9b39861a5b79497a390a3a9839873a273a07375a1a471a051a341a490a9409740
private theorem box27686_8_gram714_checked : box27686_8_gram714.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram712_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram714_run (by decide +kernel)

def box27686_8_gram712 : Tree 12 := .split 25 0x90a3a9839873a94097a38793a9839840974084a787a39273a073807376536372a3414031327087a38493a471a37143717031 1 10 (146842405722272) box27686_8_gram713 box27686_8_gram714
private theorem box27686_8_gram712_checked : box27686_8_gram712.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram710_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram712_run box27686_8_gram712_left_eq box27686_8_gram712_right_eq box27686_8_gram713_checked box27686_8_gram714_checked

def box27686_8_gram710 : Tree 12 := .split 0 0x0 1 7 (-99956054524324) box27686_8_gram711 box27686_8_gram712
private theorem box27686_8_gram710_checked : box27686_8_gram710.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram709_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram710_run box27686_8_gram710_left_eq box27686_8_gram710_right_eq box27686_8_gram711_checked box27686_8_gram712_checked

private def box27686_8_gram715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram709_right.bind (run row27686Orientation.signs 2 0x87a37531))).map Grid.toRows)
private def box27686_8_gram715_run0 : Option (Grid 12) := box27686_8_gram715_run0Rows.map Grid.ofRows
private theorem box27686_8_gram715_run0_eq : (box27686_8_gram709_right.bind (run row27686Orientation.signs 2 0x87a37531)) = box27686_8_gram715_run0 := by decide +kernel

private theorem box27686_8_gram715_run : box27686_8_gram709_right.bind (run row27686Orientation.signs 2 0x87a37531) = box27686_8_gram715_run0 :=
  box27686_8_gram715_run0_eq

private def box27686_8_gram715_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram715_run0 0 0 1 7 (-99956054524324) false).map Grid.toRows)
private def box27686_8_gram715_left : Option (Grid 12) := box27686_8_gram715_leftRows.map Grid.ofRows
private theorem box27686_8_gram715_left_eq : splitChild? row27686Orientation.signs box27686_8_gram715_run0 0 0 1 7 (-99956054524324) false = box27686_8_gram715_left := by decide +kernel

private def box27686_8_gram715_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram715_run0 0 0 1 7 (-99956054524324) true).map Grid.toRows)
private def box27686_8_gram715_right : Option (Grid 12) := box27686_8_gram715_rightRows.map Grid.ofRows
private theorem box27686_8_gram715_right_eq : splitChild? row27686Orientation.signs box27686_8_gram715_run0 0 0 1 7 (-99956054524324) true = box27686_8_gram715_right := by decide +kernel

private def box27686_8_gram716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram715_left.bind (run row27686Orientation.signs 16 0xa98398a0a940984084a7a3758493a983a073807375a1a471a371437175317031))).map Grid.toRows)
private def box27686_8_gram716_run0 : Option (Grid 12) := box27686_8_gram716_run0Rows.map Grid.ofRows
private theorem box27686_8_gram716_run0_eq : (box27686_8_gram715_left.bind (run row27686Orientation.signs 16 0xa98398a0a940984084a7a3758493a983a073807375a1a471a371437175317031)) = box27686_8_gram716_run0 := by decide +kernel

private theorem box27686_8_gram716_run : box27686_8_gram715_left.bind (run row27686Orientation.signs 16 0xa98398a0a940984084a7a3758493a983a073807375a1a471a371437175317031) = box27686_8_gram716_run0 :=
  box27686_8_gram716_run0_eq

def box27686_8_gram716 : Tree 12 := .close 16 0xa98398a0a940984084a7a3758493a983a073807375a1a471a371437175317031
private theorem box27686_8_gram716_checked : box27686_8_gram716.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram715_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram716_run (by decide +kernel)

private def box27686_8_gram717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram715_right.bind (run row27686Orientation.signs 32 0x71527532215052b675a3b2a3b573b792ba32503192a032a0a940b740b3a9b0a9b098b265b083b573a27352738073b792537192a032a0a490a9409740b3a9b398b79497a375a390a3a9839873a2735371a34132a0a490a9409840974084a787a375a390a3a983a2739273a0735371a34140313270a940984084a78493a073807375a1a471a37143717031))).map Grid.toRows)
private def box27686_8_gram717_run0 : Option (Grid 12) := box27686_8_gram717_run0Rows.map Grid.ofRows
private theorem box27686_8_gram717_run0_eq : (box27686_8_gram715_right.bind (run row27686Orientation.signs 32 0x71527532215052b675a3b2a3b573b792ba32503192a032a0a940b740b3a9b0a9b098b265b083b573a27352738073b792537192a032a0a490a9409740b3a9b398b79497a375a390a3a9839873a2735371a34132a0a490a9409840974084a787a375a390a3a983a2739273a0735371a34140313270a940984084a78493a073807375a1a471a37143717031)) = box27686_8_gram717_run0 := by decide +kernel

private def box27686_8_gram717_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram717_run0.bind (run row27686Orientation.signs 32 0x71527532215052b675a3b2a3b573b792ba32503192a032a0a940b740b3a9b0a9b098b265b083b573a27352738073b792537192a032a0a490a9409740b3a9b398b79497a375a390a3a983))).map Grid.toRows)
private def box27686_8_gram717_run32 : Option (Grid 12) := box27686_8_gram717_run32Rows.map Grid.ofRows
private theorem box27686_8_gram717_run32_eq : (box27686_8_gram717_run0.bind (run row27686Orientation.signs 32 0x71527532215052b675a3b2a3b573b792ba32503192a032a0a940b740b3a9b0a9b098b265b083b573a27352738073b792537192a032a0a490a9409740b3a9b398b79497a375a390a3a983)) = box27686_8_gram717_run32 := by decide +kernel

private def box27686_8_gram717_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram717_run32.bind (run row27686Orientation.signs 5 0x71527532215052b675a3))).map Grid.toRows)
private def box27686_8_gram717_run64 : Option (Grid 12) := box27686_8_gram717_run64Rows.map Grid.ofRows
private theorem box27686_8_gram717_run64_eq : (box27686_8_gram717_run32.bind (run row27686Orientation.signs 5 0x71527532215052b675a3)) = box27686_8_gram717_run64 := by decide +kernel

private theorem box27686_8_gram717_run : box27686_8_gram715_right.bind (run row27686Orientation.signs 69 0x71527532215052b675a3b2a3b573b792ba32503192a032a0a940b740b3a9b0a9b098b265b083b573a27352738073b792537192a032a0a490a9409740b3a9b398b79497a375a390a3a9839873a2735371a34132a0a490a9409840974084a787a375a390a3a983a2739273a0735371a34140313270a940984084a78493a073807375a1a471a37143717031) = box27686_8_gram717_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0x71527532215052b675a3b2a3b573b792ba32503192a032a0a940b740b3a9b0a9b098b265b083b573a27352738073b792537192a032a0a490a9409740b3a9b398b79497a375a390a3a9839873a2735371a34132a0a490a9409840974084a787a375a390a3a983a2739273a0735371a34140313270a940984084a78493a073807375a1a471a37143717031 box27686_8_gram717_run0_eq (run_from_eq row27686Orientation.signs 32 5 0x71527532215052b675a3b2a3b573b792ba32503192a032a0a940b740b3a9b0a9b098b265b083b573a27352738073b792537192a032a0a490a9409740b3a9b398b79497a375a390a3a983 box27686_8_gram717_run32_eq (box27686_8_gram717_run64_eq))

def box27686_8_gram717 : Tree 12 := .close 69 0x71527532215052b675a3b2a3b573b792ba32503192a032a0a940b740b3a9b0a9b098b265b083b573a27352738073b792537192a032a0a490a9409740b3a9b398b79497a375a390a3a9839873a2735371a34132a0a490a9409840974084a787a375a390a3a983a2739273a0735371a34140313270a940984084a78493a073807375a1a471a37143717031
private theorem box27686_8_gram717_checked : box27686_8_gram717.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram715_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram717_run (by decide +kernel)

def box27686_8_gram715 : Tree 12 := .split 2 0x87a37531 1 7 (-99956054524324) box27686_8_gram716 box27686_8_gram717
private theorem box27686_8_gram715_checked : box27686_8_gram715.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram709_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram715_run box27686_8_gram715_left_eq box27686_8_gram715_right_eq box27686_8_gram716_checked box27686_8_gram717_checked

def box27686_8_gram709 : Tree 12 := .split 7 0x98a3a341a940a073a471a051a341 3 7 (48810529857805) box27686_8_gram710 box27686_8_gram715
private theorem box27686_8_gram709_checked : box27686_8_gram709.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram705_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram709_run box27686_8_gram709_left_eq box27686_8_gram709_right_eq box27686_8_gram710_checked box27686_8_gram715_checked

def box27686_8_gram705 : Tree 12 := .split 11 0x9740974191405041403143714351a941a47154717031 1 10 (135120817922785) box27686_8_gram706 box27686_8_gram709
theorem box27686_8_gram705_checked : box27686_8_gram705.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram704_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram705_run box27686_8_gram705_left_eq box27686_8_gram705_right_eq box27686_8_gram706_checked box27686_8_gram709_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
