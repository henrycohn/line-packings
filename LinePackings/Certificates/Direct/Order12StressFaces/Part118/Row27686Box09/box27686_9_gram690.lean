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
private def box27686_9_gram690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram689_left.bind (run row27686Orientation.signs 6 0x9230a94195414375a4715471))).map Grid.toRows)
private def box27686_9_gram690_run0 : Option (Grid 12) := box27686_9_gram690_run0Rows.map Grid.ofRows
private theorem box27686_9_gram690_run0_eq : (box27686_9_gram689_left.bind (run row27686Orientation.signs 6 0x9230a94195414375a4715471)) = box27686_9_gram690_run0 := by decide +kernel

private theorem box27686_9_gram690_run : box27686_9_gram689_left.bind (run row27686Orientation.signs 6 0x9230a94195414375a4715471) = box27686_9_gram690_run0 :=
  box27686_9_gram690_run0_eq

private def box27686_9_gram690_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram690_run0 0 0 1 10 (135438415910916) false).map Grid.toRows)
private def box27686_9_gram690_left : Option (Grid 12) := box27686_9_gram690_leftRows.map Grid.ofRows
private theorem box27686_9_gram690_left_eq : splitChild? row27686Orientation.signs box27686_9_gram690_run0 0 0 1 10 (135438415910916) false = box27686_9_gram690_left := by decide +kernel

private def box27686_9_gram690_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram690_run0 0 0 1 10 (135438415910916) true).map Grid.toRows)
private def box27686_9_gram690_right : Option (Grid 12) := box27686_9_gram690_rightRows.map Grid.ofRows
private theorem box27686_9_gram690_right_eq : splitChild? row27686Orientation.signs box27686_9_gram690_run0 0 0 1 10 (135438415910916) true = box27686_9_gram690_right := by decide +kernel

private theorem box27686_9_gram691_run : box27686_9_gram690_left.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram690_left :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram690_left

private def box27686_9_gram691_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram690_left 0 0 3 7 (25102864344801) false).map Grid.toRows)
private def box27686_9_gram691_left : Option (Grid 12) := box27686_9_gram691_leftRows.map Grid.ofRows
private theorem box27686_9_gram691_left_eq : splitChild? row27686Orientation.signs box27686_9_gram690_left 0 0 3 7 (25102864344801) false = box27686_9_gram691_left := by decide +kernel

private def box27686_9_gram691_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram690_left 0 0 3 7 (25102864344801) true).map Grid.toRows)
private def box27686_9_gram691_right : Option (Grid 12) := box27686_9_gram691_rightRows.map Grid.ofRows
private theorem box27686_9_gram691_right_eq : splitChild? row27686Orientation.signs box27686_9_gram690_left 0 0 3 7 (25102864344801) true = box27686_9_gram691_right := by decide +kernel

private theorem box27686_9_gram692_run : box27686_9_gram691_left.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram691_left :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram691_left

private def box27686_9_gram692_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram691_left 0 0 1 7 (-100340092529788) false).map Grid.toRows)
private def box27686_9_gram692_left : Option (Grid 12) := box27686_9_gram692_leftRows.map Grid.ofRows
private theorem box27686_9_gram692_left_eq : splitChild? row27686Orientation.signs box27686_9_gram691_left 0 0 1 7 (-100340092529788) false = box27686_9_gram692_left := by decide +kernel

private def box27686_9_gram692_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram691_left 0 0 1 7 (-100340092529788) true).map Grid.toRows)
private def box27686_9_gram692_right : Option (Grid 12) := box27686_9_gram692_rightRows.map Grid.ofRows
private theorem box27686_9_gram692_right_eq : splitChild? row27686Orientation.signs box27686_9_gram691_left 0 0 1 7 (-100340092529788) true = box27686_9_gram692_right := by decide +kernel

private def box27686_9_gram693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram692_left.bind (run row27686Orientation.signs 17 0xa094a0848493a9838473807380914031981087a380a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_9_gram693_run0 : Option (Grid 12) := box27686_9_gram693_run0Rows.map Grid.ofRows
private theorem box27686_9_gram693_run0_eq : (box27686_9_gram692_left.bind (run row27686Orientation.signs 17 0xa094a0848493a9838473807380914031981087a380a3a0739143a471a37143717031)) = box27686_9_gram693_run0 := by decide +kernel

private theorem box27686_9_gram693_run : box27686_9_gram692_left.bind (run row27686Orientation.signs 17 0xa094a0848493a9838473807380914031981087a380a3a0739143a471a37143717031) = box27686_9_gram693_run0 :=
  box27686_9_gram693_run0_eq

def box27686_9_gram693 : Tree 12 := .close 17 0xa094a0848493a9838473807380914031981087a380a3a0739143a471a37143717031
private theorem box27686_9_gram693_checked : box27686_9_gram693.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram692_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram693_run (by decide +kernel)

private def box27686_9_gram694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram692_right.bind (run row27686Orientation.signs 21 0xa094a0848493a9839873a073807380919740917497839871a3419731403187a39143a471a37143717031))).map Grid.toRows)
private def box27686_9_gram694_run0 : Option (Grid 12) := box27686_9_gram694_run0Rows.map Grid.ofRows
private theorem box27686_9_gram694_run0_eq : (box27686_9_gram692_right.bind (run row27686Orientation.signs 21 0xa094a0848493a9839873a073807380919740917497839871a3419731403187a39143a471a37143717031)) = box27686_9_gram694_run0 := by decide +kernel

private theorem box27686_9_gram694_run : box27686_9_gram692_right.bind (run row27686Orientation.signs 21 0xa094a0848493a9839873a073807380919740917497839871a3419731403187a39143a471a37143717031) = box27686_9_gram694_run0 :=
  box27686_9_gram694_run0_eq

def box27686_9_gram694 : Tree 12 := .close 21 0xa094a0848493a9839873a073807380919740917497839871a3419731403187a39143a471a37143717031
private theorem box27686_9_gram694_checked : box27686_9_gram694.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram692_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram694_run (by decide +kernel)

def box27686_9_gram692 : Tree 12 := .split 0 0x0 1 7 (-100340092529788) box27686_9_gram693 box27686_9_gram694
private theorem box27686_9_gram692_checked : box27686_9_gram692.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram691_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram692_run box27686_9_gram692_left_eq box27686_9_gram692_right_eq box27686_9_gram693_checked box27686_9_gram694_checked

private def box27686_9_gram695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram691_right.bind (run row27686Orientation.signs 4 0x9731403191434371))).map Grid.toRows)
private def box27686_9_gram695_run0 : Option (Grid 12) := box27686_9_gram695_run0Rows.map Grid.ofRows
private theorem box27686_9_gram695_run0_eq : (box27686_9_gram691_right.bind (run row27686Orientation.signs 4 0x9731403191434371)) = box27686_9_gram695_run0 := by decide +kernel

private theorem box27686_9_gram695_run : box27686_9_gram691_right.bind (run row27686Orientation.signs 4 0x9731403191434371) = box27686_9_gram695_run0 :=
  box27686_9_gram695_run0_eq

private def box27686_9_gram695_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram695_run0 0 0 1 7 (-100340092529788) false).map Grid.toRows)
private def box27686_9_gram695_left : Option (Grid 12) := box27686_9_gram695_leftRows.map Grid.ofRows
private theorem box27686_9_gram695_left_eq : splitChild? row27686Orientation.signs box27686_9_gram695_run0 0 0 1 7 (-100340092529788) false = box27686_9_gram695_left := by decide +kernel

private def box27686_9_gram695_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram695_run0 0 0 1 7 (-100340092529788) true).map Grid.toRows)
private def box27686_9_gram695_right : Option (Grid 12) := box27686_9_gram695_rightRows.map Grid.ofRows
private theorem box27686_9_gram695_right_eq : splitChild? row27686Orientation.signs box27686_9_gram695_run0 0 0 1 7 (-100340092529788) true = box27686_9_gram695_right := by decide +kernel

private def box27686_9_gram696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram695_left.bind (run row27686Orientation.signs 12 0x817487a3849398739871a341974087a3a471a37143717031))).map Grid.toRows)
private def box27686_9_gram696_run0 : Option (Grid 12) := box27686_9_gram696_run0Rows.map Grid.ofRows
private theorem box27686_9_gram696_run0_eq : (box27686_9_gram695_left.bind (run row27686Orientation.signs 12 0x817487a3849398739871a341974087a3a471a37143717031)) = box27686_9_gram696_run0 := by decide +kernel

private theorem box27686_9_gram696_run : box27686_9_gram695_left.bind (run row27686Orientation.signs 12 0x817487a3849398739871a341974087a3a471a37143717031) = box27686_9_gram696_run0 :=
  box27686_9_gram696_run0_eq

def box27686_9_gram696 : Tree 12 := .close 12 0x817487a3849398739871a341974087a3a471a37143717031
private theorem box27686_9_gram696_checked : box27686_9_gram696.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram695_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram696_run (by decide +kernel)

private def box27686_9_gram697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram695_right.bind (run row27686Orientation.signs 16 0xa094a0848493a9839873a07380739871a3414031974087a3a471a37143717031))).map Grid.toRows)
private def box27686_9_gram697_run0 : Option (Grid 12) := box27686_9_gram697_run0Rows.map Grid.ofRows
private theorem box27686_9_gram697_run0_eq : (box27686_9_gram695_right.bind (run row27686Orientation.signs 16 0xa094a0848493a9839873a07380739871a3414031974087a3a471a37143717031)) = box27686_9_gram697_run0 := by decide +kernel

private theorem box27686_9_gram697_run : box27686_9_gram695_right.bind (run row27686Orientation.signs 16 0xa094a0848493a9839873a07380739871a3414031974087a3a471a37143717031) = box27686_9_gram697_run0 :=
  box27686_9_gram697_run0_eq

def box27686_9_gram697 : Tree 12 := .close 16 0xa094a0848493a9839873a07380739871a3414031974087a3a471a37143717031
private theorem box27686_9_gram697_checked : box27686_9_gram697.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram695_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram697_run (by decide +kernel)

def box27686_9_gram695 : Tree 12 := .split 4 0x9731403191434371 1 7 (-100340092529788) box27686_9_gram696 box27686_9_gram697
private theorem box27686_9_gram695_checked : box27686_9_gram695.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram691_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram695_run box27686_9_gram695_left_eq box27686_9_gram695_right_eq box27686_9_gram696_checked box27686_9_gram697_checked

def box27686_9_gram691 : Tree 12 := .split 0 0x0 3 7 (25102864344801) box27686_9_gram692 box27686_9_gram695
private theorem box27686_9_gram691_checked : box27686_9_gram691.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram690_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram691_run box27686_9_gram691_left_eq box27686_9_gram691_right_eq box27686_9_gram692_checked box27686_9_gram695_checked

private def box27686_9_gram698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram690_right.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
private def box27686_9_gram698_run0 : Option (Grid 12) := box27686_9_gram698_run0Rows.map Grid.ofRows
private theorem box27686_9_gram698_run0_eq : (box27686_9_gram690_right.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_9_gram698_run0 := by decide +kernel

private theorem box27686_9_gram698_run : box27686_9_gram690_right.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_9_gram698_run0 :=
  box27686_9_gram698_run0_eq

private def box27686_9_gram698_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram698_run0 0 0 3 7 (25102864344801) false).map Grid.toRows)
private def box27686_9_gram698_left : Option (Grid 12) := box27686_9_gram698_leftRows.map Grid.ofRows
private theorem box27686_9_gram698_left_eq : splitChild? row27686Orientation.signs box27686_9_gram698_run0 0 0 3 7 (25102864344801) false = box27686_9_gram698_left := by decide +kernel

private def box27686_9_gram698_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram698_run0 0 0 3 7 (25102864344801) true).map Grid.toRows)
private def box27686_9_gram698_right : Option (Grid 12) := box27686_9_gram698_rightRows.map Grid.ofRows
private theorem box27686_9_gram698_right_eq : splitChild? row27686Orientation.signs box27686_9_gram698_run0 0 0 3 7 (25102864344801) true = box27686_9_gram698_right := by decide +kernel

private def box27686_9_gram699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram698_left.bind (run row27686Orientation.signs 3 0x403143717031))).map Grid.toRows)
private def box27686_9_gram699_run0 : Option (Grid 12) := box27686_9_gram699_run0Rows.map Grid.ofRows
private theorem box27686_9_gram699_run0_eq : (box27686_9_gram698_left.bind (run row27686Orientation.signs 3 0x403143717031)) = box27686_9_gram699_run0 := by decide +kernel

private theorem box27686_9_gram699_run : box27686_9_gram698_left.bind (run row27686Orientation.signs 3 0x403143717031) = box27686_9_gram699_run0 :=
  box27686_9_gram699_run0_eq

private def box27686_9_gram699_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram699_run0 0 0 1 10 (147137857037959) false).map Grid.toRows)
private def box27686_9_gram699_left : Option (Grid 12) := box27686_9_gram699_leftRows.map Grid.ofRows
private theorem box27686_9_gram699_left_eq : splitChild? row27686Orientation.signs box27686_9_gram699_run0 0 0 1 10 (147137857037959) false = box27686_9_gram699_left := by decide +kernel

private def box27686_9_gram699_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram699_run0 0 0 1 10 (147137857037959) true).map Grid.toRows)
private def box27686_9_gram699_right : Option (Grid 12) := box27686_9_gram699_rightRows.map Grid.ofRows
private theorem box27686_9_gram699_right_eq : splitChild? row27686Orientation.signs box27686_9_gram699_run0 0 0 1 10 (147137857037959) true = box27686_9_gram699_right := by decide +kernel

private def box27686_9_gram700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram699_left.bind (run row27686Orientation.signs 5 0xa940a073a471a371a341))).map Grid.toRows)
private def box27686_9_gram700_run0 : Option (Grid 12) := box27686_9_gram700_run0Rows.map Grid.ofRows
private theorem box27686_9_gram700_run0_eq : (box27686_9_gram699_left.bind (run row27686Orientation.signs 5 0xa940a073a471a371a341)) = box27686_9_gram700_run0 := by decide +kernel

private theorem box27686_9_gram700_run : box27686_9_gram699_left.bind (run row27686Orientation.signs 5 0xa940a073a471a371a341) = box27686_9_gram700_run0 :=
  box27686_9_gram700_run0_eq

private def box27686_9_gram700_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram700_run0 0 0 1 7 (-100340092529788) false).map Grid.toRows)
private def box27686_9_gram700_left : Option (Grid 12) := box27686_9_gram700_leftRows.map Grid.ofRows
private theorem box27686_9_gram700_left_eq : splitChild? row27686Orientation.signs box27686_9_gram700_run0 0 0 1 7 (-100340092529788) false = box27686_9_gram700_left := by decide +kernel

private def box27686_9_gram700_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram700_run0 0 0 1 7 (-100340092529788) true).map Grid.toRows)
private def box27686_9_gram700_right : Option (Grid 12) := box27686_9_gram700_rightRows.map Grid.ofRows
private theorem box27686_9_gram700_right_eq : splitChild? row27686Orientation.signs box27686_9_gram700_run0 0 0 1 7 (-100340092529788) true = box27686_9_gram700_right := by decide +kernel

private def box27686_9_gram701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram700_left.bind (run row27686Orientation.signs 13 0xa09490a3a983a341a0414031a940981080a39143a471a3714371))).map Grid.toRows)
private def box27686_9_gram701_run0 : Option (Grid 12) := box27686_9_gram701_run0Rows.map Grid.ofRows
private theorem box27686_9_gram701_run0_eq : (box27686_9_gram700_left.bind (run row27686Orientation.signs 13 0xa09490a3a983a341a0414031a940981080a39143a471a3714371)) = box27686_9_gram701_run0 := by decide +kernel

private theorem box27686_9_gram701_run : box27686_9_gram700_left.bind (run row27686Orientation.signs 13 0xa09490a3a983a341a0414031a940981080a39143a471a3714371) = box27686_9_gram701_run0 :=
  box27686_9_gram701_run0_eq

def box27686_9_gram701 : Tree 12 := .close 13 0xa09490a3a983a341a0414031a940981080a39143a471a3714371
private theorem box27686_9_gram701_checked : box27686_9_gram701.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram700_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram701_run (by decide +kernel)

private def box27686_9_gram702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram700_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a273b792a34192a0a490a9409740b3a9b398b79490a3a98397839873a2735273a07398715371a051a34140313270a940974097a387a3a0735073914375a1a471a37143717031))).map Grid.toRows)
private def box27686_9_gram702_run0 : Option (Grid 12) := box27686_9_gram702_run0Rows.map Grid.ofRows
private theorem box27686_9_gram702_run0_eq : (box27686_9_gram700_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a273b792a34192a0a490a9409740b3a9b398b79490a3a98397839873a2735273a07398715371a051a34140313270a940974097a387a3a0735073914375a1a471a37143717031)) = box27686_9_gram702_run0 := by decide +kernel

private def box27686_9_gram702_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram702_run0.bind (run row27686Orientation.signs 6 0x52b6b2a3b573a273b792a341))).map Grid.toRows)
private def box27686_9_gram702_run32 : Option (Grid 12) := box27686_9_gram702_run32Rows.map Grid.ofRows
private theorem box27686_9_gram702_run32_eq : (box27686_9_gram702_run0.bind (run row27686Orientation.signs 6 0x52b6b2a3b573a273b792a341)) = box27686_9_gram702_run32 := by decide +kernel

private theorem box27686_9_gram702_run : box27686_9_gram700_right.bind (run row27686Orientation.signs 38 0x52b6b2a3b573a273b792a34192a0a490a9409740b3a9b398b79490a3a98397839873a2735273a07398715371a051a34140313270a940974097a387a3a0735073914375a1a471a37143717031) = box27686_9_gram702_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x52b6b2a3b573a273b792a34192a0a490a9409740b3a9b398b79490a3a98397839873a2735273a07398715371a051a34140313270a940974097a387a3a0735073914375a1a471a37143717031 box27686_9_gram702_run0_eq (box27686_9_gram702_run32_eq)

def box27686_9_gram702 : Tree 12 := .close 38 0x52b6b2a3b573a273b792a34192a0a490a9409740b3a9b398b79490a3a98397839873a2735273a07398715371a051a34140313270a940974097a387a3a0735073914375a1a471a37143717031
private theorem box27686_9_gram702_checked : box27686_9_gram702.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram700_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram702_run (by decide +kernel)

def box27686_9_gram700 : Tree 12 := .split 5 0xa940a073a471a371a341 1 7 (-100340092529788) box27686_9_gram701 box27686_9_gram702
private theorem box27686_9_gram700_checked : box27686_9_gram700.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram699_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram700_run box27686_9_gram700_left_eq box27686_9_gram700_right_eq box27686_9_gram701_checked box27686_9_gram702_checked

private def box27686_9_gram703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram699_right.bind (run row27686Orientation.signs 4 0x98a3a940a073a341))).map Grid.toRows)
private def box27686_9_gram703_run0 : Option (Grid 12) := box27686_9_gram703_run0Rows.map Grid.ofRows
private theorem box27686_9_gram703_run0_eq : (box27686_9_gram699_right.bind (run row27686Orientation.signs 4 0x98a3a940a073a341)) = box27686_9_gram703_run0 := by decide +kernel

private theorem box27686_9_gram703_run : box27686_9_gram699_right.bind (run row27686Orientation.signs 4 0x98a3a940a073a341) = box27686_9_gram703_run0 :=
  box27686_9_gram703_run0_eq

private def box27686_9_gram703_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram703_run0 0 0 1 7 (-100340092529788) false).map Grid.toRows)
private def box27686_9_gram703_left : Option (Grid 12) := box27686_9_gram703_leftRows.map Grid.ofRows
private theorem box27686_9_gram703_left_eq : splitChild? row27686Orientation.signs box27686_9_gram703_run0 0 0 1 7 (-100340092529788) false = box27686_9_gram703_left := by decide +kernel

private def box27686_9_gram703_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram703_run0 0 0 1 7 (-100340092529788) true).map Grid.toRows)
private def box27686_9_gram703_right : Option (Grid 12) := box27686_9_gram703_rightRows.map Grid.ofRows
private theorem box27686_9_gram703_right_eq : splitChild? row27686Orientation.signs box27686_9_gram703_run0 0 0 1 7 (-100340092529788) true = box27686_9_gram703_right := by decide +kernel

private def box27686_9_gram704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram703_left.bind (run row27686Orientation.signs 32 0x21b6b1a561a5b2a3b193b573b792ba32a62192a0b3a9b39861a5b794917497a390a3a9839873a621a9409840974084a797a387a380a38493a2732173a051a341a0414031327061a55073a47143717031))).map Grid.toRows)
private def box27686_9_gram704_run0 : Option (Grid 12) := box27686_9_gram704_run0Rows.map Grid.ofRows
private theorem box27686_9_gram704_run0_eq : (box27686_9_gram703_left.bind (run row27686Orientation.signs 32 0x21b6b1a561a5b2a3b193b573b792ba32a62192a0b3a9b39861a5b794917497a390a3a9839873a621a9409840974084a797a387a380a38493a2732173a051a341a0414031327061a55073a47143717031)) = box27686_9_gram704_run0 := by decide +kernel

private def box27686_9_gram704_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram704_run0.bind (run row27686Orientation.signs 8 0x21b6b1a561a5b2a3b193b573b792ba32))).map Grid.toRows)
private def box27686_9_gram704_run32 : Option (Grid 12) := box27686_9_gram704_run32Rows.map Grid.ofRows
private theorem box27686_9_gram704_run32_eq : (box27686_9_gram704_run0.bind (run row27686Orientation.signs 8 0x21b6b1a561a5b2a3b193b573b792ba32)) = box27686_9_gram704_run32 := by decide +kernel

private theorem box27686_9_gram704_run : box27686_9_gram703_left.bind (run row27686Orientation.signs 40 0x21b6b1a561a5b2a3b193b573b792ba32a62192a0b3a9b39861a5b794917497a390a3a9839873a621a9409840974084a797a387a380a38493a2732173a051a341a0414031327061a55073a47143717031) = box27686_9_gram704_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x21b6b1a561a5b2a3b193b573b792ba32a62192a0b3a9b39861a5b794917497a390a3a9839873a621a9409840974084a797a387a380a38493a2732173a051a341a0414031327061a55073a47143717031 box27686_9_gram704_run0_eq (box27686_9_gram704_run32_eq)

def box27686_9_gram704 : Tree 12 := .close 40 0x21b6b1a561a5b2a3b193b573b792ba32a62192a0b3a9b39861a5b794917497a390a3a9839873a621a9409840974084a797a387a380a38493a2732173a051a341a0414031327061a55073a47143717031
private theorem box27686_9_gram704_checked : box27686_9_gram704.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram703_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram704_run (by decide +kernel)

private def box27686_9_gram705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram703_right.bind (run row27686Orientation.signs 32 0x7062769160919761762160a996b861a576a2a651a621862161a5987382739173a6219740914061a590a38793a983a0515031a621a9409840974097a387a38493a2732173a073807384715371a3414031327084a761a5a67587a3507387a175a1a47143717031))).map Grid.toRows)
private def box27686_9_gram705_run0 : Option (Grid 12) := box27686_9_gram705_run0Rows.map Grid.ofRows
private theorem box27686_9_gram705_run0_eq : (box27686_9_gram703_right.bind (run row27686Orientation.signs 32 0x7062769160919761762160a996b861a576a2a651a621862161a5987382739173a6219740914061a590a38793a983a0515031a621a9409840974097a387a38493a2732173a073807384715371a3414031327084a761a5a67587a3507387a175a1a47143717031)) = box27686_9_gram705_run0 := by decide +kernel

private def box27686_9_gram705_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram705_run0.bind (run row27686Orientation.signs 19 0x7062769160919761762160a996b861a576a2a651a621862161a5987382739173a62197409140))).map Grid.toRows)
private def box27686_9_gram705_run32 : Option (Grid 12) := box27686_9_gram705_run32Rows.map Grid.ofRows
private theorem box27686_9_gram705_run32_eq : (box27686_9_gram705_run0.bind (run row27686Orientation.signs 19 0x7062769160919761762160a996b861a576a2a651a621862161a5987382739173a62197409140)) = box27686_9_gram705_run32 := by decide +kernel

private theorem box27686_9_gram705_run : box27686_9_gram703_right.bind (run row27686Orientation.signs 51 0x7062769160919761762160a996b861a576a2a651a621862161a5987382739173a6219740914061a590a38793a983a0515031a621a9409840974097a387a38493a2732173a073807384715371a3414031327084a761a5a67587a3507387a175a1a47143717031) = box27686_9_gram705_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x7062769160919761762160a996b861a576a2a651a621862161a5987382739173a6219740914061a590a38793a983a0515031a621a9409840974097a387a38493a2732173a073807384715371a3414031327084a761a5a67587a3507387a175a1a47143717031 box27686_9_gram705_run0_eq (box27686_9_gram705_run32_eq)

def box27686_9_gram705 : Tree 12 := .close 51 0x7062769160919761762160a996b861a576a2a651a621862161a5987382739173a6219740914061a590a38793a983a0515031a621a9409840974097a387a38493a2732173a073807384715371a3414031327084a761a5a67587a3507387a175a1a47143717031
private theorem box27686_9_gram705_checked : box27686_9_gram705.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram703_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram705_run (by decide +kernel)

def box27686_9_gram703 : Tree 12 := .split 4 0x98a3a940a073a341 1 7 (-100340092529788) box27686_9_gram704 box27686_9_gram705
private theorem box27686_9_gram703_checked : box27686_9_gram703.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram699_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram703_run box27686_9_gram703_left_eq box27686_9_gram703_right_eq box27686_9_gram704_checked box27686_9_gram705_checked

def box27686_9_gram699 : Tree 12 := .split 3 0x403143717031 1 10 (147137857037959) box27686_9_gram700 box27686_9_gram703
private theorem box27686_9_gram699_checked : box27686_9_gram699.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram698_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram699_run box27686_9_gram699_left_eq box27686_9_gram699_right_eq box27686_9_gram700_checked box27686_9_gram703_checked

private def box27686_9_gram706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram698_right.bind (run row27686Orientation.signs 15 0x84939853957385738073974087a39741a341403191735073914343717031))).map Grid.toRows)
private def box27686_9_gram706_run0 : Option (Grid 12) := box27686_9_gram706_run0Rows.map Grid.ofRows
private theorem box27686_9_gram706_run0_eq : (box27686_9_gram698_right.bind (run row27686Orientation.signs 15 0x84939853957385738073974087a39741a341403191735073914343717031)) = box27686_9_gram706_run0 := by decide +kernel

private theorem box27686_9_gram706_run : box27686_9_gram698_right.bind (run row27686Orientation.signs 15 0x84939853957385738073974087a39741a341403191735073914343717031) = box27686_9_gram706_run0 :=
  box27686_9_gram706_run0_eq

private def box27686_9_gram706_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram706_run0 0 0 1 10 (147137857037959) false).map Grid.toRows)
private def box27686_9_gram706_left : Option (Grid 12) := box27686_9_gram706_leftRows.map Grid.ofRows
private theorem box27686_9_gram706_left_eq : splitChild? row27686Orientation.signs box27686_9_gram706_run0 0 0 1 10 (147137857037959) false = box27686_9_gram706_left := by decide +kernel

private def box27686_9_gram706_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram706_run0 0 0 1 10 (147137857037959) true).map Grid.toRows)
private def box27686_9_gram706_right : Option (Grid 12) := box27686_9_gram706_rightRows.map Grid.ofRows
private theorem box27686_9_gram706_right_eq : splitChild? row27686Orientation.signs box27686_9_gram706_run0 0 0 1 10 (147137857037959) true = box27686_9_gram706_right := by decide +kernel

private def box27686_9_gram707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram706_left.bind (run row27686Orientation.signs 32 0xa15252b6b2a3ba83b573a2735273b792a34192a032a09740b3a9b39843a790a3a98397839873a273a341403132a0a490a94043a7b79497a387a390a3a983a273a073a34132a0a490a94090a3a983a273a073a34132a0a490a940984084a790a387938493a98398a0a940984090a380a38493a983a341a940984084a787a3a273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_9_gram707_run0 : Option (Grid 12) := box27686_9_gram707_run0Rows.map Grid.ofRows
private theorem box27686_9_gram707_run0_eq : (box27686_9_gram706_left.bind (run row27686Orientation.signs 32 0xa15252b6b2a3ba83b573a2735273b792a34192a032a09740b3a9b39843a790a3a98397839873a273a341403132a0a490a94043a7b79497a387a390a3a983a273a073a34132a0a490a94090a3a983a273a073a34132a0a490a940984084a790a387938493a98398a0a940984090a380a38493a983a341a940984084a787a3a273a07375a1a471a051a341)) = box27686_9_gram707_run0 := by decide +kernel

private def box27686_9_gram707_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram707_run0.bind (run row27686Orientation.signs 32 0xa15252b6b2a3ba83b573a2735273b792a34192a032a09740b3a9b39843a790a3a98397839873a273a341403132a0a490a94043a7b79497a387a390a3a983a273a073a34132a0a490a940))).map Grid.toRows)
private def box27686_9_gram707_run32 : Option (Grid 12) := box27686_9_gram707_run32Rows.map Grid.ofRows
private theorem box27686_9_gram707_run32_eq : (box27686_9_gram707_run0.bind (run row27686Orientation.signs 32 0xa15252b6b2a3ba83b573a2735273b792a34192a032a09740b3a9b39843a790a3a98397839873a273a341403132a0a490a94043a7b79497a387a390a3a983a273a073a34132a0a490a940)) = box27686_9_gram707_run32 := by decide +kernel

private def box27686_9_gram707_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram707_run32.bind (run row27686Orientation.signs 5 0xa15252b6b2a3ba83b573))).map Grid.toRows)
private def box27686_9_gram707_run64 : Option (Grid 12) := box27686_9_gram707_run64Rows.map Grid.ofRows
private theorem box27686_9_gram707_run64_eq : (box27686_9_gram707_run32.bind (run row27686Orientation.signs 5 0xa15252b6b2a3ba83b573)) = box27686_9_gram707_run64 := by decide +kernel

private theorem box27686_9_gram707_run : box27686_9_gram706_left.bind (run row27686Orientation.signs 69 0xa15252b6b2a3ba83b573a2735273b792a34192a032a09740b3a9b39843a790a3a98397839873a273a341403132a0a490a94043a7b79497a387a390a3a983a273a073a34132a0a490a94090a3a983a273a073a34132a0a490a940984084a790a387938493a98398a0a940984090a380a38493a983a341a940984084a787a3a273a07375a1a471a051a341) = box27686_9_gram707_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0xa15252b6b2a3ba83b573a2735273b792a34192a032a09740b3a9b39843a790a3a98397839873a273a341403132a0a490a94043a7b79497a387a390a3a983a273a073a34132a0a490a94090a3a983a273a073a34132a0a490a940984084a790a387938493a98398a0a940984090a380a38493a983a341a940984084a787a3a273a07375a1a471a051a341 box27686_9_gram707_run0_eq (run_from_eq row27686Orientation.signs 32 5 0xa15252b6b2a3ba83b573a2735273b792a34192a032a09740b3a9b39843a790a3a98397839873a273a341403132a0a490a94043a7b79497a387a390a3a983a273a073a34132a0a490a940 box27686_9_gram707_run32_eq (box27686_9_gram707_run64_eq))

def box27686_9_gram707 : Tree 12 := .close 69 0xa15252b6b2a3ba83b573a2735273b792a34192a032a09740b3a9b39843a790a3a98397839873a273a341403132a0a490a94043a7b79497a387a390a3a983a273a073a34132a0a490a94090a3a983a273a073a34132a0a490a940984084a790a387938493a98398a0a940984090a380a38493a983a341a940984084a787a3a273a07375a1a471a051a341
private theorem box27686_9_gram707_checked : box27686_9_gram707.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram706_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram707_run (by decide +kernel)

private def box27686_9_gram708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram706_right.bind (run row27686Orientation.signs 32 0x61a5a2738273217376a2a651a62132a061a5a2732173a62132a061a5a27321736372a62132a0984084a761a587938493a2732173807332a0984084a787938493a27332a098408493a273807332a0a940984084a787a38493a273a073a34132a0984084a7a273a471a051a341))).map Grid.toRows)
private def box27686_9_gram708_run0 : Option (Grid 12) := box27686_9_gram708_run0Rows.map Grid.ofRows
private theorem box27686_9_gram708_run0_eq : (box27686_9_gram706_right.bind (run row27686Orientation.signs 32 0x61a5a2738273217376a2a651a62132a061a5a2732173a62132a061a5a27321736372a62132a0984084a761a587938493a2732173807332a0984084a787938493a27332a098408493a273807332a0a940984084a787a38493a273a073a34132a0984084a7a273a471a051a341)) = box27686_9_gram708_run0 := by decide +kernel

private def box27686_9_gram708_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram708_run0.bind (run row27686Orientation.signs 22 0x61a5a2738273217376a2a651a62132a061a5a2732173a62132a061a5a27321736372a62132a0984084a761a5))).map Grid.toRows)
private def box27686_9_gram708_run32 : Option (Grid 12) := box27686_9_gram708_run32Rows.map Grid.ofRows
private theorem box27686_9_gram708_run32_eq : (box27686_9_gram708_run0.bind (run row27686Orientation.signs 22 0x61a5a2738273217376a2a651a62132a061a5a2732173a62132a061a5a27321736372a62132a0984084a761a5)) = box27686_9_gram708_run32 := by decide +kernel

private theorem box27686_9_gram708_run : box27686_9_gram706_right.bind (run row27686Orientation.signs 54 0x61a5a2738273217376a2a651a62132a061a5a2732173a62132a061a5a27321736372a62132a0984084a761a587938493a2732173807332a0984084a787938493a27332a098408493a273807332a0a940984084a787a38493a273a073a34132a0984084a7a273a471a051a341) = box27686_9_gram708_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x61a5a2738273217376a2a651a62132a061a5a2732173a62132a061a5a27321736372a62132a0984084a761a587938493a2732173807332a0984084a787938493a27332a098408493a273807332a0a940984084a787a38493a273a073a34132a0984084a7a273a471a051a341 box27686_9_gram708_run0_eq (box27686_9_gram708_run32_eq)

private def box27686_9_gram708_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram708_run32 0 0 1 7 (-100340092529788) false).map Grid.toRows)
private def box27686_9_gram708_left : Option (Grid 12) := box27686_9_gram708_leftRows.map Grid.ofRows
private theorem box27686_9_gram708_left_eq : splitChild? row27686Orientation.signs box27686_9_gram708_run32 0 0 1 7 (-100340092529788) false = box27686_9_gram708_left := by decide +kernel

private def box27686_9_gram708_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram708_run32 0 0 1 7 (-100340092529788) true).map Grid.toRows)
private def box27686_9_gram708_right : Option (Grid 12) := box27686_9_gram708_rightRows.map Grid.ofRows
private theorem box27686_9_gram708_right_eq : splitChild? row27686Orientation.signs box27686_9_gram708_run32 0 0 1 7 (-100340092529788) true = box27686_9_gram708_right := by decide +kernel

private def box27686_9_gram709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram708_left.bind (run row27686Orientation.signs 10 0xa09490a3a983a073a3414031a940a47143717031))).map Grid.toRows)
private def box27686_9_gram709_run0 : Option (Grid 12) := box27686_9_gram709_run0Rows.map Grid.ofRows
private theorem box27686_9_gram709_run0_eq : (box27686_9_gram708_left.bind (run row27686Orientation.signs 10 0xa09490a3a983a073a3414031a940a47143717031)) = box27686_9_gram709_run0 := by decide +kernel

private theorem box27686_9_gram709_run : box27686_9_gram708_left.bind (run row27686Orientation.signs 10 0xa09490a3a983a073a3414031a940a47143717031) = box27686_9_gram709_run0 :=
  box27686_9_gram709_run0_eq

def box27686_9_gram709 : Tree 12 := .close 10 0xa09490a3a983a073a3414031a940a47143717031
private theorem box27686_9_gram709_checked : box27686_9_gram709.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram708_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram709_run (by decide +kernel)

private def box27686_9_gram710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram708_right.bind (run row27686Orientation.signs 32 0x63a996b898b6a98398739671a651a3418621762163213270a9409740914086b961a587a396a390a3a983a07391439671a471a371637143718261a6517031a621862176216321))).map Grid.toRows)
private def box27686_9_gram710_run0 : Option (Grid 12) := box27686_9_gram710_run0Rows.map Grid.ofRows
private theorem box27686_9_gram710_run0_eq : (box27686_9_gram708_right.bind (run row27686Orientation.signs 32 0x63a996b898b6a98398739671a651a3418621762163213270a9409740914086b961a587a396a390a3a983a07391439671a471a371637143718261a6517031a621862176216321)) = box27686_9_gram710_run0 := by decide +kernel

private def box27686_9_gram710_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram710_run0.bind (run row27686Orientation.signs 3 0x63a996b898b6))).map Grid.toRows)
private def box27686_9_gram710_run32 : Option (Grid 12) := box27686_9_gram710_run32Rows.map Grid.ofRows
private theorem box27686_9_gram710_run32_eq : (box27686_9_gram710_run0.bind (run row27686Orientation.signs 3 0x63a996b898b6)) = box27686_9_gram710_run32 := by decide +kernel

private theorem box27686_9_gram710_run : box27686_9_gram708_right.bind (run row27686Orientation.signs 35 0x63a996b898b6a98398739671a651a3418621762163213270a9409740914086b961a587a396a390a3a983a07391439671a471a371637143718261a6517031a621862176216321) = box27686_9_gram710_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x63a996b898b6a98398739671a651a3418621762163213270a9409740914086b961a587a396a390a3a983a07391439671a471a371637143718261a6517031a621862176216321 box27686_9_gram710_run0_eq (box27686_9_gram710_run32_eq)

def box27686_9_gram710 : Tree 12 := .close 35 0x63a996b898b6a98398739671a651a3418621762163213270a9409740914086b961a587a396a390a3a983a07391439671a471a371637143718261a6517031a621862176216321
private theorem box27686_9_gram710_checked : box27686_9_gram710.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram708_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram710_run (by decide +kernel)

def box27686_9_gram708 : Tree 12 := .split 54 0x61a5a2738273217376a2a651a62132a061a5a2732173a62132a061a5a27321736372a62132a0984084a761a587938493a2732173807332a0984084a787938493a27332a098408493a273807332a0a940984084a787a38493a273a073a34132a0984084a7a273a471a051a341 1 7 (-100340092529788) box27686_9_gram709 box27686_9_gram710
private theorem box27686_9_gram708_checked : box27686_9_gram708.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram706_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram708_run box27686_9_gram708_left_eq box27686_9_gram708_right_eq box27686_9_gram709_checked box27686_9_gram710_checked

def box27686_9_gram706 : Tree 12 := .split 15 0x84939853957385738073974087a39741a341403191735073914343717031 1 10 (147137857037959) box27686_9_gram707 box27686_9_gram708
private theorem box27686_9_gram706_checked : box27686_9_gram706.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram698_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram706_run box27686_9_gram706_left_eq box27686_9_gram706_right_eq box27686_9_gram707_checked box27686_9_gram708_checked

def box27686_9_gram698 : Tree 12 := .split 2 0x75a1a471 3 7 (25102864344801) box27686_9_gram699 box27686_9_gram706
private theorem box27686_9_gram698_checked : box27686_9_gram698.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram690_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram698_run box27686_9_gram698_left_eq box27686_9_gram698_right_eq box27686_9_gram699_checked box27686_9_gram706_checked

def box27686_9_gram690 : Tree 12 := .split 6 0x9230a94195414375a4715471 1 10 (135438415910916) box27686_9_gram691 box27686_9_gram698
theorem box27686_9_gram690_checked : box27686_9_gram690.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram689_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram690_run box27686_9_gram690_left_eq box27686_9_gram690_right_eq box27686_9_gram691_checked box27686_9_gram698_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
