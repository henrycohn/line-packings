module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

/-! # Gram checks for row 27686 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_28_gram701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram700_left.bind (run row27686Orientation.signs 13 0x849380738471983184314031327087a39143a371537143717031))).map Grid.toRows)
private def box27686_28_gram701_run0 : Option (Grid 12) := box27686_28_gram701_run0Rows.map Grid.ofRows
private theorem box27686_28_gram701_run0_eq : (box27686_28_gram700_left.bind (run row27686Orientation.signs 13 0x849380738471983184314031327087a39143a371537143717031)) = box27686_28_gram701_run0 := by decide +kernel

private theorem box27686_28_gram701_run : box27686_28_gram700_left.bind (run row27686Orientation.signs 13 0x849380738471983184314031327087a39143a371537143717031) = box27686_28_gram701_run0 :=
  box27686_28_gram701_run0_eq

private def box27686_28_gram701_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram701_run0 0 0 1 10 (129970111187522) false).map Grid.toRows)
private def box27686_28_gram701_left : Option (Grid 12) := box27686_28_gram701_leftRows.map Grid.ofRows
private theorem box27686_28_gram701_left_eq : splitChild? row27686Orientation.signs box27686_28_gram701_run0 0 0 1 10 (129970111187522) false = box27686_28_gram701_left := by decide +kernel

private def box27686_28_gram701_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram701_run0 0 0 1 10 (129970111187522) true).map Grid.toRows)
private def box27686_28_gram701_right : Option (Grid 12) := box27686_28_gram701_rightRows.map Grid.ofRows
private theorem box27686_28_gram701_right_eq : splitChild? row27686Orientation.signs box27686_28_gram701_run0 0 0 1 10 (129970111187522) true = box27686_28_gram701_right := by decide +kernel

private def box27686_28_gram702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram701_left.bind (run row27686Orientation.signs 16 0xa9406320a983605284715371a0415041984087a35273a07375a154a1a471a371))).map Grid.toRows)
private def box27686_28_gram702_run0 : Option (Grid 12) := box27686_28_gram702_run0Rows.map Grid.ofRows
private theorem box27686_28_gram702_run0_eq : (box27686_28_gram701_left.bind (run row27686Orientation.signs 16 0xa9406320a983605284715371a0415041984087a35273a07375a154a1a471a371)) = box27686_28_gram702_run0 := by decide +kernel

private theorem box27686_28_gram702_run : box27686_28_gram701_left.bind (run row27686Orientation.signs 16 0xa9406320a983605284715371a0415041984087a35273a07375a154a1a471a371) = box27686_28_gram702_run0 :=
  box27686_28_gram702_run0_eq

private def box27686_28_gram702_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram702_run0 0 0 3 7 (-20210692644388) false).map Grid.toRows)
private def box27686_28_gram702_left : Option (Grid 12) := box27686_28_gram702_leftRows.map Grid.ofRows
private theorem box27686_28_gram702_left_eq : splitChild? row27686Orientation.signs box27686_28_gram702_run0 0 0 3 7 (-20210692644388) false = box27686_28_gram702_left := by decide +kernel

private def box27686_28_gram702_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram702_run0 0 0 3 7 (-20210692644388) true).map Grid.toRows)
private def box27686_28_gram702_right : Option (Grid 12) := box27686_28_gram702_rightRows.map Grid.ofRows
private theorem box27686_28_gram702_right_eq : splitChild? row27686Orientation.signs box27686_28_gram702_run0 0 0 3 7 (-20210692644388) true = box27686_28_gram702_right := by decide +kernel

private def box27686_28_gram703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram702_left.bind (run row27686Orientation.signs 29 0x96a1a6758273763261a584939873a653635297a38793a983527332709840974087a375a390a3849380739143a371537143719741703198409140))).map Grid.toRows)
private def box27686_28_gram703_run0 : Option (Grid 12) := box27686_28_gram703_run0Rows.map Grid.ofRows
private theorem box27686_28_gram703_run0_eq : (box27686_28_gram702_left.bind (run row27686Orientation.signs 29 0x96a1a6758273763261a584939873a653635297a38793a983527332709840974087a375a390a3849380739143a371537143719741703198409140)) = box27686_28_gram703_run0 := by decide +kernel

private theorem box27686_28_gram703_run : box27686_28_gram702_left.bind (run row27686Orientation.signs 29 0x96a1a6758273763261a584939873a653635297a38793a983527332709840974087a375a390a3849380739143a371537143719741703198409140) = box27686_28_gram703_run0 :=
  box27686_28_gram703_run0_eq

private def box27686_28_gram703_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram703_run0 0 0 1 7 (-90779292159762) false).map Grid.toRows)
private def box27686_28_gram703_left : Option (Grid 12) := box27686_28_gram703_leftRows.map Grid.ofRows
private theorem box27686_28_gram703_left_eq : splitChild? row27686Orientation.signs box27686_28_gram703_run0 0 0 1 7 (-90779292159762) false = box27686_28_gram703_left := by decide +kernel

private def box27686_28_gram703_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram703_run0 0 0 1 7 (-90779292159762) true).map Grid.toRows)
private def box27686_28_gram703_right : Option (Grid 12) := box27686_28_gram703_rightRows.map Grid.ofRows
private theorem box27686_28_gram703_right_eq : splitChild? row27686Orientation.signs box27686_28_gram703_run0 0 0 1 7 (-90779292159762) true = box27686_28_gram703_right := by decide +kernel

private def box27686_28_gram704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram703_left.bind (run row27686Orientation.signs 32 0x93a898b696a598739573a6536352862182703270a940974086b961a5a67597a387a396a380a3a9838273527381732173a0738073a653635275a1a471a3716371537187417031))).map Grid.toRows)
private def box27686_28_gram704_run0 : Option (Grid 12) := box27686_28_gram704_run0Rows.map Grid.ofRows
private theorem box27686_28_gram704_run0_eq : (box27686_28_gram703_left.bind (run row27686Orientation.signs 32 0x93a898b696a598739573a6536352862182703270a940974086b961a5a67597a387a396a380a3a9838273527381732173a0738073a653635275a1a471a3716371537187417031)) = box27686_28_gram704_run0 := by decide +kernel

private def box27686_28_gram704_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram704_run0.bind (run row27686Orientation.signs 3 0x93a898b696a5))).map Grid.toRows)
private def box27686_28_gram704_run32 : Option (Grid 12) := box27686_28_gram704_run32Rows.map Grid.ofRows
private theorem box27686_28_gram704_run32_eq : (box27686_28_gram704_run0.bind (run row27686Orientation.signs 3 0x93a898b696a5)) = box27686_28_gram704_run32 := by decide +kernel

private theorem box27686_28_gram704_run : box27686_28_gram703_left.bind (run row27686Orientation.signs 35 0x93a898b696a598739573a6536352862182703270a940974086b961a5a67597a387a396a380a3a9838273527381732173a0738073a653635275a1a471a3716371537187417031) = box27686_28_gram704_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x93a898b696a598739573a6536352862182703270a940974086b961a5a67597a387a396a380a3a9838273527381732173a0738073a653635275a1a471a3716371537187417031 box27686_28_gram704_run0_eq (box27686_28_gram704_run32_eq)

def box27686_28_gram704 : Tree 12 := .close 35 0x93a898b696a598739573a6536352862182703270a940974086b961a5a67597a387a396a380a3a9838273527381732173a0738073a653635275a1a471a3716371537187417031
private theorem box27686_28_gram704_checked : box27686_28_gram704.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram703_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram704_run (by decide +kernel)

private def box27686_28_gram705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram703_right.bind (run row27686Orientation.signs 32 0x862186b996b861a598739673827381732173a65376926352862182703270974086b961a587a396a392a390a380a3a983a27352732173a0738073a653635275a1a371637153717031))).map Grid.toRows)
private def box27686_28_gram705_run0 : Option (Grid 12) := box27686_28_gram705_run0Rows.map Grid.ofRows
private theorem box27686_28_gram705_run0_eq : (box27686_28_gram703_right.bind (run row27686Orientation.signs 32 0x862186b996b861a598739673827381732173a65376926352862182703270974086b961a587a396a392a390a380a3a983a27352732173a0738073a653635275a1a371637153717031)) = box27686_28_gram705_run0 := by decide +kernel

private def box27686_28_gram705_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram705_run0.bind (run row27686Orientation.signs 4 0x862186b996b861a5))).map Grid.toRows)
private def box27686_28_gram705_run32 : Option (Grid 12) := box27686_28_gram705_run32Rows.map Grid.ofRows
private theorem box27686_28_gram705_run32_eq : (box27686_28_gram705_run0.bind (run row27686Orientation.signs 4 0x862186b996b861a5)) = box27686_28_gram705_run32 := by decide +kernel

private theorem box27686_28_gram705_run : box27686_28_gram703_right.bind (run row27686Orientation.signs 36 0x862186b996b861a598739673827381732173a65376926352862182703270974086b961a587a396a392a390a380a3a983a27352732173a0738073a653635275a1a371637153717031) = box27686_28_gram705_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x862186b996b861a598739673827381732173a65376926352862182703270974086b961a587a396a392a390a380a3a983a27352732173a0738073a653635275a1a371637153717031 box27686_28_gram705_run0_eq (box27686_28_gram705_run32_eq)

def box27686_28_gram705 : Tree 12 := .close 36 0x862186b996b861a598739673827381732173a65376926352862182703270974086b961a587a396a392a390a380a3a983a27352732173a0738073a653635275a1a371637153717031
private theorem box27686_28_gram705_checked : box27686_28_gram705.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram703_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram705_run (by decide +kernel)

def box27686_28_gram703 : Tree 12 := .split 29 0x96a1a6758273763261a584939873a653635297a38793a983527332709840974087a375a390a3849380739143a371537143719741703198409140 1 7 (-90779292159762) box27686_28_gram704 box27686_28_gram705
private theorem box27686_28_gram703_checked : box27686_28_gram703.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram702_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram703_run box27686_28_gram703_left_eq box27686_28_gram703_right_eq box27686_28_gram704_checked box27686_28_gram705_checked

private def box27686_28_gram706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram702_right.bind (run row27686Orientation.signs 23 0x96a161a5a675a6536352605276328493a98398735273635232709840974087a390a380a352735073a37197317031))).map Grid.toRows)
private def box27686_28_gram706_run0 : Option (Grid 12) := box27686_28_gram706_run0Rows.map Grid.ofRows
private theorem box27686_28_gram706_run0_eq : (box27686_28_gram702_right.bind (run row27686Orientation.signs 23 0x96a161a5a675a6536352605276328493a98398735273635232709840974087a390a380a352735073a37197317031)) = box27686_28_gram706_run0 := by decide +kernel

private theorem box27686_28_gram706_run : box27686_28_gram702_right.bind (run row27686Orientation.signs 23 0x96a161a5a675a6536352605276328493a98398735273635232709840974087a390a380a352735073a37197317031) = box27686_28_gram706_run0 :=
  box27686_28_gram706_run0_eq

private def box27686_28_gram706_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram706_run0 0 0 1 7 (-90779292159762) false).map Grid.toRows)
private def box27686_28_gram706_left : Option (Grid 12) := box27686_28_gram706_leftRows.map Grid.ofRows
private theorem box27686_28_gram706_left_eq : splitChild? row27686Orientation.signs box27686_28_gram706_run0 0 0 1 7 (-90779292159762) false = box27686_28_gram706_left := by decide +kernel

private def box27686_28_gram706_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram706_run0 0 0 1 7 (-90779292159762) true).map Grid.toRows)
private def box27686_28_gram706_right : Option (Grid 12) := box27686_28_gram706_rightRows.map Grid.ofRows
private theorem box27686_28_gram706_right_eq : splitChild? row27686Orientation.signs box27686_28_gram706_run0 0 0 1 7 (-90779292159762) true = box27686_28_gram706_right := by decide +kernel

private def box27686_28_gram707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram706_left.bind (run row27686Orientation.signs 21 0x98b69873967376928621974086b997a387a396a392a382a3a983a273827381732173a371637187417031))).map Grid.toRows)
private def box27686_28_gram707_run0 : Option (Grid 12) := box27686_28_gram707_run0Rows.map Grid.ofRows
private theorem box27686_28_gram707_run0_eq : (box27686_28_gram706_left.bind (run row27686Orientation.signs 21 0x98b69873967376928621974086b997a387a396a392a382a3a983a273827381732173a371637187417031)) = box27686_28_gram707_run0 := by decide +kernel

private theorem box27686_28_gram707_run : box27686_28_gram706_left.bind (run row27686Orientation.signs 21 0x98b69873967376928621974086b997a387a396a392a382a3a983a273827381732173a371637187417031) = box27686_28_gram707_run0 :=
  box27686_28_gram707_run0_eq

def box27686_28_gram707 : Tree 12 := .close 21 0x98b69873967376928621974086b997a387a396a392a382a3a983a273827381732173a371637187417031
private theorem box27686_28_gram707_checked : box27686_28_gram707.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram706_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram707_run (by decide +kernel)

private def box27686_28_gram708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram706_right.bind (run row27686Orientation.signs 32 0x93a8a39898b698a39873967376926352862132709650a940974086b961a587a396a395a392a382a390a3a983a2738273527381732173a0735073a6539543635275a1a471a37163715371437187417031))).map Grid.toRows)
private def box27686_28_gram708_run0 : Option (Grid 12) := box27686_28_gram708_run0Rows.map Grid.ofRows
private theorem box27686_28_gram708_run0_eq : (box27686_28_gram706_right.bind (run row27686Orientation.signs 32 0x93a8a39898b698a39873967376926352862132709650a940974086b961a587a396a395a392a382a390a3a983a2738273527381732173a0735073a6539543635275a1a471a37163715371437187417031)) = box27686_28_gram708_run0 := by decide +kernel

private def box27686_28_gram708_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram708_run0.bind (run row27686Orientation.signs 8 0x93a8a39898b698a39873967376926352))).map Grid.toRows)
private def box27686_28_gram708_run32 : Option (Grid 12) := box27686_28_gram708_run32Rows.map Grid.ofRows
private theorem box27686_28_gram708_run32_eq : (box27686_28_gram708_run0.bind (run row27686Orientation.signs 8 0x93a8a39898b698a39873967376926352)) = box27686_28_gram708_run32 := by decide +kernel

private theorem box27686_28_gram708_run : box27686_28_gram706_right.bind (run row27686Orientation.signs 40 0x93a8a39898b698a39873967376926352862132709650a940974086b961a587a396a395a392a382a390a3a983a2738273527381732173a0735073a6539543635275a1a471a37163715371437187417031) = box27686_28_gram708_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x93a8a39898b698a39873967376926352862132709650a940974086b961a587a396a395a392a382a390a3a983a2738273527381732173a0735073a6539543635275a1a471a37163715371437187417031 box27686_28_gram708_run0_eq (box27686_28_gram708_run32_eq)

def box27686_28_gram708 : Tree 12 := .close 40 0x93a8a39898b698a39873967376926352862132709650a940974086b961a587a396a395a392a382a390a3a983a2738273527381732173a0735073a6539543635275a1a471a37163715371437187417031
private theorem box27686_28_gram708_checked : box27686_28_gram708.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram706_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram708_run (by decide +kernel)

def box27686_28_gram706 : Tree 12 := .split 23 0x96a161a5a675a6536352605276328493a98398735273635232709840974087a390a380a352735073a37197317031 1 7 (-90779292159762) box27686_28_gram707 box27686_28_gram708
private theorem box27686_28_gram706_checked : box27686_28_gram706.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram702_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram706_run box27686_28_gram706_left_eq box27686_28_gram706_right_eq box27686_28_gram707_checked box27686_28_gram708_checked

def box27686_28_gram702 : Tree 12 := .split 16 0xa9406320a983605284715371a0415041984087a35273a07375a154a1a471a371 3 7 (-20210692644388) box27686_28_gram703 box27686_28_gram706
private theorem box27686_28_gram702_checked : box27686_28_gram702.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram701_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram702_run box27686_28_gram702_left_eq box27686_28_gram702_right_eq box27686_28_gram703_checked box27686_28_gram706_checked

private def box27686_28_gram709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram701_right.bind (run row27686Orientation.signs 6 0x632060525273507375a1a471))).map Grid.toRows)
private def box27686_28_gram709_run0 : Option (Grid 12) := box27686_28_gram709_run0Rows.map Grid.ofRows
private theorem box27686_28_gram709_run0_eq : (box27686_28_gram701_right.bind (run row27686Orientation.signs 6 0x632060525273507375a1a471)) = box27686_28_gram709_run0 := by decide +kernel

private theorem box27686_28_gram709_run : box27686_28_gram701_right.bind (run row27686Orientation.signs 6 0x632060525273507375a1a471) = box27686_28_gram709_run0 :=
  box27686_28_gram709_run0_eq

private def box27686_28_gram709_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram709_run0 0 0 3 7 (-20210692644388) false).map Grid.toRows)
private def box27686_28_gram709_left : Option (Grid 12) := box27686_28_gram709_leftRows.map Grid.ofRows
private theorem box27686_28_gram709_left_eq : splitChild? row27686Orientation.signs box27686_28_gram709_run0 0 0 3 7 (-20210692644388) false = box27686_28_gram709_left := by decide +kernel

private def box27686_28_gram709_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram709_run0 0 0 3 7 (-20210692644388) true).map Grid.toRows)
private def box27686_28_gram709_right : Option (Grid 12) := box27686_28_gram709_rightRows.map Grid.ofRows
private theorem box27686_28_gram709_right_eq : splitChild? row27686Orientation.signs box27686_28_gram709_run0 0 0 3 7 (-20210692644388) true = box27686_28_gram709_right := by decide +kernel

private def box27686_28_gram710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram709_left.bind (run row27686Orientation.signs 14 0x7653635260527632503152736352637153714031327075a343717031))).map Grid.toRows)
private def box27686_28_gram710_run0 : Option (Grid 12) := box27686_28_gram710_run0Rows.map Grid.ofRows
private theorem box27686_28_gram710_run0_eq : (box27686_28_gram709_left.bind (run row27686Orientation.signs 14 0x7653635260527632503152736352637153714031327075a343717031)) = box27686_28_gram710_run0 := by decide +kernel

private theorem box27686_28_gram710_run : box27686_28_gram709_left.bind (run row27686Orientation.signs 14 0x7653635260527632503152736352637153714031327075a343717031) = box27686_28_gram710_run0 :=
  box27686_28_gram710_run0_eq

private def box27686_28_gram710_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram710_run0 0 0 1 7 (-90779292159762) false).map Grid.toRows)
private def box27686_28_gram710_left : Option (Grid 12) := box27686_28_gram710_leftRows.map Grid.ofRows
private theorem box27686_28_gram710_left_eq : splitChild? row27686Orientation.signs box27686_28_gram710_run0 0 0 1 7 (-90779292159762) false = box27686_28_gram710_left := by decide +kernel

private def box27686_28_gram710_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram710_run0 0 0 1 7 (-90779292159762) true).map Grid.toRows)
private def box27686_28_gram710_right : Option (Grid 12) := box27686_28_gram710_rightRows.map Grid.ofRows
private theorem box27686_28_gram710_right_eq : splitChild? row27686Orientation.signs box27686_28_gram710_run0 0 0 1 7 (-90779292159762) true = box27686_28_gram710_right := by decide +kernel

private def box27686_28_gram711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram710_left.bind (run row27686Orientation.signs 32 0x926592a3a953956296529621529661a596a392a39573a27352732173a6536352957153713270a94097409140961061a5a67575a35273a073a653914390436072635275a1a471a37163715371437197317031))).map Grid.toRows)
private def box27686_28_gram711_run0 : Option (Grid 12) := box27686_28_gram711_run0Rows.map Grid.ofRows
private theorem box27686_28_gram711_run0_eq : (box27686_28_gram710_left.bind (run row27686Orientation.signs 32 0x926592a3a953956296529621529661a596a392a39573a27352732173a6536352957153713270a94097409140961061a5a67575a35273a073a653914390436072635275a1a471a37163715371437197317031)) = box27686_28_gram711_run0 := by decide +kernel

private def box27686_28_gram711_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram711_run0.bind (run row27686Orientation.signs 9 0x926592a3a953956296529621529661a596a3))).map Grid.toRows)
private def box27686_28_gram711_run32 : Option (Grid 12) := box27686_28_gram711_run32Rows.map Grid.ofRows
private theorem box27686_28_gram711_run32_eq : (box27686_28_gram711_run0.bind (run row27686Orientation.signs 9 0x926592a3a953956296529621529661a596a3)) = box27686_28_gram711_run32 := by decide +kernel

private theorem box27686_28_gram711_run : box27686_28_gram710_left.bind (run row27686Orientation.signs 41 0x926592a3a953956296529621529661a596a392a39573a27352732173a6536352957153713270a94097409140961061a5a67575a35273a073a653914390436072635275a1a471a37163715371437197317031) = box27686_28_gram711_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x926592a3a953956296529621529661a596a392a39573a27352732173a6536352957153713270a94097409140961061a5a67575a35273a073a653914390436072635275a1a471a37163715371437197317031 box27686_28_gram711_run0_eq (box27686_28_gram711_run32_eq)

def box27686_28_gram711 : Tree 12 := .close 41 0x926592a3a953956296529621529661a596a392a39573a27352732173a6536352957153713270a94097409140961061a5a67575a35273a073a653914390436072635275a1a471a37163715371437197317031
private theorem box27686_28_gram711_checked : box27686_28_gram711.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram710_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram711_run (by decide +kernel)

private def box27686_28_gram712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram710_right.bind (run row27686Orientation.signs 29 0x926595629652529696a392a39573a273527363523270a9409740961061a5a6755273a073a6539143904375a1a471a37163715371437197317031))).map Grid.toRows)
private def box27686_28_gram712_run0 : Option (Grid 12) := box27686_28_gram712_run0Rows.map Grid.ofRows
private theorem box27686_28_gram712_run0_eq : (box27686_28_gram710_right.bind (run row27686Orientation.signs 29 0x926595629652529696a392a39573a273527363523270a9409740961061a5a6755273a073a6539143904375a1a471a37163715371437197317031)) = box27686_28_gram712_run0 := by decide +kernel

private theorem box27686_28_gram712_run : box27686_28_gram710_right.bind (run row27686Orientation.signs 29 0x926595629652529696a392a39573a273527363523270a9409740961061a5a6755273a073a6539143904375a1a471a37163715371437197317031) = box27686_28_gram712_run0 :=
  box27686_28_gram712_run0_eq

def box27686_28_gram712 : Tree 12 := .close 29 0x926595629652529696a392a39573a273527363523270a9409740961061a5a6755273a073a6539143904375a1a471a37163715371437197317031
private theorem box27686_28_gram712_checked : box27686_28_gram712.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram710_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram712_run (by decide +kernel)

def box27686_28_gram710 : Tree 12 := .split 14 0x7653635260527632503152736352637153714031327075a343717031 1 7 (-90779292159762) box27686_28_gram711 box27686_28_gram712
private theorem box27686_28_gram710_checked : box27686_28_gram710.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram709_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram710_run box27686_28_gram710_left_eq box27686_28_gram710_right_eq box27686_28_gram711_checked box27686_28_gram712_checked

private def box27686_28_gram713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram709_right.bind (run row27686Orientation.signs 15 0x60527632a940984052736352327084935273a0738073a371703132709840))).map Grid.toRows)
private def box27686_28_gram713_run0 : Option (Grid 12) := box27686_28_gram713_run0Rows.map Grid.ofRows
private theorem box27686_28_gram713_run0_eq : (box27686_28_gram709_right.bind (run row27686Orientation.signs 15 0x60527632a940984052736352327084935273a0738073a371703132709840)) = box27686_28_gram713_run0 := by decide +kernel

private theorem box27686_28_gram713_run : box27686_28_gram709_right.bind (run row27686Orientation.signs 15 0x60527632a940984052736352327084935273a0738073a371703132709840) = box27686_28_gram713_run0 :=
  box27686_28_gram713_run0_eq

private def box27686_28_gram713_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram713_run0 0 0 1 7 (-90779292159762) false).map Grid.toRows)
private def box27686_28_gram713_left : Option (Grid 12) := box27686_28_gram713_leftRows.map Grid.ofRows
private theorem box27686_28_gram713_left_eq : splitChild? row27686Orientation.signs box27686_28_gram713_run0 0 0 1 7 (-90779292159762) false = box27686_28_gram713_left := by decide +kernel

private def box27686_28_gram713_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram713_run0 0 0 1 7 (-90779292159762) true).map Grid.toRows)
private def box27686_28_gram713_right : Option (Grid 12) := box27686_28_gram713_rightRows.map Grid.ofRows
private theorem box27686_28_gram713_right_eq : splitChild? row27686Orientation.signs box27686_28_gram713_run0 0 0 1 7 (-90779292159762) true = box27686_28_gram713_right := by decide +kernel

private def box27686_28_gram714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram713_left.bind (run row27686Orientation.signs 32 0x9265957492a3a953975395629652529696a392a39573a2735273a65363525471537196703270a9409740a67597a375a390a3a9835273a073765375a1a471a371637153717031))).map Grid.toRows)
private def box27686_28_gram714_run0 : Option (Grid 12) := box27686_28_gram714_run0Rows.map Grid.ofRows
private theorem box27686_28_gram714_run0_eq : (box27686_28_gram713_left.bind (run row27686Orientation.signs 32 0x9265957492a3a953975395629652529696a392a39573a2735273a65363525471537196703270a9409740a67597a375a390a3a9835273a073765375a1a471a371637153717031)) = box27686_28_gram714_run0 := by decide +kernel

private def box27686_28_gram714_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram714_run0.bind (run row27686Orientation.signs 3 0x9265957492a3))).map Grid.toRows)
private def box27686_28_gram714_run32 : Option (Grid 12) := box27686_28_gram714_run32Rows.map Grid.ofRows
private theorem box27686_28_gram714_run32_eq : (box27686_28_gram714_run0.bind (run row27686Orientation.signs 3 0x9265957492a3)) = box27686_28_gram714_run32 := by decide +kernel

private theorem box27686_28_gram714_run : box27686_28_gram713_left.bind (run row27686Orientation.signs 35 0x9265957492a3a953975395629652529696a392a39573a2735273a65363525471537196703270a9409740a67597a375a390a3a9835273a073765375a1a471a371637153717031) = box27686_28_gram714_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x9265957492a3a953975395629652529696a392a39573a2735273a65363525471537196703270a9409740a67597a375a390a3a9835273a073765375a1a471a371637153717031 box27686_28_gram714_run0_eq (box27686_28_gram714_run32_eq)

def box27686_28_gram714 : Tree 12 := .close 35 0x9265957492a3a953975395629652529696a392a39573a2735273a65363525471537196703270a9409740a67597a375a390a3a9835273a073765375a1a471a371637153717031
private theorem box27686_28_gram714_checked : box27686_28_gram714.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram713_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram714_run (by decide +kernel)

private def box27686_28_gram715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram713_right.bind (run row27686Orientation.signs 32 0x54939562965296b8529692a3987396739573769295626352763296218621a9409740961086b961a592a390a39873a2738273527381732173a65363526052967154715371974140313270a940974061a597a387a35273a073a65376539143635275a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_28_gram715_run0 : Option (Grid 12) := box27686_28_gram715_run0Rows.map Grid.ofRows
private theorem box27686_28_gram715_run0_eq : (box27686_28_gram713_right.bind (run row27686Orientation.signs 32 0x54939562965296b8529692a3987396739573769295626352763296218621a9409740961086b961a592a390a39873a2738273527381732173a65363526052967154715371974140313270a940974061a597a387a35273a073a65376539143635275a1a471a3716371537143717031)) = box27686_28_gram715_run0 := by decide +kernel

private def box27686_28_gram715_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram715_run0.bind (run row27686Orientation.signs 23 0x54939562965296b8529692a3987396739573769295626352763296218621a9409740961086b961a592a390a39873))).map Grid.toRows)
private def box27686_28_gram715_run32 : Option (Grid 12) := box27686_28_gram715_run32Rows.map Grid.ofRows
private theorem box27686_28_gram715_run32_eq : (box27686_28_gram715_run0.bind (run row27686Orientation.signs 23 0x54939562965296b8529692a3987396739573769295626352763296218621a9409740961086b961a592a390a39873)) = box27686_28_gram715_run32 := by decide +kernel

private theorem box27686_28_gram715_run : box27686_28_gram713_right.bind (run row27686Orientation.signs 55 0x54939562965296b8529692a3987396739573769295626352763296218621a9409740961086b961a592a390a39873a2738273527381732173a65363526052967154715371974140313270a940974061a597a387a35273a073a65376539143635275a1a471a3716371537143717031) = box27686_28_gram715_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x54939562965296b8529692a3987396739573769295626352763296218621a9409740961086b961a592a390a39873a2738273527381732173a65363526052967154715371974140313270a940974061a597a387a35273a073a65376539143635275a1a471a3716371537143717031 box27686_28_gram715_run0_eq (box27686_28_gram715_run32_eq)

def box27686_28_gram715 : Tree 12 := .close 55 0x54939562965296b8529692a3987396739573769295626352763296218621a9409740961086b961a592a390a39873a2738273527381732173a65363526052967154715371974140313270a940974061a597a387a35273a073a65376539143635275a1a471a3716371537143717031
private theorem box27686_28_gram715_checked : box27686_28_gram715.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram713_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram715_run (by decide +kernel)

def box27686_28_gram713 : Tree 12 := .split 15 0x60527632a940984052736352327084935273a0738073a371703132709840 1 7 (-90779292159762) box27686_28_gram714 box27686_28_gram715
private theorem box27686_28_gram713_checked : box27686_28_gram713.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram709_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram713_run box27686_28_gram713_left_eq box27686_28_gram713_right_eq box27686_28_gram714_checked box27686_28_gram715_checked

def box27686_28_gram709 : Tree 12 := .split 6 0x632060525273507375a1a471 3 7 (-20210692644388) box27686_28_gram710 box27686_28_gram713
private theorem box27686_28_gram709_checked : box27686_28_gram709.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram701_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram709_run box27686_28_gram709_left_eq box27686_28_gram709_right_eq box27686_28_gram710_checked box27686_28_gram713_checked

def box27686_28_gram701 : Tree 12 := .split 13 0x849380738471983184314031327087a39143a371537143717031 1 10 (129970111187522) box27686_28_gram702 box27686_28_gram709
theorem box27686_28_gram701_checked : box27686_28_gram701.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram700_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram701_run box27686_28_gram701_left_eq box27686_28_gram701_right_eq box27686_28_gram702_checked box27686_28_gram709_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
