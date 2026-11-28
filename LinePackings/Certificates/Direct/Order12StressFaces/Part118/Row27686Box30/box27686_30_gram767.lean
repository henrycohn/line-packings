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
private def box27686_30_gram767_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram766_left.bind (run row27686Orientation.signs 10 0x8493403132709853954391435471537143717031))).map Grid.toRows)
private def box27686_30_gram767_run0 : Option (Grid 12) := box27686_30_gram767_run0Rows.map Grid.ofRows
private theorem box27686_30_gram767_run0_eq : (box27686_30_gram766_left.bind (run row27686Orientation.signs 10 0x8493403132709853954391435471537143717031)) = box27686_30_gram767_run0 := by decide +kernel

private theorem box27686_30_gram767_run : box27686_30_gram766_left.bind (run row27686Orientation.signs 10 0x8493403132709853954391435471537143717031) = box27686_30_gram767_run0 :=
  box27686_30_gram767_run0_eq

private def box27686_30_gram767_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram767_run0 0 0 1 10 (130499680364681) false).map Grid.toRows)
private def box27686_30_gram767_left : Option (Grid 12) := box27686_30_gram767_leftRows.map Grid.ofRows
private theorem box27686_30_gram767_left_eq : splitChild? row27686Orientation.signs box27686_30_gram767_run0 0 0 1 10 (130499680364681) false = box27686_30_gram767_left := by decide +kernel

private def box27686_30_gram767_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram767_run0 0 0 1 10 (130499680364681) true).map Grid.toRows)
private def box27686_30_gram767_right : Option (Grid 12) := box27686_30_gram767_rightRows.map Grid.ofRows
private theorem box27686_30_gram767_right_eq : splitChild? row27686Orientation.signs box27686_30_gram767_run0 0 0 1 10 (130499680364681) true = box27686_30_gram767_right := by decide +kernel

private def box27686_30_gram768_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram767_left.bind (run row27686Orientation.signs 15 0x632080736052847153715041a94087a35273a07387a175a154a1a471a371))).map Grid.toRows)
private def box27686_30_gram768_run0 : Option (Grid 12) := box27686_30_gram768_run0Rows.map Grid.ofRows
private theorem box27686_30_gram768_run0_eq : (box27686_30_gram767_left.bind (run row27686Orientation.signs 15 0x632080736052847153715041a94087a35273a07387a175a154a1a471a371)) = box27686_30_gram768_run0 := by decide +kernel

private theorem box27686_30_gram768_run : box27686_30_gram767_left.bind (run row27686Orientation.signs 15 0x632080736052847153715041a94087a35273a07387a175a154a1a471a371) = box27686_30_gram768_run0 :=
  box27686_30_gram768_run0_eq

private def box27686_30_gram768_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram768_run0 0 0 3 7 (-19252040791285) false).map Grid.toRows)
private def box27686_30_gram768_left : Option (Grid 12) := box27686_30_gram768_leftRows.map Grid.ofRows
private theorem box27686_30_gram768_left_eq : splitChild? row27686Orientation.signs box27686_30_gram768_run0 0 0 3 7 (-19252040791285) false = box27686_30_gram768_left := by decide +kernel

private def box27686_30_gram768_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram768_run0 0 0 3 7 (-19252040791285) true).map Grid.toRows)
private def box27686_30_gram768_right : Option (Grid 12) := box27686_30_gram768_rightRows.map Grid.ofRows
private theorem box27686_30_gram768_right_eq : splitChild? row27686Orientation.signs box27686_30_gram768_run0 0 0 3 7 (-19252040791285) true = box27686_30_gram768_right := by decide +kernel

private def box27686_30_gram769_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram768_left.bind (run row27686Orientation.signs 13 0x60529840849352738073847150313270984087a3a37153717031))).map Grid.toRows)
private def box27686_30_gram769_run0 : Option (Grid 12) := box27686_30_gram769_run0Rows.map Grid.ofRows
private theorem box27686_30_gram769_run0_eq : (box27686_30_gram768_left.bind (run row27686Orientation.signs 13 0x60529840849352738073847150313270984087a3a37153717031)) = box27686_30_gram769_run0 := by decide +kernel

private theorem box27686_30_gram769_run : box27686_30_gram768_left.bind (run row27686Orientation.signs 13 0x60529840849352738073847150313270984087a3a37153717031) = box27686_30_gram769_run0 :=
  box27686_30_gram769_run0_eq

private def box27686_30_gram769_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram769_run0 0 0 1 7 (-91626854615042) false).map Grid.toRows)
private def box27686_30_gram769_left : Option (Grid 12) := box27686_30_gram769_leftRows.map Grid.ofRows
private theorem box27686_30_gram769_left_eq : splitChild? row27686Orientation.signs box27686_30_gram769_run0 0 0 1 7 (-91626854615042) false = box27686_30_gram769_left := by decide +kernel

private def box27686_30_gram769_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram769_run0 0 0 1 7 (-91626854615042) true).map Grid.toRows)
private def box27686_30_gram769_right : Option (Grid 12) := box27686_30_gram769_rightRows.map Grid.ofRows
private theorem box27686_30_gram769_right_eq : splitChild? row27686Orientation.signs box27686_30_gram769_run0 0 0 1 7 (-91626854615042) true = box27686_30_gram769_right := by decide +kernel

private def box27686_30_gram770_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram769_left.bind (run row27686Orientation.signs 32 0x81626152826186b996b852969873967395738273527381732173769263527632862192a0967082703270974061a597a387a392a390a380a3a983a273827352732173a073a6537653635275a1a371637153717031))).map Grid.toRows)
private def box27686_30_gram770_run0 : Option (Grid 12) := box27686_30_gram770_run0Rows.map Grid.ofRows
private theorem box27686_30_gram770_run0_eq : (box27686_30_gram769_left.bind (run row27686Orientation.signs 32 0x81626152826186b996b852969873967395738273527381732173769263527632862192a0967082703270974061a597a387a392a390a380a3a983a273827352732173a073a6537653635275a1a371637153717031)) = box27686_30_gram770_run0 := by decide +kernel

private def box27686_30_gram770_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram770_run0.bind (run row27686Orientation.signs 10 0x81626152826186b996b852969873967395738273))).map Grid.toRows)
private def box27686_30_gram770_run32 : Option (Grid 12) := box27686_30_gram770_run32Rows.map Grid.ofRows
private theorem box27686_30_gram770_run32_eq : (box27686_30_gram770_run0.bind (run row27686Orientation.signs 10 0x81626152826186b996b852969873967395738273)) = box27686_30_gram770_run32 := by decide +kernel

private theorem box27686_30_gram770_run : box27686_30_gram769_left.bind (run row27686Orientation.signs 42 0x81626152826186b996b852969873967395738273527381732173769263527632862192a0967082703270974061a597a387a392a390a380a3a983a273827352732173a073a6537653635275a1a371637153717031) = box27686_30_gram770_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x81626152826186b996b852969873967395738273527381732173769263527632862192a0967082703270974061a597a387a392a390a380a3a983a273827352732173a073a6537653635275a1a371637153717031 box27686_30_gram770_run0_eq (box27686_30_gram770_run32_eq)

def box27686_30_gram770 : Tree 12 := .close 42 0x81626152826186b996b852969873967395738273527381732173769263527632862192a0967082703270974061a597a387a392a390a380a3a983a273827352732173a073a6537653635275a1a371637153717031
private theorem box27686_30_gram770_checked : box27686_30_gram770.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram769_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram770_run (by decide +kernel)

private def box27686_30_gram771_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram769_right.bind (run row27686Orientation.signs 32 0x95b6b5869683b5739573b79263528571874186216321974086b9b39861a5b79496a392a382a39873a2738273527381732173a6536352847153718741403196703270a9409740a67597a387a375a390a38493a9835273a0737653635275a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_30_gram771_run0 : Option (Grid 12) := box27686_30_gram771_run0Rows.map Grid.ofRows
private theorem box27686_30_gram771_run0_eq : (box27686_30_gram769_right.bind (run row27686Orientation.signs 32 0x95b6b5869683b5739573b79263528571874186216321974086b9b39861a5b79496a392a382a39873a2738273527381732173a6536352847153718741403196703270a9409740a67597a387a375a390a38493a9835273a0737653635275a1a471a3716371537143717031)) = box27686_30_gram771_run0 := by decide +kernel

private def box27686_30_gram771_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram771_run0.bind (run row27686Orientation.signs 21 0x95b6b5869683b5739573b79263528571874186216321974086b9b39861a5b79496a392a382a39873a273))).map Grid.toRows)
private def box27686_30_gram771_run32 : Option (Grid 12) := box27686_30_gram771_run32Rows.map Grid.ofRows
private theorem box27686_30_gram771_run32_eq : (box27686_30_gram771_run0.bind (run row27686Orientation.signs 21 0x95b6b5869683b5739573b79263528571874186216321974086b9b39861a5b79496a392a382a39873a273)) = box27686_30_gram771_run32 := by decide +kernel

private theorem box27686_30_gram771_run : box27686_30_gram769_right.bind (run row27686Orientation.signs 53 0x95b6b5869683b5739573b79263528571874186216321974086b9b39861a5b79496a392a382a39873a2738273527381732173a6536352847153718741403196703270a9409740a67597a387a375a390a38493a9835273a0737653635275a1a471a3716371537143717031) = box27686_30_gram771_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x95b6b5869683b5739573b79263528571874186216321974086b9b39861a5b79496a392a382a39873a2738273527381732173a6536352847153718741403196703270a9409740a67597a387a375a390a38493a9835273a0737653635275a1a471a3716371537143717031 box27686_30_gram771_run0_eq (box27686_30_gram771_run32_eq)

def box27686_30_gram771 : Tree 12 := .close 53 0x95b6b5869683b5739573b79263528571874186216321974086b9b39861a5b79496a392a382a39873a2738273527381732173a6536352847153718741403196703270a9409740a67597a387a375a390a38493a9835273a0737653635275a1a471a3716371537143717031
private theorem box27686_30_gram771_checked : box27686_30_gram771.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram769_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram771_run (by decide +kernel)

def box27686_30_gram769 : Tree 12 := .split 13 0x60529840849352738073847150313270984087a3a37153717031 1 7 (-91626854615042) box27686_30_gram770 box27686_30_gram771
private theorem box27686_30_gram769_checked : box27686_30_gram769.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram768_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram769_run box27686_30_gram769_left_eq box27686_30_gram769_right_eq box27686_30_gram770_checked box27686_30_gram771_checked

private def box27686_30_gram772_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram768_right.bind (run row27686Orientation.signs 29 0xa675763296a161a5a675a653635276328493a9839873527363523270a9409840974087a390a38493a9835273a0738073a3719731703132709840))).map Grid.toRows)
private def box27686_30_gram772_run0 : Option (Grid 12) := box27686_30_gram772_run0Rows.map Grid.ofRows
private theorem box27686_30_gram772_run0_eq : (box27686_30_gram768_right.bind (run row27686Orientation.signs 29 0xa675763296a161a5a675a653635276328493a9839873527363523270a9409840974087a390a38493a9835273a0738073a3719731703132709840)) = box27686_30_gram772_run0 := by decide +kernel

private theorem box27686_30_gram772_run : box27686_30_gram768_right.bind (run row27686Orientation.signs 29 0xa675763296a161a5a675a653635276328493a9839873527363523270a9409840974087a390a38493a9835273a0738073a3719731703132709840) = box27686_30_gram772_run0 :=
  box27686_30_gram772_run0_eq

private def box27686_30_gram772_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram772_run0 0 0 1 7 (-91626854615042) false).map Grid.toRows)
private def box27686_30_gram772_left : Option (Grid 12) := box27686_30_gram772_leftRows.map Grid.ofRows
private theorem box27686_30_gram772_left_eq : splitChild? row27686Orientation.signs box27686_30_gram772_run0 0 0 1 7 (-91626854615042) false = box27686_30_gram772_left := by decide +kernel

private def box27686_30_gram772_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram772_run0 0 0 1 7 (-91626854615042) true).map Grid.toRows)
private def box27686_30_gram772_right : Option (Grid 12) := box27686_30_gram772_rightRows.map Grid.ofRows
private theorem box27686_30_gram772_right_eq : splitChild? row27686Orientation.signs box27686_30_gram772_run0 0 0 1 7 (-91626854615042) true = box27686_30_gram772_right := by decide +kernel

private def box27686_30_gram773_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram772_left.bind (run row27686Orientation.signs 32 0x6190618086b960a996b8a685917498a3978398739673857380737692635260527632537187415031862192a082703270a940974086b961a597a387a396a392a390a380a38493a983a2738273527381732173a0738073a653635275a18571a471a37163715371437187417031))).map Grid.toRows)
private def box27686_30_gram773_run0 : Option (Grid 12) := box27686_30_gram773_run0Rows.map Grid.ofRows
private theorem box27686_30_gram773_run0_eq : (box27686_30_gram772_left.bind (run row27686Orientation.signs 32 0x6190618086b960a996b8a685917498a3978398739673857380737692635260527632537187415031862192a082703270a940974086b961a597a387a396a392a390a380a38493a983a2738273527381732173a0738073a653635275a18571a471a37163715371437187417031)) = box27686_30_gram773_run0 := by decide +kernel

private def box27686_30_gram773_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram773_run0.bind (run row27686Orientation.signs 22 0x6190618086b960a996b8a685917498a3978398739673857380737692635260527632537187415031862192a0))).map Grid.toRows)
private def box27686_30_gram773_run32 : Option (Grid 12) := box27686_30_gram773_run32Rows.map Grid.ofRows
private theorem box27686_30_gram773_run32_eq : (box27686_30_gram773_run0.bind (run row27686Orientation.signs 22 0x6190618086b960a996b8a685917498a3978398739673857380737692635260527632537187415031862192a0)) = box27686_30_gram773_run32 := by decide +kernel

private theorem box27686_30_gram773_run : box27686_30_gram772_left.bind (run row27686Orientation.signs 54 0x6190618086b960a996b8a685917498a3978398739673857380737692635260527632537187415031862192a082703270a940974086b961a597a387a396a392a390a380a38493a983a2738273527381732173a0738073a653635275a18571a471a37163715371437187417031) = box27686_30_gram773_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x6190618086b960a996b8a685917498a3978398739673857380737692635260527632537187415031862192a082703270a940974086b961a597a387a396a392a390a380a38493a983a2738273527381732173a0738073a653635275a18571a471a37163715371437187417031 box27686_30_gram773_run0_eq (box27686_30_gram773_run32_eq)

def box27686_30_gram773 : Tree 12 := .close 54 0x6190618086b960a996b8a685917498a3978398739673857380737692635260527632537187415031862192a082703270a940974086b961a597a387a396a392a390a380a38493a983a2738273527381732173a0738073a653635275a18571a471a37163715371437187417031
private theorem box27686_30_gram773_checked : box27686_30_gram773.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram772_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram773_run (by decide +kernel)

private def box27686_30_gram774_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram772_right.bind (run row27686Orientation.signs 32 0x21656182826186b996b861a596a382a39873a273527381732173a653635296a18741862182703270a940974061a5a67587a380a38493a9838273527381732173a0738073a653635287a175a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_30_gram774_run0 : Option (Grid 12) := box27686_30_gram774_run0Rows.map Grid.ofRows
private theorem box27686_30_gram774_run0_eq : (box27686_30_gram772_right.bind (run row27686Orientation.signs 32 0x21656182826186b996b861a596a382a39873a273527381732173a653635296a18741862182703270a940974061a5a67587a380a38493a9838273527381732173a0738073a653635287a175a1a471a3716371537143717031)) = box27686_30_gram774_run0 := by decide +kernel

private def box27686_30_gram774_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram774_run0.bind (run row27686Orientation.signs 12 0x21656182826186b996b861a596a382a39873a27352738173))).map Grid.toRows)
private def box27686_30_gram774_run32 : Option (Grid 12) := box27686_30_gram774_run32Rows.map Grid.ofRows
private theorem box27686_30_gram774_run32_eq : (box27686_30_gram774_run0.bind (run row27686Orientation.signs 12 0x21656182826186b996b861a596a382a39873a27352738173)) = box27686_30_gram774_run32 := by decide +kernel

private theorem box27686_30_gram774_run : box27686_30_gram772_right.bind (run row27686Orientation.signs 44 0x21656182826186b996b861a596a382a39873a273527381732173a653635296a18741862182703270a940974061a5a67587a380a38493a9838273527381732173a0738073a653635287a175a1a471a3716371537143717031) = box27686_30_gram774_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x21656182826186b996b861a596a382a39873a273527381732173a653635296a18741862182703270a940974061a5a67587a380a38493a9838273527381732173a0738073a653635287a175a1a471a3716371537143717031 box27686_30_gram774_run0_eq (box27686_30_gram774_run32_eq)

def box27686_30_gram774 : Tree 12 := .close 44 0x21656182826186b996b861a596a382a39873a273527381732173a653635296a18741862182703270a940974061a5a67587a380a38493a9838273527381732173a0738073a653635287a175a1a471a3716371537143717031
private theorem box27686_30_gram774_checked : box27686_30_gram774.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram772_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram774_run (by decide +kernel)

def box27686_30_gram772 : Tree 12 := .split 29 0xa675763296a161a5a675a653635276328493a9839873527363523270a9409840974087a390a38493a9835273a0738073a3719731703132709840 1 7 (-91626854615042) box27686_30_gram773 box27686_30_gram774
private theorem box27686_30_gram772_checked : box27686_30_gram772.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram768_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram772_run box27686_30_gram772_left_eq box27686_30_gram772_right_eq box27686_30_gram773_checked box27686_30_gram774_checked

def box27686_30_gram768 : Tree 12 := .split 15 0x632080736052847153715041a94087a35273a07387a175a154a1a471a371 3 7 (-19252040791285) box27686_30_gram769 box27686_30_gram772
private theorem box27686_30_gram768_checked : box27686_30_gram768.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram767_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram768_run box27686_30_gram768_left_eq box27686_30_gram768_right_eq box27686_30_gram769_checked box27686_30_gram772_checked

private def box27686_30_gram775_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram767_right.bind (run row27686Orientation.signs 9 0x632060528471504187a3527375a1a471a371))).map Grid.toRows)
private def box27686_30_gram775_run0 : Option (Grid 12) := box27686_30_gram775_run0Rows.map Grid.ofRows
private theorem box27686_30_gram775_run0_eq : (box27686_30_gram767_right.bind (run row27686Orientation.signs 9 0x632060528471504187a3527375a1a471a371)) = box27686_30_gram775_run0 := by decide +kernel

private theorem box27686_30_gram775_run : box27686_30_gram767_right.bind (run row27686Orientation.signs 9 0x632060528471504187a3527375a1a471a371) = box27686_30_gram775_run0 :=
  box27686_30_gram775_run0_eq

private def box27686_30_gram775_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram775_run0 0 0 3 7 (-19252040791285) false).map Grid.toRows)
private def box27686_30_gram775_left : Option (Grid 12) := box27686_30_gram775_leftRows.map Grid.ofRows
private theorem box27686_30_gram775_left_eq : splitChild? row27686Orientation.signs box27686_30_gram775_run0 0 0 3 7 (-19252040791285) false = box27686_30_gram775_left := by decide +kernel

private def box27686_30_gram775_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram775_run0 0 0 3 7 (-19252040791285) true).map Grid.toRows)
private def box27686_30_gram775_right : Option (Grid 12) := box27686_30_gram775_rightRows.map Grid.ofRows
private theorem box27686_30_gram775_right_eq : splitChild? row27686Orientation.signs box27686_30_gram775_run0 0 0 3 7 (-19252040791285) true = box27686_30_gram775_right := by decide +kernel

private def box27686_30_gram776_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram775_left.bind (run row27686Orientation.signs 19 0xa9407653763263716352605250319840527380735371a0414031327087a375a3a07343717031))).map Grid.toRows)
private def box27686_30_gram776_run0 : Option (Grid 12) := box27686_30_gram776_run0Rows.map Grid.ofRows
private theorem box27686_30_gram776_run0_eq : (box27686_30_gram775_left.bind (run row27686Orientation.signs 19 0xa9407653763263716352605250319840527380735371a0414031327087a375a3a07343717031)) = box27686_30_gram776_run0 := by decide +kernel

private theorem box27686_30_gram776_run : box27686_30_gram775_left.bind (run row27686Orientation.signs 19 0xa9407653763263716352605250319840527380735371a0414031327087a375a3a07343717031) = box27686_30_gram776_run0 :=
  box27686_30_gram776_run0_eq

private def box27686_30_gram776_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram776_run0 0 0 1 7 (-91626854615042) false).map Grid.toRows)
private def box27686_30_gram776_left : Option (Grid 12) := box27686_30_gram776_leftRows.map Grid.ofRows
private theorem box27686_30_gram776_left_eq : splitChild? row27686Orientation.signs box27686_30_gram776_run0 0 0 1 7 (-91626854615042) false = box27686_30_gram776_left := by decide +kernel

private def box27686_30_gram776_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram776_run0 0 0 1 7 (-91626854615042) true).map Grid.toRows)
private def box27686_30_gram776_right : Option (Grid 12) := box27686_30_gram776_rightRows.map Grid.ofRows
private theorem box27686_30_gram776_right_eq : splitChild? row27686Orientation.signs box27686_30_gram776_run0 0 0 1 7 (-91626854615042) true = box27686_30_gram776_right := by decide +kernel

private def box27686_30_gram777_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram776_left.bind (run row27686Orientation.signs 32 0x63b8b39898b696a586a5a693a6536352a94086b9529696a392a390a3987395738573a2735273a65363525371974140313270a94097409140961061a5a67587a390a35273a073a65391436072635275a1a471a37163715371437197317031))).map Grid.toRows)
private def box27686_30_gram777_run0 : Option (Grid 12) := box27686_30_gram777_run0Rows.map Grid.ofRows
private theorem box27686_30_gram777_run0_eq : (box27686_30_gram776_left.bind (run row27686Orientation.signs 32 0x63b8b39898b696a586a5a693a6536352a94086b9529696a392a390a3987395738573a2735273a65363525371974140313270a94097409140961061a5a67587a390a35273a073a65391436072635275a1a471a37163715371437197317031)) = box27686_30_gram777_run0 := by decide +kernel

private def box27686_30_gram777_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram777_run0.bind (run row27686Orientation.signs 15 0x63b8b39898b696a586a5a693a6536352a94086b9529696a392a390a39873))).map Grid.toRows)
private def box27686_30_gram777_run32 : Option (Grid 12) := box27686_30_gram777_run32Rows.map Grid.ofRows
private theorem box27686_30_gram777_run32_eq : (box27686_30_gram777_run0.bind (run row27686Orientation.signs 15 0x63b8b39898b696a586a5a693a6536352a94086b9529696a392a390a39873)) = box27686_30_gram777_run32 := by decide +kernel

private theorem box27686_30_gram777_run : box27686_30_gram776_left.bind (run row27686Orientation.signs 47 0x63b8b39898b696a586a5a693a6536352a94086b9529696a392a390a3987395738573a2735273a65363525371974140313270a94097409140961061a5a67587a390a35273a073a65391436072635275a1a471a37163715371437197317031) = box27686_30_gram777_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x63b8b39898b696a586a5a693a6536352a94086b9529696a392a390a3987395738573a2735273a65363525371974140313270a94097409140961061a5a67587a390a35273a073a65391436072635275a1a471a37163715371437197317031 box27686_30_gram777_run0_eq (box27686_30_gram777_run32_eq)

def box27686_30_gram777 : Tree 12 := .close 47 0x63b8b39898b696a586a5a693a6536352a94086b9529696a392a390a3987395738573a2735273a65363525371974140313270a94097409140961061a5a67587a390a35273a073a65391436072635275a1a471a37163715371437197317031
private theorem box27686_30_gram777_checked : box27686_30_gram777.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram776_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram777_run (by decide +kernel)

private def box27686_30_gram778_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram776_right.bind (run row27686Orientation.signs 32 0x926592a3a95395629652529696a392a39573a2735273a65363523270a94097409540961061a5a67590a35273a0735073a653914375a1a4715471a37163715371437197317031))).map Grid.toRows)
private def box27686_30_gram778_run0 : Option (Grid 12) := box27686_30_gram778_run0Rows.map Grid.ofRows
private theorem box27686_30_gram778_run0_eq : (box27686_30_gram776_right.bind (run row27686Orientation.signs 32 0x926592a3a95395629652529696a392a39573a2735273a65363523270a94097409540961061a5a67590a35273a0735073a653914375a1a4715471a37163715371437197317031)) = box27686_30_gram778_run0 := by decide +kernel

private def box27686_30_gram778_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram778_run0.bind (run row27686Orientation.signs 3 0x926592a3a953))).map Grid.toRows)
private def box27686_30_gram778_run32 : Option (Grid 12) := box27686_30_gram778_run32Rows.map Grid.ofRows
private theorem box27686_30_gram778_run32_eq : (box27686_30_gram778_run0.bind (run row27686Orientation.signs 3 0x926592a3a953)) = box27686_30_gram778_run32 := by decide +kernel

private theorem box27686_30_gram778_run : box27686_30_gram776_right.bind (run row27686Orientation.signs 35 0x926592a3a95395629652529696a392a39573a2735273a65363523270a94097409540961061a5a67590a35273a0735073a653914375a1a4715471a37163715371437197317031) = box27686_30_gram778_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x926592a3a95395629652529696a392a39573a2735273a65363523270a94097409540961061a5a67590a35273a0735073a653914375a1a4715471a37163715371437197317031 box27686_30_gram778_run0_eq (box27686_30_gram778_run32_eq)

def box27686_30_gram778 : Tree 12 := .close 35 0x926592a3a95395629652529696a392a39573a2735273a65363523270a94097409540961061a5a67590a35273a0735073a653914375a1a4715471a37163715371437197317031
private theorem box27686_30_gram778_checked : box27686_30_gram778.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram776_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram778_run (by decide +kernel)

def box27686_30_gram776 : Tree 12 := .split 19 0xa9407653763263716352605250319840527380735371a0414031327087a375a3a07343717031 1 7 (-91626854615042) box27686_30_gram777 box27686_30_gram778
private theorem box27686_30_gram776_checked : box27686_30_gram776.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram775_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram776_run box27686_30_gram776_left_eq box27686_30_gram776_right_eq box27686_30_gram777_checked box27686_30_gram778_checked

private def box27686_30_gram779_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram775_right.bind (run row27686Orientation.signs 14 0x7632984090a363526052a9408493527332709840a073807350737031))).map Grid.toRows)
private def box27686_30_gram779_run0 : Option (Grid 12) := box27686_30_gram779_run0Rows.map Grid.ofRows
private theorem box27686_30_gram779_run0_eq : (box27686_30_gram775_right.bind (run row27686Orientation.signs 14 0x7632984090a363526052a9408493527332709840a073807350737031)) = box27686_30_gram779_run0 := by decide +kernel

private theorem box27686_30_gram779_run : box27686_30_gram775_right.bind (run row27686Orientation.signs 14 0x7632984090a363526052a9408493527332709840a073807350737031) = box27686_30_gram779_run0 :=
  box27686_30_gram779_run0_eq

private def box27686_30_gram779_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram779_run0 0 0 1 7 (-91626854615042) false).map Grid.toRows)
private def box27686_30_gram779_left : Option (Grid 12) := box27686_30_gram779_leftRows.map Grid.ofRows
private theorem box27686_30_gram779_left_eq : splitChild? row27686Orientation.signs box27686_30_gram779_run0 0 0 1 7 (-91626854615042) false = box27686_30_gram779_left := by decide +kernel

private def box27686_30_gram779_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram779_run0 0 0 1 7 (-91626854615042) true).map Grid.toRows)
private def box27686_30_gram779_right : Option (Grid 12) := box27686_30_gram779_rightRows.map Grid.ofRows
private theorem box27686_30_gram779_right_eq : splitChild? row27686Orientation.signs box27686_30_gram779_run0 0 0 1 7 (-91626854615042) true = box27686_30_gram779_right := by decide +kernel

private def box27686_30_gram780_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram779_left.bind (run row27686Orientation.signs 32 0x604164906190645060a996b898b6a67598739673507376926352605286216321a940974086b961a596a375a392a39873a2738273527381732173a65363525471537187415031403196703270a940974064a5a67597a387a375a390a38493a9835273a0737653635275a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_30_gram780_run0 : Option (Grid 12) := box27686_30_gram780_run0Rows.map Grid.ofRows
private theorem box27686_30_gram780_run0_eq : (box27686_30_gram779_left.bind (run row27686Orientation.signs 32 0x604164906190645060a996b898b6a67598739673507376926352605286216321a940974086b961a596a375a392a39873a2738273527381732173a65363525471537187415031403196703270a940974064a5a67597a387a375a390a38493a9835273a0737653635275a1a471a3716371537143717031)) = box27686_30_gram780_run0 := by decide +kernel

private def box27686_30_gram780_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram780_run0.bind (run row27686Orientation.signs 27 0x604164906190645060a996b898b6a67598739673507376926352605286216321a940974086b961a596a375a392a39873a27382735273))).map Grid.toRows)
private def box27686_30_gram780_run32 : Option (Grid 12) := box27686_30_gram780_run32Rows.map Grid.ofRows
private theorem box27686_30_gram780_run32_eq : (box27686_30_gram780_run0.bind (run row27686Orientation.signs 27 0x604164906190645060a996b898b6a67598739673507376926352605286216321a940974086b961a596a375a392a39873a27382735273)) = box27686_30_gram780_run32 := by decide +kernel

private theorem box27686_30_gram780_run : box27686_30_gram779_left.bind (run row27686Orientation.signs 59 0x604164906190645060a996b898b6a67598739673507376926352605286216321a940974086b961a596a375a392a39873a2738273527381732173a65363525471537187415031403196703270a940974064a5a67597a387a375a390a38493a9835273a0737653635275a1a471a3716371537143717031) = box27686_30_gram780_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x604164906190645060a996b898b6a67598739673507376926352605286216321a940974086b961a596a375a392a39873a2738273527381732173a65363525471537187415031403196703270a940974064a5a67597a387a375a390a38493a9835273a0737653635275a1a471a3716371537143717031 box27686_30_gram780_run0_eq (box27686_30_gram780_run32_eq)

def box27686_30_gram780 : Tree 12 := .close 59 0x604164906190645060a996b898b6a67598739673507376926352605286216321a940974086b961a596a375a392a39873a2738273527381732173a65363525471537187415031403196703270a940974064a5a67597a387a375a390a38493a9835273a0737653635275a1a471a3716371537143717031
private theorem box27686_30_gram780_checked : box27686_30_gram780.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram779_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram780_run (by decide +kernel)

private def box27686_30_gram781_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram779_right.bind (run row27686Orientation.signs 32 0x9265957492a3a953975395629652529692a3967395737692956296216321a9409740961061a592a390a3a27352732173a6536352605240313270a9405273a0739143904375a1a4715471a3715371437197317031))).map Grid.toRows)
private def box27686_30_gram781_run0 : Option (Grid 12) := box27686_30_gram781_run0Rows.map Grid.ofRows
private theorem box27686_30_gram781_run0_eq : (box27686_30_gram779_right.bind (run row27686Orientation.signs 32 0x9265957492a3a953975395629652529692a3967395737692956296216321a9409740961061a592a390a3a27352732173a6536352605240313270a9405273a0739143904375a1a4715471a3715371437197317031)) = box27686_30_gram781_run0 := by decide +kernel

private def box27686_30_gram781_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram781_run0.bind (run row27686Orientation.signs 10 0x9265957492a3a953975395629652529692a39673))).map Grid.toRows)
private def box27686_30_gram781_run32 : Option (Grid 12) := box27686_30_gram781_run32Rows.map Grid.ofRows
private theorem box27686_30_gram781_run32_eq : (box27686_30_gram781_run0.bind (run row27686Orientation.signs 10 0x9265957492a3a953975395629652529692a39673)) = box27686_30_gram781_run32 := by decide +kernel

private theorem box27686_30_gram781_run : box27686_30_gram779_right.bind (run row27686Orientation.signs 42 0x9265957492a3a953975395629652529692a3967395737692956296216321a9409740961061a592a390a3a27352732173a6536352605240313270a9405273a0739143904375a1a4715471a3715371437197317031) = box27686_30_gram781_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x9265957492a3a953975395629652529692a3967395737692956296216321a9409740961061a592a390a3a27352732173a6536352605240313270a9405273a0739143904375a1a4715471a3715371437197317031 box27686_30_gram781_run0_eq (box27686_30_gram781_run32_eq)

def box27686_30_gram781 : Tree 12 := .close 42 0x9265957492a3a953975395629652529692a3967395737692956296216321a9409740961061a592a390a3a27352732173a6536352605240313270a9405273a0739143904375a1a4715471a3715371437197317031
private theorem box27686_30_gram781_checked : box27686_30_gram781.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram779_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram781_run (by decide +kernel)

def box27686_30_gram779 : Tree 12 := .split 14 0x7632984090a363526052a9408493527332709840a073807350737031 1 7 (-91626854615042) box27686_30_gram780 box27686_30_gram781
private theorem box27686_30_gram779_checked : box27686_30_gram779.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram775_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram779_run box27686_30_gram779_left_eq box27686_30_gram779_right_eq box27686_30_gram780_checked box27686_30_gram781_checked

def box27686_30_gram775 : Tree 12 := .split 9 0x632060528471504187a3527375a1a471a371 3 7 (-19252040791285) box27686_30_gram776 box27686_30_gram779
private theorem box27686_30_gram775_checked : box27686_30_gram775.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram767_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram775_run box27686_30_gram775_left_eq box27686_30_gram775_right_eq box27686_30_gram776_checked box27686_30_gram779_checked

def box27686_30_gram767 : Tree 12 := .split 10 0x8493403132709853954391435471537143717031 1 10 (130499680364681) box27686_30_gram768 box27686_30_gram775
theorem box27686_30_gram767_checked : box27686_30_gram767.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram766_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram767_run box27686_30_gram767_left_eq box27686_30_gram767_right_eq box27686_30_gram768_checked box27686_30_gram775_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
