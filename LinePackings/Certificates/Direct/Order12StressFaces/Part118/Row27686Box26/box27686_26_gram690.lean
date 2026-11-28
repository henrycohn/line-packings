module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

/-! # Gram checks for row 27686 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_26_gram690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram640_right.bind (run row27686Orientation.signs 3 0x75a1a471a931))).map Grid.toRows)
private def box27686_26_gram690_run0 : Option (Grid 12) := box27686_26_gram690_run0Rows.map Grid.ofRows
private theorem box27686_26_gram690_run0_eq : (box27686_26_gram640_right.bind (run row27686Orientation.signs 3 0x75a1a471a931)) = box27686_26_gram690_run0 := by decide +kernel

private theorem box27686_26_gram690_run : box27686_26_gram640_right.bind (run row27686Orientation.signs 3 0x75a1a471a931) = box27686_26_gram690_run0 :=
  box27686_26_gram690_run0_eq

private def box27686_26_gram690_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram690_run0 0 0 3 7 (-15268202445207) false).map Grid.toRows)
private def box27686_26_gram690_left : Option (Grid 12) := box27686_26_gram690_leftRows.map Grid.ofRows
private theorem box27686_26_gram690_left_eq : splitChild? row27686Orientation.signs box27686_26_gram690_run0 0 0 3 7 (-15268202445207) false = box27686_26_gram690_left := by decide +kernel

private def box27686_26_gram690_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram690_run0 0 0 3 7 (-15268202445207) true).map Grid.toRows)
private def box27686_26_gram690_right : Option (Grid 12) := box27686_26_gram690_rightRows.map Grid.ofRows
private theorem box27686_26_gram690_right_eq : splitChild? row27686Orientation.signs box27686_26_gram690_run0 0 0 3 7 (-15268202445207) true = box27686_26_gram690_right := by decide +kernel

private def box27686_26_gram691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram690_left.bind (run row27686Orientation.signs 13 0xa94075a39853954354715371a03140313270a073a37143717031))).map Grid.toRows)
private def box27686_26_gram691_run0 : Option (Grid 12) := box27686_26_gram691_run0Rows.map Grid.ofRows
private theorem box27686_26_gram691_run0_eq : (box27686_26_gram690_left.bind (run row27686Orientation.signs 13 0xa94075a39853954354715371a03140313270a073a37143717031)) = box27686_26_gram691_run0 := by decide +kernel

private theorem box27686_26_gram691_run : box27686_26_gram690_left.bind (run row27686Orientation.signs 13 0xa94075a39853954354715371a03140313270a073a37143717031) = box27686_26_gram691_run0 :=
  box27686_26_gram691_run0_eq

private def box27686_26_gram691_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram691_run0 0 0 1 7 (-84273847033509) false).map Grid.toRows)
private def box27686_26_gram691_left : Option (Grid 12) := box27686_26_gram691_leftRows.map Grid.ofRows
private theorem box27686_26_gram691_left_eq : splitChild? row27686Orientation.signs box27686_26_gram691_run0 0 0 1 7 (-84273847033509) false = box27686_26_gram691_left := by decide +kernel

private def box27686_26_gram691_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram691_run0 0 0 1 7 (-84273847033509) true).map Grid.toRows)
private def box27686_26_gram691_right : Option (Grid 12) := box27686_26_gram691_rightRows.map Grid.ofRows
private theorem box27686_26_gram691_right_eq : splitChild? row27686Orientation.signs box27686_26_gram691_run0 0 0 1 7 (-84273847033509) true = box27686_26_gram691_right := by decide +kernel

private def box27686_26_gram692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram691_left.bind (run row27686Orientation.signs 32 0x32a0a94098409740632090a380a38493a2735273605284719741a031503140313270a9409840914087a390a380a384935273a173a0739143a471a371537143717031))).map Grid.toRows)
private def box27686_26_gram692_run0 : Option (Grid 12) := box27686_26_gram692_run0Rows.map Grid.ofRows
private theorem box27686_26_gram692_run0_eq : (box27686_26_gram691_left.bind (run row27686Orientation.signs 32 0x32a0a94098409740632090a380a38493a2735273605284719741a031503140313270a9409840914087a390a380a384935273a173a0739143a471a371537143717031)) = box27686_26_gram692_run0 := by decide +kernel

private def box27686_26_gram692_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram692_run0.bind (run row27686Orientation.signs 1 0x32a0))).map Grid.toRows)
private def box27686_26_gram692_run32 : Option (Grid 12) := box27686_26_gram692_run32Rows.map Grid.ofRows
private theorem box27686_26_gram692_run32_eq : (box27686_26_gram692_run0.bind (run row27686Orientation.signs 1 0x32a0)) = box27686_26_gram692_run32 := by decide +kernel

private theorem box27686_26_gram692_run : box27686_26_gram691_left.bind (run row27686Orientation.signs 33 0x32a0a94098409740632090a380a38493a2735273605284719741a031503140313270a9409840914087a390a380a384935273a173a0739143a471a371537143717031) = box27686_26_gram692_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x32a0a94098409740632090a380a38493a2735273605284719741a031503140313270a9409840914087a390a380a384935273a173a0739143a471a371537143717031 box27686_26_gram692_run0_eq (box27686_26_gram692_run32_eq)

private def box27686_26_gram692_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram692_run32 0 0 1 10 (151104408747794) false).map Grid.toRows)
private def box27686_26_gram692_left : Option (Grid 12) := box27686_26_gram692_leftRows.map Grid.ofRows
private theorem box27686_26_gram692_left_eq : splitChild? row27686Orientation.signs box27686_26_gram692_run32 0 0 1 10 (151104408747794) false = box27686_26_gram692_left := by decide +kernel

private def box27686_26_gram692_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram692_run32 0 0 1 10 (151104408747794) true).map Grid.toRows)
private def box27686_26_gram692_right : Option (Grid 12) := box27686_26_gram692_rightRows.map Grid.ofRows
private theorem box27686_26_gram692_right_eq : splitChild? row27686Orientation.signs box27686_26_gram692_run32 0 0 1 10 (151104408747794) true = box27686_26_gram692_right := by decide +kernel

private def box27686_26_gram693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram692_left.bind (run row27686Orientation.signs 24 0x9610a6756052763261a5a653635232a0a273527332a0a94090a3a27332a0a940a273547132a090a387a175a1a471a031))).map Grid.toRows)
private def box27686_26_gram693_run0 : Option (Grid 12) := box27686_26_gram693_run0Rows.map Grid.ofRows
private theorem box27686_26_gram693_run0_eq : (box27686_26_gram692_left.bind (run row27686Orientation.signs 24 0x9610a6756052763261a5a653635232a0a273527332a0a94090a3a27332a0a940a273547132a090a387a175a1a471a031)) = box27686_26_gram693_run0 := by decide +kernel

private theorem box27686_26_gram693_run : box27686_26_gram692_left.bind (run row27686Orientation.signs 24 0x9610a6756052763261a5a653635232a0a273527332a0a94090a3a27332a0a940a273547132a090a387a175a1a471a031) = box27686_26_gram693_run0 :=
  box27686_26_gram693_run0_eq

private def box27686_26_gram693_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram693_run0 0 0 3 7 (-21164083243294) false).map Grid.toRows)
private def box27686_26_gram693_left : Option (Grid 12) := box27686_26_gram693_leftRows.map Grid.ofRows
private theorem box27686_26_gram693_left_eq : splitChild? row27686Orientation.signs box27686_26_gram693_run0 0 0 3 7 (-21164083243294) false = box27686_26_gram693_left := by decide +kernel

private def box27686_26_gram693_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram693_run0 0 0 3 7 (-21164083243294) true).map Grid.toRows)
private def box27686_26_gram693_right : Option (Grid 12) := box27686_26_gram693_rightRows.map Grid.ofRows
private theorem box27686_26_gram693_right_eq : splitChild? row27686Orientation.signs box27686_26_gram693_run0 0 0 3 7 (-21164083243294) true = box27686_26_gram693_right := by decide +kernel

private def box27686_26_gram694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram693_left.bind (run row27686Orientation.signs 32 0x63a996b863b8b39898b6a675987396737692635276329731862132a0a9409740914086b961a596a392a390a39873a2738273527381732173a653635263715371a031403132a0a94087a375a3a0737632a37143717031))).map Grid.toRows)
private def box27686_26_gram694_run0 : Option (Grid 12) := box27686_26_gram694_run0Rows.map Grid.ofRows
private theorem box27686_26_gram694_run0_eq : (box27686_26_gram693_left.bind (run row27686Orientation.signs 32 0x63a996b863b8b39898b6a675987396737692635276329731862132a0a9409740914086b961a596a392a390a39873a2738273527381732173a653635263715371a031403132a0a94087a375a3a0737632a37143717031)) = box27686_26_gram694_run0 := by decide +kernel

private def box27686_26_gram694_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram694_run0.bind (run row27686Orientation.signs 11 0x63a996b863b8b39898b6a67598739673769263527632))).map Grid.toRows)
private def box27686_26_gram694_run32 : Option (Grid 12) := box27686_26_gram694_run32Rows.map Grid.ofRows
private theorem box27686_26_gram694_run32_eq : (box27686_26_gram694_run0.bind (run row27686Orientation.signs 11 0x63a996b863b8b39898b6a67598739673769263527632)) = box27686_26_gram694_run32 := by decide +kernel

private theorem box27686_26_gram694_run : box27686_26_gram693_left.bind (run row27686Orientation.signs 43 0x63a996b863b8b39898b6a675987396737692635276329731862132a0a9409740914086b961a596a392a390a39873a2738273527381732173a653635263715371a031403132a0a94087a375a3a0737632a37143717031) = box27686_26_gram694_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x63a996b863b8b39898b6a675987396737692635276329731862132a0a9409740914086b961a596a392a390a39873a2738273527381732173a653635263715371a031403132a0a94087a375a3a0737632a37143717031 box27686_26_gram694_run0_eq (box27686_26_gram694_run32_eq)

def box27686_26_gram694 : Tree 12 := .close 43 0x63a996b863b8b39898b6a675987396737692635276329731862132a0a9409740914086b961a596a392a390a39873a2738273527381732173a653635263715371a031403132a0a94087a375a3a0737632a37143717031
private theorem box27686_26_gram694_checked : box27686_26_gram694.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram693_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram694_run (by decide +kernel)

private def box27686_26_gram695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram693_right.bind (run row27686Orientation.signs 32 0x54939562961060a996b898b661a5a67596a392a390a3a2735273a6536352605276326371862132a0a94086b996b861a5a67596a390a39873a2738273527381732173a6536352763287a1a031862132a0a940974086b987a396a390a39873a2738273527381732173a0735073a37163717031))).map Grid.toRows)
private def box27686_26_gram695_run0 : Option (Grid 12) := box27686_26_gram695_run0Rows.map Grid.ofRows
private theorem box27686_26_gram695_run0_eq : (box27686_26_gram693_right.bind (run row27686Orientation.signs 32 0x54939562961060a996b898b661a5a67596a392a390a3a2735273a6536352605276326371862132a0a94086b996b861a5a67596a390a39873a2738273527381732173a6536352763287a1a031862132a0a940974086b987a396a390a39873a2738273527381732173a0735073a37163717031)) = box27686_26_gram695_run0 := by decide +kernel

private def box27686_26_gram695_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram695_run0.bind (run row27686Orientation.signs 25 0x54939562961060a996b898b661a5a67596a392a390a3a2735273a6536352605276326371862132a0a94086b996b861a5a675))).map Grid.toRows)
private def box27686_26_gram695_run32 : Option (Grid 12) := box27686_26_gram695_run32Rows.map Grid.ofRows
private theorem box27686_26_gram695_run32_eq : (box27686_26_gram695_run0.bind (run row27686Orientation.signs 25 0x54939562961060a996b898b661a5a67596a392a390a3a2735273a6536352605276326371862132a0a94086b996b861a5a675)) = box27686_26_gram695_run32 := by decide +kernel

private theorem box27686_26_gram695_run : box27686_26_gram693_right.bind (run row27686Orientation.signs 57 0x54939562961060a996b898b661a5a67596a392a390a3a2735273a6536352605276326371862132a0a94086b996b861a5a67596a390a39873a2738273527381732173a6536352763287a1a031862132a0a940974086b987a396a390a39873a2738273527381732173a0735073a37163717031) = box27686_26_gram695_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x54939562961060a996b898b661a5a67596a392a390a3a2735273a6536352605276326371862132a0a94086b996b861a5a67596a390a39873a2738273527381732173a6536352763287a1a031862132a0a940974086b987a396a390a39873a2738273527381732173a0735073a37163717031 box27686_26_gram695_run0_eq (box27686_26_gram695_run32_eq)

def box27686_26_gram695 : Tree 12 := .close 57 0x54939562961060a996b898b661a5a67596a392a390a3a2735273a6536352605276326371862132a0a94086b996b861a5a67596a390a39873a2738273527381732173a6536352763287a1a031862132a0a940974086b987a396a390a39873a2738273527381732173a0735073a37163717031
private theorem box27686_26_gram695_checked : box27686_26_gram695.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram693_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram695_run (by decide +kernel)

def box27686_26_gram693 : Tree 12 := .split 24 0x9610a6756052763261a5a653635232a0a273527332a0a94090a3a27332a0a940a273547132a090a387a175a1a471a031 3 7 (-21164083243294) box27686_26_gram694 box27686_26_gram695
private theorem box27686_26_gram693_checked : box27686_26_gram693.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram692_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram693_run box27686_26_gram693_left_eq box27686_26_gram693_right_eq box27686_26_gram694_checked box27686_26_gram695_checked

private def box27686_26_gram696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram692_right.bind (run row27686Orientation.signs 29 0x529696a35273a65395439562635275a15471a37163715371437196a092a032a0a940a67571a390a3a2735273a173605275a173a1a471a371a031))).map Grid.toRows)
private def box27686_26_gram696_run0 : Option (Grid 12) := box27686_26_gram696_run0Rows.map Grid.ofRows
private theorem box27686_26_gram696_run0_eq : (box27686_26_gram692_right.bind (run row27686Orientation.signs 29 0x529696a35273a65395439562635275a15471a37163715371437196a092a032a0a940a67571a390a3a2735273a173605275a173a1a471a371a031)) = box27686_26_gram696_run0 := by decide +kernel

private theorem box27686_26_gram696_run : box27686_26_gram692_right.bind (run row27686Orientation.signs 29 0x529696a35273a65395439562635275a15471a37163715371437196a092a032a0a940a67571a390a3a2735273a173605275a173a1a471a371a031) = box27686_26_gram696_run0 :=
  box27686_26_gram696_run0_eq

def box27686_26_gram696 : Tree 12 := .close 29 0x529696a35273a65395439562635275a15471a37163715371437196a092a032a0a940a67571a390a3a2735273a173605275a173a1a471a371a031
private theorem box27686_26_gram696_checked : box27686_26_gram696.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram692_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram696_run (by decide +kernel)

def box27686_26_gram692 : Tree 12 := .split 33 0x32a0a94098409740632090a380a38493a2735273605284719741a031503140313270a9409840914087a390a380a384935273a173a0739143a471a371537143717031 1 10 (151104408747794) box27686_26_gram693 box27686_26_gram696
private theorem box27686_26_gram692_checked : box27686_26_gram692.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram691_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram692_run box27686_26_gram692_left_eq box27686_26_gram692_right_eq box27686_26_gram693_checked box27686_26_gram696_checked

private def box27686_26_gram697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram691_right.bind (run row27686Orientation.signs 32 0x529696a5957492a3a693a953975395629652635292a0a9409540961061a5a67592a390a3a2735273a6536352605232a0a2735273a4715471a0315031403132a0a9406320321075a390a350a3a273a1732173a0739143a471a371537143717031))).map Grid.toRows)
private def box27686_26_gram697_run0 : Option (Grid 12) := box27686_26_gram697_run0Rows.map Grid.ofRows
private theorem box27686_26_gram697_run0_eq : (box27686_26_gram691_right.bind (run row27686Orientation.signs 32 0x529696a5957492a3a693a953975395629652635292a0a9409540961061a5a67592a390a3a2735273a6536352605232a0a2735273a4715471a0315031403132a0a9406320321075a390a350a3a273a1732173a0739143a471a371537143717031)) = box27686_26_gram697_run0 := by decide +kernel

private def box27686_26_gram697_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram697_run0.bind (run row27686Orientation.signs 16 0x529696a5957492a3a693a953975395629652635292a0a9409540961061a5a675))).map Grid.toRows)
private def box27686_26_gram697_run32 : Option (Grid 12) := box27686_26_gram697_run32Rows.map Grid.ofRows
private theorem box27686_26_gram697_run32_eq : (box27686_26_gram697_run0.bind (run row27686Orientation.signs 16 0x529696a5957492a3a693a953975395629652635292a0a9409540961061a5a675)) = box27686_26_gram697_run32 := by decide +kernel

private theorem box27686_26_gram697_run : box27686_26_gram691_right.bind (run row27686Orientation.signs 48 0x529696a5957492a3a693a953975395629652635292a0a9409540961061a5a67592a390a3a2735273a6536352605232a0a2735273a4715471a0315031403132a0a9406320321075a390a350a3a273a1732173a0739143a471a371537143717031) = box27686_26_gram697_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x529696a5957492a3a693a953975395629652635292a0a9409540961061a5a67592a390a3a2735273a6536352605232a0a2735273a4715471a0315031403132a0a9406320321075a390a350a3a273a1732173a0739143a471a371537143717031 box27686_26_gram697_run0_eq (box27686_26_gram697_run32_eq)

def box27686_26_gram697 : Tree 12 := .close 48 0x529696a5957492a3a693a953975395629652635292a0a9409540961061a5a67592a390a3a2735273a6536352605232a0a2735273a4715471a0315031403132a0a9406320321075a390a350a3a273a1732173a0739143a471a371537143717031
private theorem box27686_26_gram697_checked : box27686_26_gram697.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram691_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram697_run (by decide +kernel)

def box27686_26_gram691 : Tree 12 := .split 13 0xa94075a39853954354715371a03140313270a073a37143717031 1 7 (-84273847033509) box27686_26_gram692 box27686_26_gram697
private theorem box27686_26_gram691_checked : box27686_26_gram691.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram690_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram691_run box27686_26_gram691_left_eq box27686_26_gram691_right_eq box27686_26_gram692_checked box27686_26_gram697_checked

private theorem box27686_26_gram698_run : box27686_26_gram690_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram690_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram690_right

private def box27686_26_gram698_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram690_right 0 0 1 7 (-84273847033509) false).map Grid.toRows)
private def box27686_26_gram698_left : Option (Grid 12) := box27686_26_gram698_leftRows.map Grid.ofRows
private theorem box27686_26_gram698_left_eq : splitChild? row27686Orientation.signs box27686_26_gram690_right 0 0 1 7 (-84273847033509) false = box27686_26_gram698_left := by decide +kernel

private def box27686_26_gram698_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram690_right 0 0 1 7 (-84273847033509) true).map Grid.toRows)
private def box27686_26_gram698_right : Option (Grid 12) := box27686_26_gram698_rightRows.map Grid.ofRows
private theorem box27686_26_gram698_right_eq : splitChild? row27686Orientation.signs box27686_26_gram690_right 0 0 1 7 (-84273847033509) true = box27686_26_gram698_right := by decide +kernel

private def box27686_26_gram699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram698_left.bind (run row27686Orientation.signs 14 0x632060525273503140313270a073985395435471a371537143717031))).map Grid.toRows)
private def box27686_26_gram699_run0 : Option (Grid 12) := box27686_26_gram699_run0Rows.map Grid.ofRows
private theorem box27686_26_gram699_run0_eq : (box27686_26_gram698_left.bind (run row27686Orientation.signs 14 0x632060525273503140313270a073985395435471a371537143717031)) = box27686_26_gram699_run0 := by decide +kernel

private theorem box27686_26_gram699_run : box27686_26_gram698_left.bind (run row27686Orientation.signs 14 0x632060525273503140313270a073985395435471a371537143717031) = box27686_26_gram699_run0 :=
  box27686_26_gram699_run0_eq

private def box27686_26_gram699_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram699_run0 0 0 1 10 (151863933498162) false).map Grid.toRows)
private def box27686_26_gram699_left : Option (Grid 12) := box27686_26_gram699_leftRows.map Grid.ofRows
private theorem box27686_26_gram699_left_eq : splitChild? row27686Orientation.signs box27686_26_gram699_run0 0 0 1 10 (151863933498162) false = box27686_26_gram699_left := by decide +kernel

private def box27686_26_gram699_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram699_run0 0 0 1 10 (151863933498162) true).map Grid.toRows)
private def box27686_26_gram699_right : Option (Grid 12) := box27686_26_gram699_rightRows.map Grid.ofRows
private theorem box27686_26_gram699_right_eq : splitChild? row27686Orientation.signs box27686_26_gram699_run0 0 0 1 10 (151863933498162) true = box27686_26_gram699_right := by decide +kernel

private def box27686_26_gram700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram699_left.bind (run row27686Orientation.signs 9 0xa9409840847187a380a3849387a175a1a471))).map Grid.toRows)
private def box27686_26_gram700_run0 : Option (Grid 12) := box27686_26_gram700_run0Rows.map Grid.ofRows
private theorem box27686_26_gram700_run0_eq : (box27686_26_gram699_left.bind (run row27686Orientation.signs 9 0xa9409840847187a380a3849387a175a1a471)) = box27686_26_gram700_run0 := by decide +kernel

private theorem box27686_26_gram700_run : box27686_26_gram699_left.bind (run row27686Orientation.signs 9 0xa9409840847187a380a3849387a175a1a471) = box27686_26_gram700_run0 :=
  box27686_26_gram700_run0_eq

private def box27686_26_gram700_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram700_run0 0 0 3 7 (-9372321647120) false).map Grid.toRows)
private def box27686_26_gram700_left : Option (Grid 12) := box27686_26_gram700_leftRows.map Grid.ofRows
private theorem box27686_26_gram700_left_eq : splitChild? row27686Orientation.signs box27686_26_gram700_run0 0 0 3 7 (-9372321647120) false = box27686_26_gram700_left := by decide +kernel

private def box27686_26_gram700_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram700_run0 0 0 3 7 (-9372321647120) true).map Grid.toRows)
private def box27686_26_gram700_right : Option (Grid 12) := box27686_26_gram700_rightRows.map Grid.ofRows
private theorem box27686_26_gram700_right_eq : splitChild? row27686Orientation.signs box27686_26_gram700_run0 0 0 3 7 (-9372321647120) true = box27686_26_gram700_right := by decide +kernel

private def box27686_26_gram701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram700_left.bind (run row27686Orientation.signs 32 0xa675763287a132a0a940961061a590a39873a273827352738173a6536352605287a132a0a940974090a3a27352738173a051503140313270a940984097a387a375a38493a073807350739143a371537143717031))).map Grid.toRows)
private def box27686_26_gram701_run0 : Option (Grid 12) := box27686_26_gram701_run0Rows.map Grid.ofRows
private theorem box27686_26_gram701_run0_eq : (box27686_26_gram700_left.bind (run row27686Orientation.signs 32 0xa675763287a132a0a940961061a590a39873a273827352738173a6536352605287a132a0a940974090a3a27352738173a051503140313270a940984097a387a375a38493a073807350739143a371537143717031)) = box27686_26_gram701_run0 := by decide +kernel

private def box27686_26_gram701_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram701_run0.bind (run row27686Orientation.signs 10 0xa675763287a132a0a940961061a590a39873a273))).map Grid.toRows)
private def box27686_26_gram701_run32 : Option (Grid 12) := box27686_26_gram701_run32Rows.map Grid.ofRows
private theorem box27686_26_gram701_run32_eq : (box27686_26_gram701_run0.bind (run row27686Orientation.signs 10 0xa675763287a132a0a940961061a590a39873a273)) = box27686_26_gram701_run32 := by decide +kernel

private theorem box27686_26_gram701_run : box27686_26_gram700_left.bind (run row27686Orientation.signs 42 0xa675763287a132a0a940961061a590a39873a273827352738173a6536352605287a132a0a940974090a3a27352738173a051503140313270a940984097a387a375a38493a073807350739143a371537143717031) = box27686_26_gram701_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0xa675763287a132a0a940961061a590a39873a273827352738173a6536352605287a132a0a940974090a3a27352738173a051503140313270a940984097a387a375a38493a073807350739143a371537143717031 box27686_26_gram701_run0_eq (box27686_26_gram701_run32_eq)

private def box27686_26_gram701_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram701_run32 0 0 1 7 (-89933002526627) false).map Grid.toRows)
private def box27686_26_gram701_left : Option (Grid 12) := box27686_26_gram701_leftRows.map Grid.ofRows
private theorem box27686_26_gram701_left_eq : splitChild? row27686Orientation.signs box27686_26_gram701_run32 0 0 1 7 (-89933002526627) false = box27686_26_gram701_left := by decide +kernel

private def box27686_26_gram701_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram701_run32 0 0 1 7 (-89933002526627) true).map Grid.toRows)
private def box27686_26_gram701_right : Option (Grid 12) := box27686_26_gram701_rightRows.map Grid.ofRows
private theorem box27686_26_gram701_right_eq : splitChild? row27686Orientation.signs box27686_26_gram701_run32 0 0 1 7 (-89933002526627) true = box27686_26_gram701_right := by decide +kernel

private def box27686_26_gram702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram701_left.bind (run row27686Orientation.signs 32 0x63a996b898b6a67575a3987396737692635276325371862192a03270a940974086b961a587a396a375a390a3a273527381732173a073a653635275a1a471a371637153717031))).map Grid.toRows)
private def box27686_26_gram702_run0 : Option (Grid 12) := box27686_26_gram702_run0Rows.map Grid.ofRows
private theorem box27686_26_gram702_run0_eq : (box27686_26_gram701_left.bind (run row27686Orientation.signs 32 0x63a996b898b6a67575a3987396737692635276325371862192a03270a940974086b961a587a396a375a390a3a273527381732173a073a653635275a1a471a371637153717031)) = box27686_26_gram702_run0 := by decide +kernel

private def box27686_26_gram702_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram702_run0.bind (run row27686Orientation.signs 3 0x63a996b898b6))).map Grid.toRows)
private def box27686_26_gram702_run32 : Option (Grid 12) := box27686_26_gram702_run32Rows.map Grid.ofRows
private theorem box27686_26_gram702_run32_eq : (box27686_26_gram702_run0.bind (run row27686Orientation.signs 3 0x63a996b898b6)) = box27686_26_gram702_run32 := by decide +kernel

private theorem box27686_26_gram702_run : box27686_26_gram701_left.bind (run row27686Orientation.signs 35 0x63a996b898b6a67575a3987396737692635276325371862192a03270a940974086b961a587a396a375a390a3a273527381732173a073a653635275a1a471a371637153717031) = box27686_26_gram702_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x63a996b898b6a67575a3987396737692635276325371862192a03270a940974086b961a587a396a375a390a3a273527381732173a073a653635275a1a471a371637153717031 box27686_26_gram702_run0_eq (box27686_26_gram702_run32_eq)

def box27686_26_gram702 : Tree 12 := .close 35 0x63a996b898b6a67575a3987396737692635276325371862192a03270a940974086b961a587a396a375a390a3a273527381732173a073a653635275a1a471a371637153717031
private theorem box27686_26_gram702_checked : box27686_26_gram702.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram701_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram702_run (by decide +kernel)

private def box27686_26_gram703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram701_right.bind (run row27686Orientation.signs 23 0x529696a592a3a6935273954363523270a940954096105273a0735073914375a1a4715471a3716371537143717031))).map Grid.toRows)
private def box27686_26_gram703_run0 : Option (Grid 12) := box27686_26_gram703_run0Rows.map Grid.ofRows
private theorem box27686_26_gram703_run0_eq : (box27686_26_gram701_right.bind (run row27686Orientation.signs 23 0x529696a592a3a6935273954363523270a940954096105273a0735073914375a1a4715471a3716371537143717031)) = box27686_26_gram703_run0 := by decide +kernel

private theorem box27686_26_gram703_run : box27686_26_gram701_right.bind (run row27686Orientation.signs 23 0x529696a592a3a6935273954363523270a940954096105273a0735073914375a1a4715471a3716371537143717031) = box27686_26_gram703_run0 :=
  box27686_26_gram703_run0_eq

def box27686_26_gram703 : Tree 12 := .close 23 0x529696a592a3a6935273954363523270a940954096105273a0735073914375a1a4715471a3716371537143717031
private theorem box27686_26_gram703_checked : box27686_26_gram703.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram701_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram703_run (by decide +kernel)

def box27686_26_gram701 : Tree 12 := .split 42 0xa675763287a132a0a940961061a590a39873a273827352738173a6536352605287a132a0a940974090a3a27352738173a051503140313270a940984097a387a375a38493a073807350739143a371537143717031 1 7 (-89933002526627) box27686_26_gram702 box27686_26_gram703
private theorem box27686_26_gram701_checked : box27686_26_gram701.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram700_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram701_run box27686_26_gram701_left_eq box27686_26_gram701_right_eq box27686_26_gram702_checked box27686_26_gram703_checked

private def box27686_26_gram704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram700_right.bind (run row27686Orientation.signs 8 0x6052527350734031327097a343717031))).map Grid.toRows)
private def box27686_26_gram704_run0 : Option (Grid 12) := box27686_26_gram704_run0Rows.map Grid.ofRows
private theorem box27686_26_gram704_run0_eq : (box27686_26_gram700_right.bind (run row27686Orientation.signs 8 0x6052527350734031327097a343717031)) = box27686_26_gram704_run0 := by decide +kernel

private theorem box27686_26_gram704_run : box27686_26_gram700_right.bind (run row27686Orientation.signs 8 0x6052527350734031327097a343717031) = box27686_26_gram704_run0 :=
  box27686_26_gram704_run0_eq

private def box27686_26_gram704_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram704_run0 0 0 1 7 (-89933002526627) false).map Grid.toRows)
private def box27686_26_gram704_left : Option (Grid 12) := box27686_26_gram704_leftRows.map Grid.ofRows
private theorem box27686_26_gram704_left_eq : splitChild? row27686Orientation.signs box27686_26_gram704_run0 0 0 1 7 (-89933002526627) false = box27686_26_gram704_left := by decide +kernel

private def box27686_26_gram704_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram704_run0 0 0 1 7 (-89933002526627) true).map Grid.toRows)
private def box27686_26_gram704_right : Option (Grid 12) := box27686_26_gram704_rightRows.map Grid.ofRows
private theorem box27686_26_gram704_right_eq : splitChild? row27686Orientation.signs box27686_26_gram704_run0 0 0 1 7 (-89933002526627) true = box27686_26_gram704_right := by decide +kernel

private def box27686_26_gram705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram704_left.bind (run row27686Orientation.signs 32 0x926592a3967395735273a9539753956263527632967153717621632192a0a9409740914061a592a390a3a2735273217376534031a6213270a94061a575a390a3a2732173a073a6539143635275a1a371537143717031))).map Grid.toRows)
private def box27686_26_gram705_run0 : Option (Grid 12) := box27686_26_gram705_run0Rows.map Grid.ofRows
private theorem box27686_26_gram705_run0_eq : (box27686_26_gram704_left.bind (run row27686Orientation.signs 32 0x926592a3967395735273a9539753956263527632967153717621632192a0a9409740914061a592a390a3a2735273217376534031a6213270a94061a575a390a3a2732173a073a6539143635275a1a371537143717031)) = box27686_26_gram705_run0 := by decide +kernel

private def box27686_26_gram705_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram705_run0.bind (run row27686Orientation.signs 11 0x926592a3967395735273a95397539562635276329671))).map Grid.toRows)
private def box27686_26_gram705_run32 : Option (Grid 12) := box27686_26_gram705_run32Rows.map Grid.ofRows
private theorem box27686_26_gram705_run32_eq : (box27686_26_gram705_run0.bind (run row27686Orientation.signs 11 0x926592a3967395735273a95397539562635276329671)) = box27686_26_gram705_run32 := by decide +kernel

private theorem box27686_26_gram705_run : box27686_26_gram704_left.bind (run row27686Orientation.signs 43 0x926592a3967395735273a9539753956263527632967153717621632192a0a9409740914061a592a390a3a2735273217376534031a6213270a94061a575a390a3a2732173a073a6539143635275a1a371537143717031) = box27686_26_gram705_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x926592a3967395735273a9539753956263527632967153717621632192a0a9409740914061a592a390a3a2735273217376534031a6213270a94061a575a390a3a2732173a073a6539143635275a1a371537143717031 box27686_26_gram705_run0_eq (box27686_26_gram705_run32_eq)

def box27686_26_gram705 : Tree 12 := .close 43 0x926592a3967395735273a9539753956263527632967153717621632192a0a9409740914061a592a390a3a2735273217376534031a6213270a94061a575a390a3a2732173a073a6539143635275a1a371537143717031
private theorem box27686_26_gram705_checked : box27686_26_gram705.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram704_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram705_run (by decide +kernel)

private def box27686_26_gram706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram704_right.bind (run row27686Orientation.signs 32 0x529696a592a3a6935273a65395439562635254715371a621962192a03270a940961061a575a390a3a27352732173a073a6539143635275a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_26_gram706_run0 : Option (Grid 12) := box27686_26_gram706_run0Rows.map Grid.ofRows
private theorem box27686_26_gram706_run0_eq : (box27686_26_gram704_right.bind (run row27686Orientation.signs 32 0x529696a592a3a6935273a65395439562635254715371a621962192a03270a940961061a575a390a3a27352732173a073a6539143635275a1a471a3716371537143717031)) = box27686_26_gram706_run0 := by decide +kernel

private def box27686_26_gram706_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram706_run0.bind (run row27686Orientation.signs 2 0x529696a5))).map Grid.toRows)
private def box27686_26_gram706_run32 : Option (Grid 12) := box27686_26_gram706_run32Rows.map Grid.ofRows
private theorem box27686_26_gram706_run32_eq : (box27686_26_gram706_run0.bind (run row27686Orientation.signs 2 0x529696a5)) = box27686_26_gram706_run32 := by decide +kernel

private theorem box27686_26_gram706_run : box27686_26_gram704_right.bind (run row27686Orientation.signs 34 0x529696a592a3a6935273a65395439562635254715371a621962192a03270a940961061a575a390a3a27352732173a073a6539143635275a1a471a3716371537143717031) = box27686_26_gram706_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x529696a592a3a6935273a65395439562635254715371a621962192a03270a940961061a575a390a3a27352732173a073a6539143635275a1a471a3716371537143717031 box27686_26_gram706_run0_eq (box27686_26_gram706_run32_eq)

def box27686_26_gram706 : Tree 12 := .close 34 0x529696a592a3a6935273a65395439562635254715371a621962192a03270a940961061a575a390a3a27352732173a073a6539143635275a1a471a3716371537143717031
private theorem box27686_26_gram706_checked : box27686_26_gram706.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram704_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram706_run (by decide +kernel)

def box27686_26_gram704 : Tree 12 := .split 8 0x6052527350734031327097a343717031 1 7 (-89933002526627) box27686_26_gram705 box27686_26_gram706
private theorem box27686_26_gram704_checked : box27686_26_gram704.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram700_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram704_run box27686_26_gram704_left_eq box27686_26_gram704_right_eq box27686_26_gram705_checked box27686_26_gram706_checked

def box27686_26_gram700 : Tree 12 := .split 9 0xa9409840847187a380a3849387a175a1a471 3 7 (-9372321647120) box27686_26_gram701 box27686_26_gram704
private theorem box27686_26_gram700_checked : box27686_26_gram700.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram699_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram700_run box27686_26_gram700_left_eq box27686_26_gram700_right_eq box27686_26_gram701_checked box27686_26_gram704_checked

private def box27686_26_gram707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram699_right.bind (run row27686Orientation.signs 32 0x5296957492a35273a95397539562965296a092a032a0954092a390a350a3a2735273956254715371a03196a092a032a0a940a67575a390a3a273527360525371a341a03132a0a940a2735273507375a1a471a371a031))).map Grid.toRows)
private def box27686_26_gram707_run0 : Option (Grid 12) := box27686_26_gram707_run0Rows.map Grid.ofRows
private theorem box27686_26_gram707_run0_eq : (box27686_26_gram699_right.bind (run row27686Orientation.signs 32 0x5296957492a35273a95397539562965296a092a032a0954092a390a350a3a2735273956254715371a03196a092a032a0a940a67575a390a3a273527360525371a341a03132a0a940a2735273507375a1a471a371a031)) = box27686_26_gram707_run0 := by decide +kernel

private def box27686_26_gram707_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram707_run0.bind (run row27686Orientation.signs 11 0x5296957492a35273a95397539562965296a092a032a0))).map Grid.toRows)
private def box27686_26_gram707_run32 : Option (Grid 12) := box27686_26_gram707_run32Rows.map Grid.ofRows
private theorem box27686_26_gram707_run32_eq : (box27686_26_gram707_run0.bind (run row27686Orientation.signs 11 0x5296957492a35273a95397539562965296a092a032a0)) = box27686_26_gram707_run32 := by decide +kernel

private theorem box27686_26_gram707_run : box27686_26_gram699_right.bind (run row27686Orientation.signs 43 0x5296957492a35273a95397539562965296a092a032a0954092a390a350a3a2735273956254715371a03196a092a032a0a940a67575a390a3a273527360525371a341a03132a0a940a2735273507375a1a471a371a031) = box27686_26_gram707_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x5296957492a35273a95397539562965296a092a032a0954092a390a350a3a2735273956254715371a03196a092a032a0a940a67575a390a3a273527360525371a341a03132a0a940a2735273507375a1a471a371a031 box27686_26_gram707_run0_eq (box27686_26_gram707_run32_eq)

def box27686_26_gram707 : Tree 12 := .close 43 0x5296957492a35273a95397539562965296a092a032a0954092a390a350a3a2735273956254715371a03196a092a032a0a940a67575a390a3a273527360525371a341a03132a0a940a2735273507375a1a471a371a031
private theorem box27686_26_gram707_checked : box27686_26_gram707.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram699_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram707_run (by decide +kernel)

def box27686_26_gram699 : Tree 12 := .split 14 0x632060525273503140313270a073985395435471a371537143717031 1 10 (151863933498162) box27686_26_gram700 box27686_26_gram707
private theorem box27686_26_gram699_checked : box27686_26_gram699.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram698_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram699_run box27686_26_gram699_left_eq box27686_26_gram699_right_eq box27686_26_gram700_checked box27686_26_gram707_checked

private def box27686_26_gram708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram698_right.bind (run row27686Orientation.signs 32 0x76326352605232a0a273527332a0a94090a3a27332a0a94090a3a27332a0a94090a3a2736372a47184715471a031503140313270a94084a787a375a3a173a073a471a371537143717031))).map Grid.toRows)
private def box27686_26_gram708_run0 : Option (Grid 12) := box27686_26_gram708_run0Rows.map Grid.ofRows
private theorem box27686_26_gram708_run0_eq : (box27686_26_gram698_right.bind (run row27686Orientation.signs 32 0x76326352605232a0a273527332a0a94090a3a27332a0a94090a3a27332a0a94090a3a2736372a47184715471a031503140313270a94084a787a375a3a173a073a471a371537143717031)) = box27686_26_gram708_run0 := by decide +kernel

private def box27686_26_gram708_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram708_run0.bind (run row27686Orientation.signs 5 0x76326352605232a0a273))).map Grid.toRows)
private def box27686_26_gram708_run32 : Option (Grid 12) := box27686_26_gram708_run32Rows.map Grid.ofRows
private theorem box27686_26_gram708_run32_eq : (box27686_26_gram708_run0.bind (run row27686Orientation.signs 5 0x76326352605232a0a273)) = box27686_26_gram708_run32 := by decide +kernel

private theorem box27686_26_gram708_run : box27686_26_gram698_right.bind (run row27686Orientation.signs 37 0x76326352605232a0a273527332a0a94090a3a27332a0a94090a3a27332a0a94090a3a2736372a47184715471a031503140313270a94084a787a375a3a173a073a471a371537143717031) = box27686_26_gram708_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x76326352605232a0a273527332a0a94090a3a27332a0a94090a3a27332a0a94090a3a2736372a47184715471a031503140313270a94084a787a375a3a173a073a471a371537143717031 box27686_26_gram708_run0_eq (box27686_26_gram708_run32_eq)

private def box27686_26_gram708_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram708_run32 0 0 1 10 (150224749194080) false).map Grid.toRows)
private def box27686_26_gram708_left : Option (Grid 12) := box27686_26_gram708_leftRows.map Grid.ofRows
private theorem box27686_26_gram708_left_eq : splitChild? row27686Orientation.signs box27686_26_gram708_run32 0 0 1 10 (150224749194080) false = box27686_26_gram708_left := by decide +kernel

private def box27686_26_gram708_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram708_run32 0 0 1 10 (150224749194080) true).map Grid.toRows)
private def box27686_26_gram708_right : Option (Grid 12) := box27686_26_gram708_rightRows.map Grid.ofRows
private theorem box27686_26_gram708_right_eq : splitChild? row27686Orientation.signs box27686_26_gram708_run32 0 0 1 10 (150224749194080) true = box27686_26_gram708_right := by decide +kernel

private def box27686_26_gram709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram708_left.bind (run row27686Orientation.signs 32 0x9265957497539562965296b898b695629652984086b996b898b684939562965286219840213086b998b661a592a384938073a653956296526352862132a0a94098409540213086b998b692a390a3a2738273527381732173956296528471862192a032a0a9409540213086b961a5a65395629652635287a1984092a390a38493a27382735273817321738073956232a0a9409840954096a392a390a38493a27352735073a653635287a184715471705196a092a032a0a9409840a67590a380a3527381738073507387a175a1a4716371a031))).map Grid.toRows)
private def box27686_26_gram709_run0 : Option (Grid 12) := box27686_26_gram709_run0Rows.map Grid.ofRows
private theorem box27686_26_gram709_run0_eq : (box27686_26_gram708_left.bind (run row27686Orientation.signs 32 0x9265957497539562965296b898b695629652984086b996b898b684939562965286219840213086b998b661a592a384938073a653956296526352862132a0a94098409540213086b998b692a390a3a2738273527381732173956296528471862192a032a0a9409540213086b961a5a65395629652635287a1984092a390a38493a27382735273817321738073956232a0a9409840954096a392a390a38493a27352735073a653635287a184715471705196a092a032a0a9409840a67590a380a3527381738073507387a175a1a4716371a031)) = box27686_26_gram709_run0 := by decide +kernel

private def box27686_26_gram709_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram709_run0.bind (run row27686Orientation.signs 32 0x9265957497539562965296b898b695629652984086b996b898b684939562965286219840213086b998b661a592a384938073a653956296526352862132a0a94098409540213086b998b692a390a3a2738273527381732173956296528471862192a032a0a9409540213086b961a5a65395629652635287a1984092a390a38493a27382735273817321738073956232a0a940))).map Grid.toRows)
private def box27686_26_gram709_run32 : Option (Grid 12) := box27686_26_gram709_run32Rows.map Grid.ofRows
private theorem box27686_26_gram709_run32_eq : (box27686_26_gram709_run0.bind (run row27686Orientation.signs 32 0x9265957497539562965296b898b695629652984086b996b898b684939562965286219840213086b998b661a592a384938073a653956296526352862132a0a94098409540213086b998b692a390a3a2738273527381732173956296528471862192a032a0a9409540213086b961a5a65395629652635287a1984092a390a38493a27382735273817321738073956232a0a940)) = box27686_26_gram709_run32 := by decide +kernel

private def box27686_26_gram709_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram709_run32.bind (run row27686Orientation.signs 32 0x9265957497539562965296b898b695629652984086b996b898b684939562965286219840213086b998b661a592a384938073a653956296526352862132a0a94098409540213086b998b692a390a3a2738273))).map Grid.toRows)
private def box27686_26_gram709_run64 : Option (Grid 12) := box27686_26_gram709_run64Rows.map Grid.ofRows
private theorem box27686_26_gram709_run64_eq : (box27686_26_gram709_run32.bind (run row27686Orientation.signs 32 0x9265957497539562965296b898b695629652984086b996b898b684939562965286219840213086b998b661a592a384938073a653956296526352862132a0a94098409540213086b998b692a390a3a2738273)) = box27686_26_gram709_run64 := by decide +kernel

private def box27686_26_gram709_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram709_run64.bind (run row27686Orientation.signs 9 0x9265957497539562965296b898b695629652))).map Grid.toRows)
private def box27686_26_gram709_run96 : Option (Grid 12) := box27686_26_gram709_run96Rows.map Grid.ofRows
private theorem box27686_26_gram709_run96_eq : (box27686_26_gram709_run64.bind (run row27686Orientation.signs 9 0x9265957497539562965296b898b695629652)) = box27686_26_gram709_run96 := by decide +kernel

private theorem box27686_26_gram709_run : box27686_26_gram708_left.bind (run row27686Orientation.signs 105 0x9265957497539562965296b898b695629652984086b996b898b684939562965286219840213086b998b661a592a384938073a653956296526352862132a0a94098409540213086b998b692a390a3a2738273527381732173956296528471862192a032a0a9409540213086b961a5a65395629652635287a1984092a390a38493a27382735273817321738073956232a0a9409840954096a392a390a38493a27352735073a653635287a184715471705196a092a032a0a9409840a67590a380a3527381738073507387a175a1a4716371a031) = box27686_26_gram709_run96 :=
  run_from_eq row27686Orientation.signs 32 73 0x9265957497539562965296b898b695629652984086b996b898b684939562965286219840213086b998b661a592a384938073a653956296526352862132a0a94098409540213086b998b692a390a3a2738273527381732173956296528471862192a032a0a9409540213086b961a5a65395629652635287a1984092a390a38493a27382735273817321738073956232a0a9409840954096a392a390a38493a27352735073a653635287a184715471705196a092a032a0a9409840a67590a380a3527381738073507387a175a1a4716371a031 box27686_26_gram709_run0_eq (run_from_eq row27686Orientation.signs 32 41 0x9265957497539562965296b898b695629652984086b996b898b684939562965286219840213086b998b661a592a384938073a653956296526352862132a0a94098409540213086b998b692a390a3a2738273527381732173956296528471862192a032a0a9409540213086b961a5a65395629652635287a1984092a390a38493a27382735273817321738073956232a0a940 box27686_26_gram709_run32_eq (run_from_eq row27686Orientation.signs 32 9 0x9265957497539562965296b898b695629652984086b996b898b684939562965286219840213086b998b661a592a384938073a653956296526352862132a0a94098409540213086b998b692a390a3a2738273 box27686_26_gram709_run64_eq (box27686_26_gram709_run96_eq)))

def box27686_26_gram709 : Tree 12 := .close 105 0x9265957497539562965296b898b695629652984086b996b898b684939562965286219840213086b998b661a592a384938073a653956296526352862132a0a94098409540213086b998b692a390a3a2738273527381732173956296528471862192a032a0a9409540213086b961a5a65395629652635287a1984092a390a38493a27382735273817321738073956232a0a9409840954096a392a390a38493a27352735073a653635287a184715471705196a092a032a0a9409840a67590a380a3527381738073507387a175a1a4716371a031
private theorem box27686_26_gram709_checked : box27686_26_gram709.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram708_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram709_run (by decide +kernel)

private def box27686_26_gram710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram708_right.bind (run row27686Orientation.signs 31 0x975475a3549397539562965275a154715371437196a092a0a9409540a675957497a375a371a390a350a3a2735273a173a07375a154a173a1a471a371a031))).map Grid.toRows)
private def box27686_26_gram710_run0 : Option (Grid 12) := box27686_26_gram710_run0Rows.map Grid.ofRows
private theorem box27686_26_gram710_run0_eq : (box27686_26_gram708_right.bind (run row27686Orientation.signs 31 0x975475a3549397539562965275a154715371437196a092a0a9409540a675957497a375a371a390a350a3a2735273a173a07375a154a173a1a471a371a031)) = box27686_26_gram710_run0 := by decide +kernel

private theorem box27686_26_gram710_run : box27686_26_gram708_right.bind (run row27686Orientation.signs 31 0x975475a3549397539562965275a154715371437196a092a0a9409540a675957497a375a371a390a350a3a2735273a173a07375a154a173a1a471a371a031) = box27686_26_gram710_run0 :=
  box27686_26_gram710_run0_eq

def box27686_26_gram710 : Tree 12 := .close 31 0x975475a3549397539562965275a154715371437196a092a0a9409540a675957497a375a371a390a350a3a2735273a173a07375a154a173a1a471a371a031
private theorem box27686_26_gram710_checked : box27686_26_gram710.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram708_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram710_run (by decide +kernel)

def box27686_26_gram708 : Tree 12 := .split 37 0x76326352605232a0a273527332a0a94090a3a27332a0a94090a3a27332a0a94090a3a2736372a47184715471a031503140313270a94084a787a375a3a173a073a471a371537143717031 1 10 (150224749194080) box27686_26_gram709 box27686_26_gram710
private theorem box27686_26_gram708_checked : box27686_26_gram708.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram698_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram708_run box27686_26_gram708_left_eq box27686_26_gram708_right_eq box27686_26_gram709_checked box27686_26_gram710_checked

def box27686_26_gram698 : Tree 12 := .split 0 0x0 1 7 (-84273847033509) box27686_26_gram699 box27686_26_gram708
private theorem box27686_26_gram698_checked : box27686_26_gram698.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram690_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram698_run box27686_26_gram698_left_eq box27686_26_gram698_right_eq box27686_26_gram699_checked box27686_26_gram708_checked

def box27686_26_gram690 : Tree 12 := .split 3 0x75a1a471a931 3 7 (-15268202445207) box27686_26_gram691 box27686_26_gram698
theorem box27686_26_gram690_checked : box27686_26_gram690.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram640_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram690_run box27686_26_gram690_left_eq box27686_26_gram690_right_eq box27686_26_gram691_checked box27686_26_gram698_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
