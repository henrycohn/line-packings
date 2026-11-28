module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

/-! # Gram checks for row 27686 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_24_gram1622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1606_right.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_24_gram1622_run0 : Option (Grid 12) := box27686_24_gram1622_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1622_run0_eq : (box27686_24_gram1606_right.bind (run row27686Orientation.signs 1 0x9173)) = box27686_24_gram1622_run0 := by decide +kernel

private theorem box27686_24_gram1622_run : box27686_24_gram1606_right.bind (run row27686Orientation.signs 1 0x9173) = box27686_24_gram1622_run0 :=
  box27686_24_gram1622_run0_eq

private def box27686_24_gram1622_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1622_run0 0 0 1 7 (-83406183512807) false).map Grid.toRows)
private def box27686_24_gram1622_left : Option (Grid 12) := box27686_24_gram1622_leftRows.map Grid.ofRows
private theorem box27686_24_gram1622_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1622_run0 0 0 1 7 (-83406183512807) false = box27686_24_gram1622_left := by decide +kernel

private def box27686_24_gram1622_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1622_run0 0 0 1 7 (-83406183512807) true).map Grid.toRows)
private def box27686_24_gram1622_right : Option (Grid 12) := box27686_24_gram1622_rightRows.map Grid.ofRows
private theorem box27686_24_gram1622_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1622_run0 0 0 1 7 (-83406183512807) true = box27686_24_gram1622_right := by decide +kernel

private def box27686_24_gram1623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1622_left.bind (run row27686Orientation.signs 14 0x503192735371403132705073975375a1a47163714371327175317031))).map Grid.toRows)
private def box27686_24_gram1623_run0 : Option (Grid 12) := box27686_24_gram1623_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1623_run0_eq : (box27686_24_gram1622_left.bind (run row27686Orientation.signs 14 0x503192735371403132705073975375a1a47163714371327175317031)) = box27686_24_gram1623_run0 := by decide +kernel

private theorem box27686_24_gram1623_run : box27686_24_gram1622_left.bind (run row27686Orientation.signs 14 0x503192735371403132705073975375a1a47163714371327175317031) = box27686_24_gram1623_run0 :=
  box27686_24_gram1623_run0_eq

private def box27686_24_gram1623_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1623_run0 0 0 1 10 (151587809946824) false).map Grid.toRows)
private def box27686_24_gram1623_left : Option (Grid 12) := box27686_24_gram1623_leftRows.map Grid.ofRows
private theorem box27686_24_gram1623_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1623_run0 0 0 1 10 (151587809946824) false = box27686_24_gram1623_left := by decide +kernel

private def box27686_24_gram1623_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1623_run0 0 0 1 10 (151587809946824) true).map Grid.toRows)
private def box27686_24_gram1623_right : Option (Grid 12) := box27686_24_gram1623_rightRows.map Grid.ofRows
private theorem box27686_24_gram1623_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1623_run0 0 0 1 10 (151587809946824) true = box27686_24_gram1623_right := by decide +kernel

private def box27686_24_gram1624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1623_left.bind (run row27686Orientation.signs 17 0x984084a787a390a384937051a341a940984084a7a67587a3807375a1a471a051a341))).map Grid.toRows)
private def box27686_24_gram1624_run0 : Option (Grid 12) := box27686_24_gram1624_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1624_run0_eq : (box27686_24_gram1623_left.bind (run row27686Orientation.signs 17 0x984084a787a390a384937051a341a940984084a7a67587a3807375a1a471a051a341)) = box27686_24_gram1624_run0 := by decide +kernel

private theorem box27686_24_gram1624_run : box27686_24_gram1623_left.bind (run row27686Orientation.signs 17 0x984084a787a390a384937051a341a940984084a7a67587a3807375a1a471a051a341) = box27686_24_gram1624_run0 :=
  box27686_24_gram1624_run0_eq

private def box27686_24_gram1624_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1624_run0 0 0 3 7 (60637848726196) false).map Grid.toRows)
private def box27686_24_gram1624_left : Option (Grid 12) := box27686_24_gram1624_leftRows.map Grid.ofRows
private theorem box27686_24_gram1624_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1624_run0 0 0 3 7 (60637848726196) false = box27686_24_gram1624_left := by decide +kernel

private def box27686_24_gram1624_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1624_run0 0 0 3 7 (60637848726196) true).map Grid.toRows)
private def box27686_24_gram1624_right : Option (Grid 12) := box27686_24_gram1624_rightRows.map Grid.ofRows
private theorem box27686_24_gram1624_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1624_run0 0 0 3 7 (60637848726196) true = box27686_24_gram1624_right := by decide +kernel

private def box27686_24_gram1625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1624_left.bind (run row27686Orientation.signs 32 0x862186b996b898b661a59675987395739671a621862176219740954086b996b861a596a376928271a621862192a0a94086b982a761a596a390a38793819398738273a6536352a9409740914087a392a390a3a983a27352732173a0736372a3415431503140313270a940a073765391436372537143717031))).map Grid.toRows)
private def box27686_24_gram1625_run0 : Option (Grid 12) := box27686_24_gram1625_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1625_run0_eq : (box27686_24_gram1624_left.bind (run row27686Orientation.signs 32 0x862186b996b898b661a59675987395739671a621862176219740954086b996b861a596a376928271a621862192a0a94086b982a761a596a390a38793819398738273a6536352a9409740914087a392a390a3a983a27352732173a0736372a3415431503140313270a940a073765391436372537143717031)) = box27686_24_gram1625_run0 := by decide +kernel

private def box27686_24_gram1625_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1625_run0.bind (run row27686Orientation.signs 28 0x862186b996b898b661a59675987395739671a621862176219740954086b996b861a596a376928271a621862192a0a94086b982a761a596a3))).map Grid.toRows)
private def box27686_24_gram1625_run32 : Option (Grid 12) := box27686_24_gram1625_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1625_run32_eq : (box27686_24_gram1625_run0.bind (run row27686Orientation.signs 28 0x862186b996b898b661a59675987395739671a621862176219740954086b996b861a596a376928271a621862192a0a94086b982a761a596a3)) = box27686_24_gram1625_run32 := by decide +kernel

private theorem box27686_24_gram1625_run : box27686_24_gram1624_left.bind (run row27686Orientation.signs 60 0x862186b996b898b661a59675987395739671a621862176219740954086b996b861a596a376928271a621862192a0a94086b982a761a596a390a38793819398738273a6536352a9409740914087a392a390a3a983a27352732173a0736372a3415431503140313270a940a073765391436372537143717031) = box27686_24_gram1625_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x862186b996b898b661a59675987395739671a621862176219740954086b996b861a596a376928271a621862192a0a94086b982a761a596a390a38793819398738273a6536352a9409740914087a392a390a3a983a27352732173a0736372a3415431503140313270a940a073765391436372537143717031 box27686_24_gram1625_run0_eq (box27686_24_gram1625_run32_eq)

def box27686_24_gram1625 : Tree 12 := .close 60 0x862186b996b898b661a59675987395739671a621862176219740954086b996b861a596a376928271a621862192a0a94086b982a761a596a390a38793819398738273a6536352a9409740914087a392a390a3a983a27352732173a0736372a3415431503140313270a940a073765391436372537143717031
private theorem box27686_24_gram1625_checked : box27686_24_gram1625.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1624_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1625_run (by decide +kernel)

private def box27686_24_gram1626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1624_right.bind (run row27686Orientation.signs 32 0x529692a3a983a283a273a38296718261762186b996b898b661a5967598739573a6218621762182a09740954086b982a761a596a38793819398739073807376536352a621a940974061a587a390a3a983a27352732173a6536352a3415431503140313270a9405273a0739143637263715371437132717051753170313270))).map Grid.toRows)
private def box27686_24_gram1626_run0 : Option (Grid 12) := box27686_24_gram1626_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1626_run0_eq : (box27686_24_gram1624_right.bind (run row27686Orientation.signs 32 0x529692a3a983a283a273a38296718261762186b996b898b661a5967598739573a6218621762182a09740954086b982a761a596a38793819398739073807376536352a621a940974061a587a390a3a983a27352732173a6536352a3415431503140313270a9405273a0739143637263715371437132717051753170313270)) = box27686_24_gram1626_run0 := by decide +kernel

private def box27686_24_gram1626_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1626_run0.bind (run row27686Orientation.signs 31 0x529692a3a983a283a273a38296718261762186b996b898b661a5967598739573a6218621762182a09740954086b982a761a596a387938193987390738073))).map Grid.toRows)
private def box27686_24_gram1626_run32 : Option (Grid 12) := box27686_24_gram1626_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1626_run32_eq : (box27686_24_gram1626_run0.bind (run row27686Orientation.signs 31 0x529692a3a983a283a273a38296718261762186b996b898b661a5967598739573a6218621762182a09740954086b982a761a596a387938193987390738073)) = box27686_24_gram1626_run32 := by decide +kernel

private theorem box27686_24_gram1626_run : box27686_24_gram1624_right.bind (run row27686Orientation.signs 63 0x529692a3a983a283a273a38296718261762186b996b898b661a5967598739573a6218621762182a09740954086b982a761a596a38793819398739073807376536352a621a940974061a587a390a3a983a27352732173a6536352a3415431503140313270a9405273a0739143637263715371437132717051753170313270) = box27686_24_gram1626_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x529692a3a983a283a273a38296718261762186b996b898b661a5967598739573a6218621762182a09740954086b982a761a596a38793819398739073807376536352a621a940974061a587a390a3a983a27352732173a6536352a3415431503140313270a9405273a0739143637263715371437132717051753170313270 box27686_24_gram1626_run0_eq (box27686_24_gram1626_run32_eq)

def box27686_24_gram1626 : Tree 12 := .close 63 0x529692a3a983a283a273a38296718261762186b996b898b661a5967598739573a6218621762182a09740954086b982a761a596a38793819398739073807376536352a621a940974061a587a390a3a983a27352732173a6536352a3415431503140313270a9405273a0739143637263715371437132717051753170313270
private theorem box27686_24_gram1626_checked : box27686_24_gram1626.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1624_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1626_run (by decide +kernel)

def box27686_24_gram1624 : Tree 12 := .split 17 0x984084a787a390a384937051a341a940984084a7a67587a3807375a1a471a051a341 3 7 (60637848726196) box27686_24_gram1625 box27686_24_gram1626
private theorem box27686_24_gram1624_checked : box27686_24_gram1624.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1623_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1624_run box27686_24_gram1624_left_eq box27686_24_gram1624_right_eq box27686_24_gram1625_checked box27686_24_gram1626_checked

private def box27686_24_gram1627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1623_right.bind (run row27686Orientation.signs 32 0x986196318621632186b963b996b8b39898b661a5819386b996b898b6987396718261a62186217621974086b961a590a381939873a273827321739671a621762132a0a9409740914061a590a3a2732173a62132a0a94061a590a3a273217391434031a62132a0a94043a761a587a390a3a2732173a653635232a0a940a27352736372a0517051a3415031403132a043a790a3a273a07376a25371a34132a0a940984084a743a7a67587a380a3a273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_24_gram1627_run0 : Option (Grid 12) := box27686_24_gram1627_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1627_run0_eq : (box27686_24_gram1623_right.bind (run row27686Orientation.signs 32 0x986196318621632186b963b996b8b39898b661a5819386b996b898b6987396718261a62186217621974086b961a590a381939873a273827321739671a621762132a0a9409740914061a590a3a2732173a62132a0a94061a590a3a273217391434031a62132a0a94043a761a587a390a3a2732173a653635232a0a940a27352736372a0517051a3415031403132a043a790a3a273a07376a25371a34132a0a940984084a743a7a67587a380a3a273a07375a1a471a051a341)) = box27686_24_gram1627_run0 := by decide +kernel

private def box27686_24_gram1627_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1627_run0.bind (run row27686Orientation.signs 32 0x986196318621632186b963b996b8b39898b661a5819386b996b898b6987396718261a62186217621974086b961a590a381939873a273827321739671a621762132a0a9409740914061a590a3a2732173a62132a0a94061a590a3a273217391434031a62132a0a94043a761a587a390a3a2732173a6536352))).map Grid.toRows)
private def box27686_24_gram1627_run32 : Option (Grid 12) := box27686_24_gram1627_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1627_run32_eq : (box27686_24_gram1627_run0.bind (run row27686Orientation.signs 32 0x986196318621632186b963b996b8b39898b661a5819386b996b898b6987396718261a62186217621974086b961a590a381939873a273827321739671a621762132a0a9409740914061a590a3a2732173a62132a0a94061a590a3a273217391434031a62132a0a94043a761a587a390a3a2732173a6536352)) = box27686_24_gram1627_run32 := by decide +kernel

private def box27686_24_gram1627_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1627_run32.bind (run row27686Orientation.signs 28 0x986196318621632186b963b996b8b39898b661a5819386b996b898b6987396718261a62186217621974086b961a590a381939873a2738273))).map Grid.toRows)
private def box27686_24_gram1627_run64 : Option (Grid 12) := box27686_24_gram1627_run64Rows.map Grid.ofRows
private theorem box27686_24_gram1627_run64_eq : (box27686_24_gram1627_run32.bind (run row27686Orientation.signs 28 0x986196318621632186b963b996b8b39898b661a5819386b996b898b6987396718261a62186217621974086b961a590a381939873a2738273)) = box27686_24_gram1627_run64 := by decide +kernel

private theorem box27686_24_gram1627_run : box27686_24_gram1623_right.bind (run row27686Orientation.signs 92 0x986196318621632186b963b996b8b39898b661a5819386b996b898b6987396718261a62186217621974086b961a590a381939873a273827321739671a621762132a0a9409740914061a590a3a2732173a62132a0a94061a590a3a273217391434031a62132a0a94043a761a587a390a3a2732173a653635232a0a940a27352736372a0517051a3415031403132a043a790a3a273a07376a25371a34132a0a940984084a743a7a67587a380a3a273a07375a1a471a051a341) = box27686_24_gram1627_run64 :=
  run_from_eq row27686Orientation.signs 32 60 0x986196318621632186b963b996b8b39898b661a5819386b996b898b6987396718261a62186217621974086b961a590a381939873a273827321739671a621762132a0a9409740914061a590a3a2732173a62132a0a94061a590a3a273217391434031a62132a0a94043a761a587a390a3a2732173a653635232a0a940a27352736372a0517051a3415031403132a043a790a3a273a07376a25371a34132a0a940984084a743a7a67587a380a3a273a07375a1a471a051a341 box27686_24_gram1627_run0_eq (run_from_eq row27686Orientation.signs 32 28 0x986196318621632186b963b996b8b39898b661a5819386b996b898b6987396718261a62186217621974086b961a590a381939873a273827321739671a621762132a0a9409740914061a590a3a2732173a62132a0a94061a590a3a273217391434031a62132a0a94043a761a587a390a3a2732173a6536352 box27686_24_gram1627_run32_eq (box27686_24_gram1627_run64_eq))

def box27686_24_gram1627 : Tree 12 := .close 92 0x986196318621632186b963b996b8b39898b661a5819386b996b898b6987396718261a62186217621974086b961a590a381939873a273827321739671a621762132a0a9409740914061a590a3a2732173a62132a0a94061a590a3a273217391434031a62132a0a94043a761a587a390a3a2732173a653635232a0a940a27352736372a0517051a3415031403132a043a790a3a273a07376a25371a34132a0a940984084a743a7a67587a380a3a273a07375a1a471a051a341
private theorem box27686_24_gram1627_checked : box27686_24_gram1627.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1623_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1627_run (by decide +kernel)

def box27686_24_gram1623 : Tree 12 := .split 14 0x503192735371403132705073975375a1a47163714371327175317031 1 10 (151587809946824) box27686_24_gram1624 box27686_24_gram1627
private theorem box27686_24_gram1623_checked : box27686_24_gram1623.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1622_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1623_run box27686_24_gram1623_left_eq box27686_24_gram1623_right_eq box27686_24_gram1624_checked box27686_24_gram1627_checked

private def box27686_24_gram1628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1622_right.bind (run row27686Orientation.signs 7 0x3270507375a1a371637197417031))).map Grid.toRows)
private def box27686_24_gram1628_run0 : Option (Grid 12) := box27686_24_gram1628_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1628_run0_eq : (box27686_24_gram1622_right.bind (run row27686Orientation.signs 7 0x3270507375a1a371637197417031)) = box27686_24_gram1628_run0 := by decide +kernel

private theorem box27686_24_gram1628_run : box27686_24_gram1622_right.bind (run row27686Orientation.signs 7 0x3270507375a1a371637197417031) = box27686_24_gram1628_run0 :=
  box27686_24_gram1628_run0_eq

private def box27686_24_gram1628_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1628_run0 0 0 1 10 (151587809946824) false).map Grid.toRows)
private def box27686_24_gram1628_left : Option (Grid 12) := box27686_24_gram1628_leftRows.map Grid.ofRows
private theorem box27686_24_gram1628_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1628_run0 0 0 1 10 (151587809946824) false = box27686_24_gram1628_left := by decide +kernel

private def box27686_24_gram1628_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1628_run0 0 0 1 10 (151587809946824) true).map Grid.toRows)
private def box27686_24_gram1628_right : Option (Grid 12) := box27686_24_gram1628_rightRows.map Grid.ofRows
private theorem box27686_24_gram1628_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1628_run0 0 0 1 10 (151587809946824) true = box27686_24_gram1628_right := by decide +kernel

private def box27686_24_gram1629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1628_left.bind (run row27686Orientation.signs 6 0x76536372a05175a182a1a471))).map Grid.toRows)
private def box27686_24_gram1629_run0 : Option (Grid 12) := box27686_24_gram1629_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1629_run0_eq : (box27686_24_gram1628_left.bind (run row27686Orientation.signs 6 0x76536372a05175a182a1a471)) = box27686_24_gram1629_run0 := by decide +kernel

private theorem box27686_24_gram1629_run : box27686_24_gram1628_left.bind (run row27686Orientation.signs 6 0x76536372a05175a182a1a471) = box27686_24_gram1629_run0 :=
  box27686_24_gram1629_run0_eq

private def box27686_24_gram1629_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1629_run0 0 0 3 7 (60637848726196) false).map Grid.toRows)
private def box27686_24_gram1629_left : Option (Grid 12) := box27686_24_gram1629_leftRows.map Grid.ofRows
private theorem box27686_24_gram1629_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1629_run0 0 0 3 7 (60637848726196) false = box27686_24_gram1629_left := by decide +kernel

private def box27686_24_gram1629_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1629_run0 0 0 3 7 (60637848726196) true).map Grid.toRows)
private def box27686_24_gram1629_right : Option (Grid 12) := box27686_24_gram1629_rightRows.map Grid.ofRows
private theorem box27686_24_gram1629_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1629_run0 0 0 3 7 (60637848726196) true = box27686_24_gram1629_right := by decide +kernel

private def box27686_24_gram1630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1629_left.bind (run row27686Orientation.signs 32 0x96b898b696718621762186b961a581939873827391439671a621762143a761a5a62161a5a6219840974084a761a587a38493a27321738073a6537653914390436352a34140313270984084a743a787a3527380736372a371537170313270))).map Grid.toRows)
private def box27686_24_gram1630_run0 : Option (Grid 12) := box27686_24_gram1630_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1630_run0_eq : (box27686_24_gram1629_left.bind (run row27686Orientation.signs 32 0x96b898b696718621762186b961a581939873827391439671a621762143a761a5a62161a5a6219840974084a761a587a38493a27321738073a6537653914390436352a34140313270984084a743a787a3527380736372a371537170313270)) = box27686_24_gram1630_run0 := by decide +kernel

private def box27686_24_gram1630_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1630_run0.bind (run row27686Orientation.signs 15 0x96b898b696718621762186b961a581939873827391439671a621762143a7))).map Grid.toRows)
private def box27686_24_gram1630_run32 : Option (Grid 12) := box27686_24_gram1630_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1630_run32_eq : (box27686_24_gram1630_run0.bind (run row27686Orientation.signs 15 0x96b898b696718621762186b961a581939873827391439671a621762143a7)) = box27686_24_gram1630_run32 := by decide +kernel

private theorem box27686_24_gram1630_run : box27686_24_gram1629_left.bind (run row27686Orientation.signs 47 0x96b898b696718621762186b961a581939873827391439671a621762143a761a5a62161a5a6219840974084a761a587a38493a27321738073a6537653914390436352a34140313270984084a743a787a3527380736372a371537170313270) = box27686_24_gram1630_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x96b898b696718621762186b961a581939873827391439671a621762143a761a5a62161a5a6219840974084a761a587a38493a27321738073a6537653914390436352a34140313270984084a743a787a3527380736372a371537170313270 box27686_24_gram1630_run0_eq (box27686_24_gram1630_run32_eq)

def box27686_24_gram1630 : Tree 12 := .close 47 0x96b898b696718621762186b961a581939873827391439671a621762143a761a5a62161a5a6219840974084a761a587a38493a27321738073a6537653914390436352a34140313270984084a743a787a3527380736372a371537170313270
private theorem box27686_24_gram1630_checked : box27686_24_gram1630.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1629_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1630_run (by decide +kernel)

private def box27686_24_gram1631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1629_right.bind (run row27686Orientation.signs 32 0x98b696718621762186b996b898b661a58193987382739671a62186217621974086b961a5967587a3904396719571a3414031a621762161a581939873a27382739143a62132a0974043a761a587a3a273a653765390436352a341403132a0984084a743a787a3849352732173807390436372a051a3415031403132a03270984084a743a787a3a0738073a37153717031))).map Grid.toRows)
private def box27686_24_gram1631_run0 : Option (Grid 12) := box27686_24_gram1631_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1631_run0_eq : (box27686_24_gram1629_right.bind (run row27686Orientation.signs 32 0x98b696718621762186b996b898b661a58193987382739671a62186217621974086b961a5967587a3904396719571a3414031a621762161a581939873a27382739143a62132a0974043a761a587a3a273a653765390436352a341403132a0984084a743a787a3849352732173807390436372a051a3415031403132a03270984084a743a787a3a0738073a37153717031)) = box27686_24_gram1631_run0 := by decide +kernel

private def box27686_24_gram1631_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1631_run0.bind (run row27686Orientation.signs 32 0x98b696718621762186b996b898b661a58193987382739671a62186217621974086b961a5967587a3904396719571a3414031a621762161a581939873a27382739143a62132a0974043a761a587a3a273))).map Grid.toRows)
private def box27686_24_gram1631_run32 : Option (Grid 12) := box27686_24_gram1631_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1631_run32_eq : (box27686_24_gram1631_run0.bind (run row27686Orientation.signs 32 0x98b696718621762186b996b898b661a58193987382739671a62186217621974086b961a5967587a3904396719571a3414031a621762161a581939873a27382739143a62132a0974043a761a587a3a273)) = box27686_24_gram1631_run32 := by decide +kernel

private def box27686_24_gram1631_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1631_run32.bind (run row27686Orientation.signs 8 0x98b696718621762186b996b898b661a5))).map Grid.toRows)
private def box27686_24_gram1631_run64 : Option (Grid 12) := box27686_24_gram1631_run64Rows.map Grid.ofRows
private theorem box27686_24_gram1631_run64_eq : (box27686_24_gram1631_run32.bind (run row27686Orientation.signs 8 0x98b696718621762186b996b898b661a5)) = box27686_24_gram1631_run64 := by decide +kernel

private theorem box27686_24_gram1631_run : box27686_24_gram1629_right.bind (run row27686Orientation.signs 72 0x98b696718621762186b996b898b661a58193987382739671a62186217621974086b961a5967587a3904396719571a3414031a621762161a581939873a27382739143a62132a0974043a761a587a3a273a653765390436352a341403132a0984084a743a787a3849352732173807390436372a051a3415031403132a03270984084a743a787a3a0738073a37153717031) = box27686_24_gram1631_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x98b696718621762186b996b898b661a58193987382739671a62186217621974086b961a5967587a3904396719571a3414031a621762161a581939873a27382739143a62132a0974043a761a587a3a273a653765390436352a341403132a0984084a743a787a3849352732173807390436372a051a3415031403132a03270984084a743a787a3a0738073a37153717031 box27686_24_gram1631_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x98b696718621762186b996b898b661a58193987382739671a62186217621974086b961a5967587a3904396719571a3414031a621762161a581939873a27382739143a62132a0974043a761a587a3a273 box27686_24_gram1631_run32_eq (box27686_24_gram1631_run64_eq))

def box27686_24_gram1631 : Tree 12 := .close 72 0x98b696718621762186b996b898b661a58193987382739671a62186217621974086b961a5967587a3904396719571a3414031a621762161a581939873a27382739143a62132a0974043a761a587a3a273a653765390436352a341403132a0984084a743a787a3849352732173807390436372a051a3415031403132a03270984084a743a787a3a0738073a37153717031
private theorem box27686_24_gram1631_checked : box27686_24_gram1631.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1629_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1631_run (by decide +kernel)

def box27686_24_gram1629 : Tree 12 := .split 6 0x76536372a05175a182a1a471 3 7 (60637848726196) box27686_24_gram1630 box27686_24_gram1631
private theorem box27686_24_gram1629_checked : box27686_24_gram1629.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1628_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1629_run box27686_24_gram1629_left_eq box27686_24_gram1629_right_eq box27686_24_gram1630_checked box27686_24_gram1631_checked

private def box27686_24_gram1632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1628_right.bind (run row27686Orientation.signs 15 0x84a7807332a087a3a051a3415031403143a75371a34143a7a67575a1a471))).map Grid.toRows)
private def box27686_24_gram1632_run0 : Option (Grid 12) := box27686_24_gram1632_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1632_run0_eq : (box27686_24_gram1628_right.bind (run row27686Orientation.signs 15 0x84a7807332a087a3a051a3415031403143a75371a34143a7a67575a1a471)) = box27686_24_gram1632_run0 := by decide +kernel

private theorem box27686_24_gram1632_run : box27686_24_gram1628_right.bind (run row27686Orientation.signs 15 0x84a7807332a087a3a051a3415031403143a75371a34143a7a67575a1a471) = box27686_24_gram1632_run0 :=
  box27686_24_gram1632_run0_eq

private def box27686_24_gram1632_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1632_run0 0 0 3 7 (60637848726196) false).map Grid.toRows)
private def box27686_24_gram1632_left : Option (Grid 12) := box27686_24_gram1632_leftRows.map Grid.ofRows
private theorem box27686_24_gram1632_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1632_run0 0 0 3 7 (60637848726196) false = box27686_24_gram1632_left := by decide +kernel

private def box27686_24_gram1632_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1632_run0 0 0 3 7 (60637848726196) true).map Grid.toRows)
private def box27686_24_gram1632_right : Option (Grid 12) := box27686_24_gram1632_rightRows.map Grid.ofRows
private theorem box27686_24_gram1632_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1632_run0 0 0 3 7 (60637848726196) true = box27686_24_gram1632_right := by decide +kernel

private def box27686_24_gram1633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1632_left.bind (run row27686Orientation.signs 32 0x86b996b898b69873967186217621974086b996a561a596a38193987382739143904395714031a621a940974043a761a587a3a2732173a6537653914390436352a3414031327043a7527363725371703132709840))).map Grid.toRows)
private def box27686_24_gram1633_run0 : Option (Grid 12) := box27686_24_gram1633_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1633_run0_eq : (box27686_24_gram1632_left.bind (run row27686Orientation.signs 32 0x86b996b898b69873967186217621974086b996a561a596a38193987382739143904395714031a621a940974043a761a587a3a2732173a6537653914390436352a3414031327043a7527363725371703132709840)) = box27686_24_gram1633_run0 := by decide +kernel

private def box27686_24_gram1633_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1633_run0.bind (run row27686Orientation.signs 10 0x86b996b898b69873967186217621974086b996a5))).map Grid.toRows)
private def box27686_24_gram1633_run32 : Option (Grid 12) := box27686_24_gram1633_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1633_run32_eq : (box27686_24_gram1633_run0.bind (run row27686Orientation.signs 10 0x86b996b898b69873967186217621974086b996a5)) = box27686_24_gram1633_run32 := by decide +kernel

private theorem box27686_24_gram1633_run : box27686_24_gram1632_left.bind (run row27686Orientation.signs 42 0x86b996b898b69873967186217621974086b996a561a596a38193987382739143904395714031a621a940974043a761a587a3a2732173a6537653914390436352a3414031327043a7527363725371703132709840) = box27686_24_gram1633_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x86b996b898b69873967186217621974086b996a561a596a38193987382739143904395714031a621a940974043a761a587a3a2732173a6537653914390436352a3414031327043a7527363725371703132709840 box27686_24_gram1633_run0_eq (box27686_24_gram1633_run32_eq)

def box27686_24_gram1633 : Tree 12 := .close 42 0x86b996b898b69873967186217621974086b996a561a596a38193987382739143904395714031a621a940974043a761a587a3a2732173a6537653914390436352a3414031327043a7527363725371703132709840
private theorem box27686_24_gram1633_checked : box27686_24_gram1633.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1632_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1633_run (by decide +kernel)

private def box27686_24_gram1634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1632_right.bind (run row27686Orientation.signs 32 0x98b69671862186b996b898b661a59671a6218621762186b996a561a58193987382739571a621a940974061a5a2732173a6539143904363524031327043a732a787a35273765363725371703132709840))).map Grid.toRows)
private def box27686_24_gram1634_run0 : Option (Grid 12) := box27686_24_gram1634_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1634_run0_eq : (box27686_24_gram1632_right.bind (run row27686Orientation.signs 32 0x98b69671862186b996b898b661a59671a6218621762186b996a561a58193987382739571a621a940974061a5a2732173a6539143904363524031327043a732a787a35273765363725371703132709840)) = box27686_24_gram1634_run0 := by decide +kernel

private def box27686_24_gram1634_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1634_run0.bind (run row27686Orientation.signs 8 0x98b69671862186b996b898b661a59671))).map Grid.toRows)
private def box27686_24_gram1634_run32 : Option (Grid 12) := box27686_24_gram1634_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1634_run32_eq : (box27686_24_gram1634_run0.bind (run row27686Orientation.signs 8 0x98b69671862186b996b898b661a59671)) = box27686_24_gram1634_run32 := by decide +kernel

private theorem box27686_24_gram1634_run : box27686_24_gram1632_right.bind (run row27686Orientation.signs 40 0x98b69671862186b996b898b661a59671a6218621762186b996a561a58193987382739571a621a940974061a5a2732173a6539143904363524031327043a732a787a35273765363725371703132709840) = box27686_24_gram1634_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x98b69671862186b996b898b661a59671a6218621762186b996a561a58193987382739571a621a940974061a5a2732173a6539143904363524031327043a732a787a35273765363725371703132709840 box27686_24_gram1634_run0_eq (box27686_24_gram1634_run32_eq)

def box27686_24_gram1634 : Tree 12 := .close 40 0x98b69671862186b996b898b661a59671a6218621762186b996a561a58193987382739571a621a940974061a5a2732173a6539143904363524031327043a732a787a35273765363725371703132709840
private theorem box27686_24_gram1634_checked : box27686_24_gram1634.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1632_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1634_run (by decide +kernel)

def box27686_24_gram1632 : Tree 12 := .split 15 0x84a7807332a087a3a051a3415031403143a75371a34143a7a67575a1a471 3 7 (60637848726196) box27686_24_gram1633 box27686_24_gram1634
private theorem box27686_24_gram1632_checked : box27686_24_gram1632.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1628_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1632_run box27686_24_gram1632_left_eq box27686_24_gram1632_right_eq box27686_24_gram1633_checked box27686_24_gram1634_checked

def box27686_24_gram1628 : Tree 12 := .split 7 0x3270507375a1a371637197417031 1 10 (151587809946824) box27686_24_gram1629 box27686_24_gram1632
private theorem box27686_24_gram1628_checked : box27686_24_gram1628.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1622_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1628_run box27686_24_gram1628_left_eq box27686_24_gram1628_right_eq box27686_24_gram1629_checked box27686_24_gram1632_checked

def box27686_24_gram1622 : Tree 12 := .split 1 0x9173 1 7 (-83406183512807) box27686_24_gram1623 box27686_24_gram1628
theorem box27686_24_gram1622_checked : box27686_24_gram1622.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1606_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1622_run box27686_24_gram1622_left_eq box27686_24_gram1622_right_eq box27686_24_gram1623_checked box27686_24_gram1628_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
