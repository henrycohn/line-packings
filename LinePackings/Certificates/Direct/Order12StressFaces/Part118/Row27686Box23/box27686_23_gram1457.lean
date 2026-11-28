module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

/-! # Gram checks for row 27686 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_23_gram1457_run : box27686_23_gram1443_right.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram1443_right :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram1443_right

private def box27686_23_gram1457_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1443_right 0 0 1 7 (-82972851789727) false).map Grid.toRows)
private def box27686_23_gram1457_left : Option (Grid 12) := box27686_23_gram1457_leftRows.map Grid.ofRows
private theorem box27686_23_gram1457_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1443_right 0 0 1 7 (-82972851789727) false = box27686_23_gram1457_left := by decide +kernel

private def box27686_23_gram1457_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1443_right 0 0 1 7 (-82972851789727) true).map Grid.toRows)
private def box27686_23_gram1457_right : Option (Grid 12) := box27686_23_gram1457_rightRows.map Grid.ofRows
private theorem box27686_23_gram1457_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1443_right 0 0 1 7 (-82972851789727) true = box27686_23_gram1457_right := by decide +kernel

private def box27686_23_gram1458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1457_left.bind (run row27686Orientation.signs 14 0x98408493984084a7807387a3a34140315073a4716371437197317031))).map Grid.toRows)
private def box27686_23_gram1458_run0 : Option (Grid 12) := box27686_23_gram1458_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1458_run0_eq : (box27686_23_gram1457_left.bind (run row27686Orientation.signs 14 0x98408493984084a7807387a3a34140315073a4716371437197317031)) = box27686_23_gram1458_run0 := by decide +kernel

private theorem box27686_23_gram1458_run : box27686_23_gram1457_left.bind (run row27686Orientation.signs 14 0x98408493984084a7807387a3a34140315073a4716371437197317031) = box27686_23_gram1458_run0 :=
  box27686_23_gram1458_run0_eq

private def box27686_23_gram1458_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1458_run0 0 0 1 10 (151290085734442) false).map Grid.toRows)
private def box27686_23_gram1458_left : Option (Grid 12) := box27686_23_gram1458_leftRows.map Grid.ofRows
private theorem box27686_23_gram1458_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1458_run0 0 0 1 10 (151290085734442) false = box27686_23_gram1458_left := by decide +kernel

private def box27686_23_gram1458_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1458_run0 0 0 1 10 (151290085734442) true).map Grid.toRows)
private def box27686_23_gram1458_right : Option (Grid 12) := box27686_23_gram1458_rightRows.map Grid.ofRows
private theorem box27686_23_gram1458_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1458_run0 0 0 1 10 (151290085734442) true = box27686_23_gram1458_right := by decide +kernel

private def box27686_23_gram1459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1458_left.bind (run row27686Orientation.signs 7 0xa0515031a9405371a07375a1a471))).map Grid.toRows)
private def box27686_23_gram1459_run0 : Option (Grid 12) := box27686_23_gram1459_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1459_run0_eq : (box27686_23_gram1458_left.bind (run row27686Orientation.signs 7 0xa0515031a9405371a07375a1a471)) = box27686_23_gram1459_run0 := by decide +kernel

private theorem box27686_23_gram1459_run : box27686_23_gram1458_left.bind (run row27686Orientation.signs 7 0xa0515031a9405371a07375a1a471) = box27686_23_gram1459_run0 :=
  box27686_23_gram1459_run0_eq

private def box27686_23_gram1459_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1459_run0 0 0 3 7 (36596557064230) false).map Grid.toRows)
private def box27686_23_gram1459_left : Option (Grid 12) := box27686_23_gram1459_leftRows.map Grid.ofRows
private theorem box27686_23_gram1459_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1459_run0 0 0 3 7 (36596557064230) false = box27686_23_gram1459_left := by decide +kernel

private def box27686_23_gram1459_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1459_run0 0 0 3 7 (36596557064230) true).map Grid.toRows)
private def box27686_23_gram1459_right : Option (Grid 12) := box27686_23_gram1459_rightRows.map Grid.ofRows
private theorem box27686_23_gram1459_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1459_run0 0 0 3 7 (36596557064230) true = box27686_23_gram1459_right := by decide +kernel

private def box27686_23_gram1460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1459_left.bind (run row27686Orientation.signs 32 0x96b898b696718621762186b996b861a59671a6218621974061a590a381939873827376a2a621a9409740914061a590a387939873a6536352a940974087a390a38793a983a27352732173a0736372a34140313270974097a39143537143717031))).map Grid.toRows)
private def box27686_23_gram1460_run0 : Option (Grid 12) := box27686_23_gram1460_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1460_run0_eq : (box27686_23_gram1459_left.bind (run row27686Orientation.signs 32 0x96b898b696718621762186b996b861a59671a6218621974061a590a381939873827376a2a621a9409740914061a590a387939873a6536352a940974087a390a38793a983a27352732173a0736372a34140313270974097a39143537143717031)) = box27686_23_gram1460_run0 := by decide +kernel

private def box27686_23_gram1460_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1460_run0.bind (run row27686Orientation.signs 16 0x96b898b696718621762186b996b861a59671a6218621974061a590a381939873))).map Grid.toRows)
private def box27686_23_gram1460_run32 : Option (Grid 12) := box27686_23_gram1460_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1460_run32_eq : (box27686_23_gram1460_run0.bind (run row27686Orientation.signs 16 0x96b898b696718621762186b996b861a59671a6218621974061a590a381939873)) = box27686_23_gram1460_run32 := by decide +kernel

private theorem box27686_23_gram1460_run : box27686_23_gram1459_left.bind (run row27686Orientation.signs 48 0x96b898b696718621762186b996b861a59671a6218621974061a590a381939873827376a2a621a9409740914061a590a387939873a6536352a940974087a390a38793a983a27352732173a0736372a34140313270974097a39143537143717031) = box27686_23_gram1460_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x96b898b696718621762186b996b861a59671a6218621974061a590a381939873827376a2a621a9409740914061a590a387939873a6536352a940974087a390a38793a983a27352732173a0736372a34140313270974097a39143537143717031 box27686_23_gram1460_run0_eq (box27686_23_gram1460_run32_eq)

def box27686_23_gram1460 : Tree 12 := .close 48 0x96b898b696718621762186b996b861a59671a6218621974061a590a381939873827376a2a621a9409740914061a590a387939873a6536352a940974087a390a38793a983a27352732173a0736372a34140313270974097a39143537143717031
private theorem box27686_23_gram1460_checked : box27686_23_gram1460.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1459_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1460_run (by decide +kernel)

private def box27686_23_gram1461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1459_right.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762161a5827376929672a62161a5879381939873a653769263529740914097a387a392a390a3a983a273527321736372a341403192a032709143537143717031))).map Grid.toRows)
private def box27686_23_gram1461_run0 : Option (Grid 12) := box27686_23_gram1461_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1461_run0_eq : (box27686_23_gram1459_right.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762161a5827376929672a62161a5879381939873a653769263529740914097a387a392a390a3a983a273527321736372a341403192a032709143537143717031)) = box27686_23_gram1461_run0 := by decide +kernel

private def box27686_23_gram1461_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1461_run0.bind (run row27686Orientation.signs 5 0x86b996b898b696718621))).map Grid.toRows)
private def box27686_23_gram1461_run32 : Option (Grid 12) := box27686_23_gram1461_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1461_run32_eq : (box27686_23_gram1461_run0.bind (run row27686Orientation.signs 5 0x86b996b898b696718621)) = box27686_23_gram1461_run32 := by decide +kernel

private theorem box27686_23_gram1461_run : box27686_23_gram1459_right.bind (run row27686Orientation.signs 37 0x86b996b898b696718621762161a5827376929672a62161a5879381939873a653769263529740914097a387a392a390a3a983a273527321736372a341403192a032709143537143717031) = box27686_23_gram1461_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x86b996b898b696718621762161a5827376929672a62161a5879381939873a653769263529740914097a387a392a390a3a983a273527321736372a341403192a032709143537143717031 box27686_23_gram1461_run0_eq (box27686_23_gram1461_run32_eq)

def box27686_23_gram1461 : Tree 12 := .close 37 0x86b996b898b696718621762161a5827376929672a62161a5879381939873a653769263529740914097a387a392a390a3a983a273527321736372a341403192a032709143537143717031
private theorem box27686_23_gram1461_checked : box27686_23_gram1461.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1459_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1461_run (by decide +kernel)

def box27686_23_gram1459 : Tree 12 := .split 7 0xa0515031a9405371a07375a1a471 3 7 (36596557064230) box27686_23_gram1460 box27686_23_gram1461
private theorem box27686_23_gram1459_checked : box27686_23_gram1459.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1458_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1459_run box27686_23_gram1459_left_eq box27686_23_gram1459_right_eq box27686_23_gram1460_checked box27686_23_gram1461_checked

private def box27686_23_gram1462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1458_right.bind (run row27686Orientation.signs 26 0x32a0a27332a090a3a273403132a0a273a051a341503132a0a94043a7a273a0735371a34132a043a7a675a27375a1a471a051a341))).map Grid.toRows)
private def box27686_23_gram1462_run0 : Option (Grid 12) := box27686_23_gram1462_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1462_run0_eq : (box27686_23_gram1458_right.bind (run row27686Orientation.signs 26 0x32a0a27332a090a3a273403132a0a273a051a341503132a0a94043a7a273a0735371a34132a043a7a675a27375a1a471a051a341)) = box27686_23_gram1462_run0 := by decide +kernel

private theorem box27686_23_gram1462_run : box27686_23_gram1458_right.bind (run row27686Orientation.signs 26 0x32a0a27332a090a3a273403132a0a273a051a341503132a0a94043a7a273a0735371a34132a043a7a675a27375a1a471a051a341) = box27686_23_gram1462_run0 :=
  box27686_23_gram1462_run0_eq

private def box27686_23_gram1462_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1462_run0 0 0 3 7 (36596557064230) false).map Grid.toRows)
private def box27686_23_gram1462_left : Option (Grid 12) := box27686_23_gram1462_leftRows.map Grid.ofRows
private theorem box27686_23_gram1462_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1462_run0 0 0 3 7 (36596557064230) false = box27686_23_gram1462_left := by decide +kernel

private def box27686_23_gram1462_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1462_run0 0 0 3 7 (36596557064230) true).map Grid.toRows)
private def box27686_23_gram1462_right : Option (Grid 12) := box27686_23_gram1462_rightRows.map Grid.ofRows
private theorem box27686_23_gram1462_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1462_run0 0 0 3 7 (36596557064230) true = box27686_23_gram1462_right := by decide +kernel

private def box27686_23_gram1463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1462_left.bind (run row27686Orientation.signs 32 0x96b898b696718621762186b961a596a38193987382739671a621a940974061a587a3a073a6539143769296726352a34140319740914043a792a390a3a2735273217392a03270a940637270313270))).map Grid.toRows)
private def box27686_23_gram1463_run0 : Option (Grid 12) := box27686_23_gram1463_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1463_run0_eq : (box27686_23_gram1462_left.bind (run row27686Orientation.signs 32 0x96b898b696718621762186b961a596a38193987382739671a621a940974061a587a3a073a6539143769296726352a34140319740914043a792a390a3a2735273217392a03270a940637270313270)) = box27686_23_gram1463_run0 := by decide +kernel

private def box27686_23_gram1463_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1463_run0.bind (run row27686Orientation.signs 7 0x96b898b696718621762186b961a5))).map Grid.toRows)
private def box27686_23_gram1463_run32 : Option (Grid 12) := box27686_23_gram1463_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1463_run32_eq : (box27686_23_gram1463_run0.bind (run row27686Orientation.signs 7 0x96b898b696718621762186b961a5)) = box27686_23_gram1463_run32 := by decide +kernel

private theorem box27686_23_gram1463_run : box27686_23_gram1462_left.bind (run row27686Orientation.signs 39 0x96b898b696718621762186b961a596a38193987382739671a621a940974061a587a3a073a6539143769296726352a34140319740914043a792a390a3a2735273217392a03270a940637270313270) = box27686_23_gram1463_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x96b898b696718621762186b961a596a38193987382739671a621a940974061a587a3a073a6539143769296726352a34140319740914043a792a390a3a2735273217392a03270a940637270313270 box27686_23_gram1463_run0_eq (box27686_23_gram1463_run32_eq)

def box27686_23_gram1463 : Tree 12 := .close 39 0x96b898b696718621762186b961a596a38193987382739671a621a940974061a587a3a073a6539143769296726352a34140319740914043a792a390a3a2735273217392a03270a940637270313270
private theorem box27686_23_gram1463_checked : box27686_23_gram1463.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1462_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1463_run (by decide +kernel)

private def box27686_23_gram1464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1462_right.bind (run row27686Orientation.signs 32 0x862186b996b898b661a5819398739671a621862176219740914061a590a3819398738273914376a24031a62132a0a9409740914043a761a587a390a3a2732173a073a6536352a341403132a03270a94043a75273a073637253717031))).map Grid.toRows)
private def box27686_23_gram1464_run0 : Option (Grid 12) := box27686_23_gram1464_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1464_run0_eq : (box27686_23_gram1462_right.bind (run row27686Orientation.signs 32 0x862186b996b898b661a5819398739671a621862176219740914061a590a3819398738273914376a24031a62132a0a9409740914043a761a587a390a3a2732173a073a6536352a341403132a03270a94043a75273a073637253717031)) = box27686_23_gram1464_run0 := by decide +kernel

private def box27686_23_gram1464_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1464_run0.bind (run row27686Orientation.signs 14 0x862186b996b898b661a5819398739671a621862176219740914061a5))).map Grid.toRows)
private def box27686_23_gram1464_run32 : Option (Grid 12) := box27686_23_gram1464_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1464_run32_eq : (box27686_23_gram1464_run0.bind (run row27686Orientation.signs 14 0x862186b996b898b661a5819398739671a621862176219740914061a5)) = box27686_23_gram1464_run32 := by decide +kernel

private theorem box27686_23_gram1464_run : box27686_23_gram1462_right.bind (run row27686Orientation.signs 46 0x862186b996b898b661a5819398739671a621862176219740914061a590a3819398738273914376a24031a62132a0a9409740914043a761a587a390a3a2732173a073a6536352a341403132a03270a94043a75273a073637253717031) = box27686_23_gram1464_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x862186b996b898b661a5819398739671a621862176219740914061a590a3819398738273914376a24031a62132a0a9409740914043a761a587a390a3a2732173a073a6536352a341403132a03270a94043a75273a073637253717031 box27686_23_gram1464_run0_eq (box27686_23_gram1464_run32_eq)

def box27686_23_gram1464 : Tree 12 := .close 46 0x862186b996b898b661a5819398739671a621862176219740914061a590a3819398738273914376a24031a62132a0a9409740914043a761a587a390a3a2732173a073a6536352a341403132a03270a94043a75273a073637253717031
private theorem box27686_23_gram1464_checked : box27686_23_gram1464.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1462_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1464_run (by decide +kernel)

def box27686_23_gram1462 : Tree 12 := .split 26 0x32a0a27332a090a3a273403132a0a273a051a341503132a0a94043a7a273a0735371a34132a043a7a675a27375a1a471a051a341 3 7 (36596557064230) box27686_23_gram1463 box27686_23_gram1464
private theorem box27686_23_gram1462_checked : box27686_23_gram1462.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1458_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1462_run box27686_23_gram1462_left_eq box27686_23_gram1462_right_eq box27686_23_gram1463_checked box27686_23_gram1464_checked

def box27686_23_gram1458 : Tree 12 := .split 14 0x98408493984084a7807387a3a34140315073a4716371437197317031 1 10 (151290085734442) box27686_23_gram1459 box27686_23_gram1462
private theorem box27686_23_gram1458_checked : box27686_23_gram1458.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1457_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1458_run box27686_23_gram1458_left_eq box27686_23_gram1458_right_eq box27686_23_gram1459_checked box27686_23_gram1462_checked

private def box27686_23_gram1465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1457_right.bind (run row27686Orientation.signs 8 0x5031217363725371327075a143717031))).map Grid.toRows)
private def box27686_23_gram1465_run0 : Option (Grid 12) := box27686_23_gram1465_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1465_run0_eq : (box27686_23_gram1457_right.bind (run row27686Orientation.signs 8 0x5031217363725371327075a143717031)) = box27686_23_gram1465_run0 := by decide +kernel

private theorem box27686_23_gram1465_run : box27686_23_gram1457_right.bind (run row27686Orientation.signs 8 0x5031217363725371327075a143717031) = box27686_23_gram1465_run0 :=
  box27686_23_gram1465_run0_eq

private def box27686_23_gram1465_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1465_run0 0 0 1 10 (151290085734442) false).map Grid.toRows)
private def box27686_23_gram1465_left : Option (Grid 12) := box27686_23_gram1465_leftRows.map Grid.ofRows
private theorem box27686_23_gram1465_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1465_run0 0 0 1 10 (151290085734442) false = box27686_23_gram1465_left := by decide +kernel

private def box27686_23_gram1465_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1465_run0 0 0 1 10 (151290085734442) true).map Grid.toRows)
private def box27686_23_gram1465_right : Option (Grid 12) := box27686_23_gram1465_rightRows.map Grid.ofRows
private theorem box27686_23_gram1465_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1465_run0 0 0 1 10 (151290085734442) true = box27686_23_gram1465_right := by decide +kernel

private def box27686_23_gram1466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1465_left.bind (run row27686Orientation.signs 10 0x984080738471403184a787a387a175a1a471a341))).map Grid.toRows)
private def box27686_23_gram1466_run0 : Option (Grid 12) := box27686_23_gram1466_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1466_run0_eq : (box27686_23_gram1465_left.bind (run row27686Orientation.signs 10 0x984080738471403184a787a387a175a1a471a341)) = box27686_23_gram1466_run0 := by decide +kernel

private theorem box27686_23_gram1466_run : box27686_23_gram1465_left.bind (run row27686Orientation.signs 10 0x984080738471403184a787a387a175a1a471a341) = box27686_23_gram1466_run0 :=
  box27686_23_gram1466_run0_eq

private def box27686_23_gram1466_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1466_run0 0 0 3 7 (36596557064230) false).map Grid.toRows)
private def box27686_23_gram1466_left : Option (Grid 12) := box27686_23_gram1466_leftRows.map Grid.ofRows
private theorem box27686_23_gram1466_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1466_run0 0 0 3 7 (36596557064230) false = box27686_23_gram1466_left := by decide +kernel

private def box27686_23_gram1466_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1466_run0 0 0 3 7 (36596557064230) true).map Grid.toRows)
private def box27686_23_gram1466_right : Option (Grid 12) := box27686_23_gram1466_rightRows.map Grid.ofRows
private theorem box27686_23_gram1466_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1466_run0 0 0 3 7 (36596557064230) true = box27686_23_gram1466_right := by decide +kernel

private def box27686_23_gram1467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1466_left.bind (run row27686Orientation.signs 32 0x96b898b69671973186217621914086b961a590a3987396719731a6217621a9409740914061a5769282a197314031a62192a09840974061a587a392a390a38493a273827321738073a65391436352a3413270a94087a35273a0735371437170313270))).map Grid.toRows)
private def box27686_23_gram1467_run0 : Option (Grid 12) := box27686_23_gram1467_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1467_run0_eq : (box27686_23_gram1466_left.bind (run row27686Orientation.signs 32 0x96b898b69671973186217621914086b961a590a3987396719731a6217621a9409740914061a5769282a197314031a62192a09840974061a587a392a390a38493a273827321738073a65391436352a3413270a94087a35273a0735371437170313270)) = box27686_23_gram1467_run0 := by decide +kernel

private def box27686_23_gram1467_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1467_run0.bind (run row27686Orientation.signs 17 0x96b898b69671973186217621914086b961a590a3987396719731a6217621a9409740))).map Grid.toRows)
private def box27686_23_gram1467_run32 : Option (Grid 12) := box27686_23_gram1467_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1467_run32_eq : (box27686_23_gram1467_run0.bind (run row27686Orientation.signs 17 0x96b898b69671973186217621914086b961a590a3987396719731a6217621a9409740)) = box27686_23_gram1467_run32 := by decide +kernel

private theorem box27686_23_gram1467_run : box27686_23_gram1466_left.bind (run row27686Orientation.signs 49 0x96b898b69671973186217621914086b961a590a3987396719731a6217621a9409740914061a5769282a197314031a62192a09840974061a587a392a390a38493a273827321738073a65391436352a3413270a94087a35273a0735371437170313270) = box27686_23_gram1467_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x96b898b69671973186217621914086b961a590a3987396719731a6217621a9409740914061a5769282a197314031a62192a09840974061a587a392a390a38493a273827321738073a65391436352a3413270a94087a35273a0735371437170313270 box27686_23_gram1467_run0_eq (box27686_23_gram1467_run32_eq)

def box27686_23_gram1467 : Tree 12 := .close 49 0x96b898b69671973186217621914086b961a590a3987396719731a6217621a9409740914061a5769282a197314031a62192a09840974061a587a392a390a38493a273827321738073a65391436352a3413270a94087a35273a0735371437170313270
private theorem box27686_23_gram1467_checked : box27686_23_gram1467.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1466_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1467_run (by decide +kernel)

private def box27686_23_gram1468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1466_right.bind (run row27686Orientation.signs 32 0x96b898b6967197318621914086b961a5819398739671a6217621974061a597319031a621914061a5a27382732173a65376539143635240313270984043a787a3849352738073a37153717031))).map Grid.toRows)
private def box27686_23_gram1468_run0 : Option (Grid 12) := box27686_23_gram1468_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1468_run0_eq : (box27686_23_gram1466_right.bind (run row27686Orientation.signs 32 0x96b898b6967197318621914086b961a5819398739671a6217621974061a597319031a621914061a5a27382732173a65376539143635240313270984043a787a3849352738073a37153717031)) = box27686_23_gram1468_run0 := by decide +kernel

private def box27686_23_gram1468_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1468_run0.bind (run row27686Orientation.signs 6 0x96b898b69671973186219140))).map Grid.toRows)
private def box27686_23_gram1468_run32 : Option (Grid 12) := box27686_23_gram1468_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1468_run32_eq : (box27686_23_gram1468_run0.bind (run row27686Orientation.signs 6 0x96b898b69671973186219140)) = box27686_23_gram1468_run32 := by decide +kernel

private theorem box27686_23_gram1468_run : box27686_23_gram1466_right.bind (run row27686Orientation.signs 38 0x96b898b6967197318621914086b961a5819398739671a6217621974061a597319031a621914061a5a27382732173a65376539143635240313270984043a787a3849352738073a37153717031) = box27686_23_gram1468_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x96b898b6967197318621914086b961a5819398739671a6217621974061a597319031a621914061a5a27382732173a65376539143635240313270984043a787a3849352738073a37153717031 box27686_23_gram1468_run0_eq (box27686_23_gram1468_run32_eq)

def box27686_23_gram1468 : Tree 12 := .close 38 0x96b898b6967197318621914086b961a5819398739671a6217621974061a597319031a621914061a5a27382732173a65376539143635240313270984043a787a3849352738073a37153717031
private theorem box27686_23_gram1468_checked : box27686_23_gram1468.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1466_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1468_run (by decide +kernel)

def box27686_23_gram1466 : Tree 12 := .split 10 0x984080738471403184a787a387a175a1a471a341 3 7 (36596557064230) box27686_23_gram1467 box27686_23_gram1468
private theorem box27686_23_gram1466_checked : box27686_23_gram1466.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1465_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1466_run box27686_23_gram1466_left_eq box27686_23_gram1466_right_eq box27686_23_gram1467_checked box27686_23_gram1468_checked

private def box27686_23_gram1469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1465_right.bind (run row27686Orientation.signs 32 0x869186b996b898b686b996b898b661a59671a6218621762186b998b661a59671a62186217621974086b961a590a381939873a273827321739671a621762132a0a9409740914061a587a390a3a27321739143a3414031a62132a0a94043a761a590a3a273217376929671a34197314031a62132a0a94043a761a592a3a2732173a051a3415031a62192a032a0a9409840974043a761a5a2738073a653765391439043635284715371a051a341403184a743a7a67587a35273507375a1a471a341))).map Grid.toRows)
private def box27686_23_gram1469_run0 : Option (Grid 12) := box27686_23_gram1469_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1469_run0_eq : (box27686_23_gram1465_right.bind (run row27686Orientation.signs 32 0x869186b996b898b686b996b898b661a59671a6218621762186b998b661a59671a62186217621974086b961a590a381939873a273827321739671a621762132a0a9409740914061a587a390a3a27321739143a3414031a62132a0a94043a761a590a3a273217376929671a34197314031a62132a0a94043a761a592a3a2732173a051a3415031a62192a032a0a9409840974043a761a5a2738073a653765391439043635284715371a051a341403184a743a7a67587a35273507375a1a471a341)) = box27686_23_gram1469_run0 := by decide +kernel

private def box27686_23_gram1469_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1469_run0.bind (run row27686Orientation.signs 32 0x869186b996b898b686b996b898b661a59671a6218621762186b998b661a59671a62186217621974086b961a590a381939873a273827321739671a621762132a0a9409740914061a587a390a3a27321739143a3414031a62132a0a94043a761a590a3a273217376929671a34197314031a62132a0a94043a761a592a3a2732173))).map Grid.toRows)
private def box27686_23_gram1469_run32 : Option (Grid 12) := box27686_23_gram1469_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1469_run32_eq : (box27686_23_gram1469_run0.bind (run row27686Orientation.signs 32 0x869186b996b898b686b996b898b661a59671a6218621762186b998b661a59671a62186217621974086b961a590a381939873a273827321739671a621762132a0a9409740914061a587a390a3a27321739143a3414031a62132a0a94043a761a590a3a273217376929671a34197314031a62132a0a94043a761a592a3a2732173)) = box27686_23_gram1469_run32 := by decide +kernel

private def box27686_23_gram1469_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1469_run32.bind (run row27686Orientation.signs 32 0x869186b996b898b686b996b898b661a59671a6218621762186b998b661a59671a62186217621974086b961a590a381939873a273827321739671a621762132a0))).map Grid.toRows)
private def box27686_23_gram1469_run64 : Option (Grid 12) := box27686_23_gram1469_run64Rows.map Grid.ofRows
private theorem box27686_23_gram1469_run64_eq : (box27686_23_gram1469_run32.bind (run row27686Orientation.signs 32 0x869186b996b898b686b996b898b661a59671a6218621762186b998b661a59671a62186217621974086b961a590a381939873a273827321739671a621762132a0)) = box27686_23_gram1469_run64 := by decide +kernel

private theorem box27686_23_gram1469_run : box27686_23_gram1465_right.bind (run row27686Orientation.signs 96 0x869186b996b898b686b996b898b661a59671a6218621762186b998b661a59671a62186217621974086b961a590a381939873a273827321739671a621762132a0a9409740914061a587a390a3a27321739143a3414031a62132a0a94043a761a590a3a273217376929671a34197314031a62132a0a94043a761a592a3a2732173a051a3415031a62192a032a0a9409840974043a761a5a2738073a653765391439043635284715371a051a341403184a743a7a67587a35273507375a1a471a341) = box27686_23_gram1469_run64 :=
  run_from_eq row27686Orientation.signs 32 64 0x869186b996b898b686b996b898b661a59671a6218621762186b998b661a59671a62186217621974086b961a590a381939873a273827321739671a621762132a0a9409740914061a587a390a3a27321739143a3414031a62132a0a94043a761a590a3a273217376929671a34197314031a62132a0a94043a761a592a3a2732173a051a3415031a62192a032a0a9409840974043a761a5a2738073a653765391439043635284715371a051a341403184a743a7a67587a35273507375a1a471a341 box27686_23_gram1469_run0_eq (run_from_eq row27686Orientation.signs 32 32 0x869186b996b898b686b996b898b661a59671a6218621762186b998b661a59671a62186217621974086b961a590a381939873a273827321739671a621762132a0a9409740914061a587a390a3a27321739143a3414031a62132a0a94043a761a590a3a273217376929671a34197314031a62132a0a94043a761a592a3a2732173 box27686_23_gram1469_run32_eq (box27686_23_gram1469_run64_eq))

def box27686_23_gram1469 : Tree 12 := .close 96 0x869186b996b898b686b996b898b661a59671a6218621762186b998b661a59671a62186217621974086b961a590a381939873a273827321739671a621762132a0a9409740914061a587a390a3a27321739143a3414031a62132a0a94043a761a590a3a273217376929671a34197314031a62132a0a94043a761a592a3a2732173a051a3415031a62192a032a0a9409840974043a761a5a2738073a653765391439043635284715371a051a341403184a743a7a67587a35273507375a1a471a341
private theorem box27686_23_gram1469_checked : box27686_23_gram1469.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1465_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1469_run (by decide +kernel)

def box27686_23_gram1465 : Tree 12 := .split 8 0x5031217363725371327075a143717031 1 10 (151290085734442) box27686_23_gram1466 box27686_23_gram1469
private theorem box27686_23_gram1465_checked : box27686_23_gram1465.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1457_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1465_run box27686_23_gram1465_left_eq box27686_23_gram1465_right_eq box27686_23_gram1466_checked box27686_23_gram1469_checked

def box27686_23_gram1457 : Tree 12 := .split 0 0x0 1 7 (-82972851789727) box27686_23_gram1458 box27686_23_gram1465
theorem box27686_23_gram1457_checked : box27686_23_gram1457.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1443_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1457_run box27686_23_gram1457_left_eq box27686_23_gram1457_right_eq box27686_23_gram1458_checked box27686_23_gram1465_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
