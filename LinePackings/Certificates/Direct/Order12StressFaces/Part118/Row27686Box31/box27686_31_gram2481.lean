module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

/-! # Gram checks for row 27686 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_31_gram2481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2467_right.bind (run row27686Orientation.signs 5 0x87a1403143a787a3a471))).map Grid.toRows)
private def box27686_31_gram2481_run0 : Option (Grid 12) := box27686_31_gram2481_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2481_run0_eq : (box27686_31_gram2467_right.bind (run row27686Orientation.signs 5 0x87a1403143a787a3a471)) = box27686_31_gram2481_run0 := by decide +kernel

private theorem box27686_31_gram2481_run : box27686_31_gram2467_right.bind (run row27686Orientation.signs 5 0x87a1403143a787a3a471) = box27686_31_gram2481_run0 :=
  box27686_31_gram2481_run0_eq

private def box27686_31_gram2481_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2481_run0 0 0 1 7 (-84797596348971) false).map Grid.toRows)
private def box27686_31_gram2481_left : Option (Grid 12) := box27686_31_gram2481_leftRows.map Grid.ofRows
private theorem box27686_31_gram2481_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2481_run0 0 0 1 7 (-84797596348971) false = box27686_31_gram2481_left := by decide +kernel

private def box27686_31_gram2481_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2481_run0 0 0 1 7 (-84797596348971) true).map Grid.toRows)
private def box27686_31_gram2481_right : Option (Grid 12) := box27686_31_gram2481_rightRows.map Grid.ofRows
private theorem box27686_31_gram2481_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2481_run0 0 0 1 7 (-84797596348971) true = box27686_31_gram2481_right := by decide +kernel

private def box27686_31_gram2482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2481_left.bind (run row27686Orientation.signs 13 0x5371a341a940984084a7a675a0738073507375a1a47163717031))).map Grid.toRows)
private def box27686_31_gram2482_run0 : Option (Grid 12) := box27686_31_gram2482_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2482_run0_eq : (box27686_31_gram2481_left.bind (run row27686Orientation.signs 13 0x5371a341a940984084a7a675a0738073507375a1a47163717031)) = box27686_31_gram2482_run0 := by decide +kernel

private theorem box27686_31_gram2482_run : box27686_31_gram2481_left.bind (run row27686Orientation.signs 13 0x5371a341a940984084a7a675a0738073507375a1a47163717031) = box27686_31_gram2482_run0 :=
  box27686_31_gram2482_run0_eq

private def box27686_31_gram2482_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2482_run0 0 0 3 7 (39811208868844) false).map Grid.toRows)
private def box27686_31_gram2482_left : Option (Grid 12) := box27686_31_gram2482_leftRows.map Grid.ofRows
private theorem box27686_31_gram2482_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2482_run0 0 0 3 7 (39811208868844) false = box27686_31_gram2482_left := by decide +kernel

private def box27686_31_gram2482_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2482_run0 0 0 3 7 (39811208868844) true).map Grid.toRows)
private def box27686_31_gram2482_right : Option (Grid 12) := box27686_31_gram2482_rightRows.map Grid.ofRows
private theorem box27686_31_gram2482_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2482_run0 0 0 3 7 (39811208868844) true = box27686_31_gram2482_right := by decide +kernel

private def box27686_31_gram2483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2482_left.bind (run row27686Orientation.signs 32 0x96b898b698739671862176219740914086b996b861a590a3819398739671a62186217621a9409740914086b961a590a3819398739673a2738273217391437692a3414031a62192a0a9409740914043a761a587a396a392a390a3a6536352a341403132a0a94043a7a27352732173a073a341403132a043a7a0736372a341327043a797a37031))).map Grid.toRows)
private def box27686_31_gram2483_run0 : Option (Grid 12) := box27686_31_gram2483_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2483_run0_eq : (box27686_31_gram2482_left.bind (run row27686Orientation.signs 32 0x96b898b698739671862176219740914086b996b861a590a3819398739671a62186217621a9409740914086b961a590a3819398739673a2738273217391437692a3414031a62192a0a9409740914043a761a587a396a392a390a3a6536352a341403132a0a94043a7a27352732173a073a341403132a043a7a0736372a341327043a797a37031)) = box27686_31_gram2483_run0 := by decide +kernel

private def box27686_31_gram2483_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2483_run0.bind (run row27686Orientation.signs 32 0x96b898b698739671862176219740914086b996b861a590a3819398739671a62186217621a9409740914086b961a590a3819398739673a2738273217391437692a3414031a621))).map Grid.toRows)
private def box27686_31_gram2483_run32 : Option (Grid 12) := box27686_31_gram2483_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2483_run32_eq : (box27686_31_gram2483_run0.bind (run row27686Orientation.signs 32 0x96b898b698739671862176219740914086b996b861a590a3819398739671a62186217621a9409740914086b961a590a3819398739673a2738273217391437692a3414031a621)) = box27686_31_gram2483_run32 := by decide +kernel

private def box27686_31_gram2483_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2483_run32.bind (run row27686Orientation.signs 3 0x96b898b69873))).map Grid.toRows)
private def box27686_31_gram2483_run64 : Option (Grid 12) := box27686_31_gram2483_run64Rows.map Grid.ofRows
private theorem box27686_31_gram2483_run64_eq : (box27686_31_gram2483_run32.bind (run row27686Orientation.signs 3 0x96b898b69873)) = box27686_31_gram2483_run64 := by decide +kernel

private theorem box27686_31_gram2483_run : box27686_31_gram2482_left.bind (run row27686Orientation.signs 67 0x96b898b698739671862176219740914086b996b861a590a3819398739671a62186217621a9409740914086b961a590a3819398739673a2738273217391437692a3414031a62192a0a9409740914043a761a587a396a392a390a3a6536352a341403132a0a94043a7a27352732173a073a341403132a043a7a0736372a341327043a797a37031) = box27686_31_gram2483_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x96b898b698739671862176219740914086b996b861a590a3819398739671a62186217621a9409740914086b961a590a3819398739673a2738273217391437692a3414031a62192a0a9409740914043a761a587a396a392a390a3a6536352a341403132a0a94043a7a27352732173a073a341403132a043a7a0736372a341327043a797a37031 box27686_31_gram2483_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x96b898b698739671862176219740914086b996b861a590a3819398739671a62186217621a9409740914086b961a590a3819398739673a2738273217391437692a3414031a621 box27686_31_gram2483_run32_eq (box27686_31_gram2483_run64_eq))

def box27686_31_gram2483 : Tree 12 := .close 67 0x96b898b698739671862176219740914086b996b861a590a3819398739671a62186217621a9409740914086b961a590a3819398739673a2738273217391437692a3414031a62192a0a9409740914043a761a587a396a392a390a3a6536352a341403132a0a94043a7a27352732173a073a341403132a043a7a0736372a341327043a797a37031
private theorem box27686_31_gram2483_checked : box27686_31_gram2483.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2482_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2483_run (by decide +kernel)

private def box27686_31_gram2484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2482_right.bind (run row27686Orientation.signs 15 0x32a0a940a0739043403143a7a341327043a797a363726371537170313270))).map Grid.toRows)
private def box27686_31_gram2484_run0 : Option (Grid 12) := box27686_31_gram2484_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2484_run0_eq : (box27686_31_gram2482_right.bind (run row27686Orientation.signs 15 0x32a0a940a0739043403143a7a341327043a797a363726371537170313270)) = box27686_31_gram2484_run0 := by decide +kernel

private theorem box27686_31_gram2484_run : box27686_31_gram2482_right.bind (run row27686Orientation.signs 15 0x32a0a940a0739043403143a7a341327043a797a363726371537170313270) = box27686_31_gram2484_run0 :=
  box27686_31_gram2484_run0_eq

private def box27686_31_gram2484_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2484_run0 0 0 1 10 (159278395721530) false).map Grid.toRows)
private def box27686_31_gram2484_left : Option (Grid 12) := box27686_31_gram2484_leftRows.map Grid.ofRows
private theorem box27686_31_gram2484_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2484_run0 0 0 1 10 (159278395721530) false = box27686_31_gram2484_left := by decide +kernel

private def box27686_31_gram2484_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2484_run0 0 0 1 10 (159278395721530) true).map Grid.toRows)
private def box27686_31_gram2484_right : Option (Grid 12) := box27686_31_gram2484_rightRows.map Grid.ofRows
private theorem box27686_31_gram2484_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2484_run0 0 0 1 10 (159278395721530) true = box27686_31_gram2484_right := by decide +kernel

private def box27686_31_gram2485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2484_left.bind (run row27686Orientation.signs 32 0x86b996b898b69873967186217621974086b961a590a381939873827321734031a62132a0a9409740914043a761a587a396a390a3a2732173a073a6539143769263525371a341403192a032a0a94043a7a67592a390a3a273527375a1a471a051a341))).map Grid.toRows)
private def box27686_31_gram2485_run0 : Option (Grid 12) := box27686_31_gram2485_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2485_run0_eq : (box27686_31_gram2484_left.bind (run row27686Orientation.signs 32 0x86b996b898b69873967186217621974086b961a590a381939873827321734031a62132a0a9409740914043a761a587a396a390a3a2732173a073a6539143769263525371a341403192a032a0a94043a7a67592a390a3a273527375a1a471a051a341)) = box27686_31_gram2485_run0 := by decide +kernel

private def box27686_31_gram2485_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2485_run0.bind (run row27686Orientation.signs 17 0x86b996b898b69873967186217621974086b961a590a381939873827321734031a621))).map Grid.toRows)
private def box27686_31_gram2485_run32 : Option (Grid 12) := box27686_31_gram2485_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2485_run32_eq : (box27686_31_gram2485_run0.bind (run row27686Orientation.signs 17 0x86b996b898b69873967186217621974086b961a590a381939873827321734031a621)) = box27686_31_gram2485_run32 := by decide +kernel

private theorem box27686_31_gram2485_run : box27686_31_gram2484_left.bind (run row27686Orientation.signs 49 0x86b996b898b69873967186217621974086b961a590a381939873827321734031a62132a0a9409740914043a761a587a396a390a3a2732173a073a6539143769263525371a341403192a032a0a94043a7a67592a390a3a273527375a1a471a051a341) = box27686_31_gram2485_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x86b996b898b69873967186217621974086b961a590a381939873827321734031a62132a0a9409740914043a761a587a396a390a3a2732173a073a6539143769263525371a341403192a032a0a94043a7a67592a390a3a273527375a1a471a051a341 box27686_31_gram2485_run0_eq (box27686_31_gram2485_run32_eq)

def box27686_31_gram2485 : Tree 12 := .close 49 0x86b996b898b69873967186217621974086b961a590a381939873827321734031a62132a0a9409740914043a761a587a396a390a3a2732173a073a6539143769263525371a341403192a032a0a94043a7a67592a390a3a273527375a1a471a051a341
private theorem box27686_31_gram2485_checked : box27686_31_gram2485.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2484_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2485_run (by decide +kernel)

private def box27686_31_gram2486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2484_right.bind (run row27686Orientation.signs 32 0x61b8b19898b696a561a581a398739143b1629571a341a6218621a9409740914086b9b2a843a761a597a387a396a381a390a3ba93b1939873a27382732173a653914363525371a341403132a0a9409740b3a843a7a67587a390a3a2735273a07375a182a1a471a051a341))).map Grid.toRows)
private def box27686_31_gram2486_run0 : Option (Grid 12) := box27686_31_gram2486_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2486_run0_eq : (box27686_31_gram2484_right.bind (run row27686Orientation.signs 32 0x61b8b19898b696a561a581a398739143b1629571a341a6218621a9409740914086b9b2a843a761a597a387a396a381a390a3ba93b1939873a27382732173a653914363525371a341403132a0a9409740b3a843a7a67587a390a3a2735273a07375a182a1a471a051a341)) = box27686_31_gram2486_run0 := by decide +kernel

private def box27686_31_gram2486_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2486_run0.bind (run row27686Orientation.signs 21 0x61b8b19898b696a561a581a398739143b1629571a341a6218621a9409740914086b9b2a843a761a597a3))).map Grid.toRows)
private def box27686_31_gram2486_run32 : Option (Grid 12) := box27686_31_gram2486_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2486_run32_eq : (box27686_31_gram2486_run0.bind (run row27686Orientation.signs 21 0x61b8b19898b696a561a581a398739143b1629571a341a6218621a9409740914086b9b2a843a761a597a3)) = box27686_31_gram2486_run32 := by decide +kernel

private theorem box27686_31_gram2486_run : box27686_31_gram2484_right.bind (run row27686Orientation.signs 53 0x61b8b19898b696a561a581a398739143b1629571a341a6218621a9409740914086b9b2a843a761a597a387a396a381a390a3ba93b1939873a27382732173a653914363525371a341403132a0a9409740b3a843a7a67587a390a3a2735273a07375a182a1a471a051a341) = box27686_31_gram2486_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x61b8b19898b696a561a581a398739143b1629571a341a6218621a9409740914086b9b2a843a761a597a387a396a381a390a3ba93b1939873a27382732173a653914363525371a341403132a0a9409740b3a843a7a67587a390a3a2735273a07375a182a1a471a051a341 box27686_31_gram2486_run0_eq (box27686_31_gram2486_run32_eq)

def box27686_31_gram2486 : Tree 12 := .close 53 0x61b8b19898b696a561a581a398739143b1629571a341a6218621a9409740914086b9b2a843a761a597a387a396a381a390a3ba93b1939873a27382732173a653914363525371a341403132a0a9409740b3a843a7a67587a390a3a2735273a07375a182a1a471a051a341
private theorem box27686_31_gram2486_checked : box27686_31_gram2486.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2484_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2486_run (by decide +kernel)

def box27686_31_gram2484 : Tree 12 := .split 15 0x32a0a940a0739043403143a7a341327043a797a363726371537170313270 1 10 (159278395721530) box27686_31_gram2485 box27686_31_gram2486
private theorem box27686_31_gram2484_checked : box27686_31_gram2484.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2482_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2484_run box27686_31_gram2484_left_eq box27686_31_gram2484_right_eq box27686_31_gram2485_checked box27686_31_gram2486_checked

def box27686_31_gram2482 : Tree 12 := .split 13 0x5371a341a940984084a7a675a0738073507375a1a47163717031 3 7 (39811208868844) box27686_31_gram2483 box27686_31_gram2484
private theorem box27686_31_gram2482_checked : box27686_31_gram2482.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2481_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2482_run box27686_31_gram2482_left_eq box27686_31_gram2482_right_eq box27686_31_gram2483_checked box27686_31_gram2484_checked

private def box27686_31_gram2487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2481_right.bind (run row27686Orientation.signs 12 0xa940984084a780a3a073a3414031a67575a1a47143717031))).map Grid.toRows)
private def box27686_31_gram2487_run0 : Option (Grid 12) := box27686_31_gram2487_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2487_run0_eq : (box27686_31_gram2481_right.bind (run row27686Orientation.signs 12 0xa940984084a780a3a073a3414031a67575a1a47143717031)) = box27686_31_gram2487_run0 := by decide +kernel

private theorem box27686_31_gram2487_run : box27686_31_gram2481_right.bind (run row27686Orientation.signs 12 0xa940984084a780a3a073a3414031a67575a1a47143717031) = box27686_31_gram2487_run0 :=
  box27686_31_gram2487_run0_eq

private def box27686_31_gram2487_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2487_run0 0 0 3 7 (39811208868844) false).map Grid.toRows)
private def box27686_31_gram2487_left : Option (Grid 12) := box27686_31_gram2487_leftRows.map Grid.ofRows
private theorem box27686_31_gram2487_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2487_run0 0 0 3 7 (39811208868844) false = box27686_31_gram2487_left := by decide +kernel

private def box27686_31_gram2487_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2487_run0 0 0 3 7 (39811208868844) true).map Grid.toRows)
private def box27686_31_gram2487_right : Option (Grid 12) := box27686_31_gram2487_rightRows.map Grid.ofRows
private theorem box27686_31_gram2487_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2487_run0 0 0 3 7 (39811208868844) true = box27686_31_gram2487_right := by decide +kernel

private def box27686_31_gram2488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2487_left.bind (run row27686Orientation.signs 32 0x9761762196b898b661a597a39873217391439671a6218621762132a0a940974086b943a761a590a39873a273827321739143965296719571a3414031a621762192a032a0a9409740914043a761a587a392a381a390a3a27352732173a073a653914376926352a341403192a032a03270a940974043a797a392a390a3a2735273a0736372537170313270))).map Grid.toRows)
private def box27686_31_gram2488_run0 : Option (Grid 12) := box27686_31_gram2488_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2488_run0_eq : (box27686_31_gram2487_left.bind (run row27686Orientation.signs 32 0x9761762196b898b661a597a39873217391439671a6218621762132a0a940974086b943a761a590a39873a273827321739143965296719571a3414031a621762192a032a0a9409740914043a761a587a392a381a390a3a27352732173a073a653914376926352a341403192a032a03270a940974043a797a392a390a3a2735273a0736372537170313270)) = box27686_31_gram2488_run0 := by decide +kernel

private def box27686_31_gram2488_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2488_run0.bind (run row27686Orientation.signs 32 0x9761762196b898b661a597a39873217391439671a6218621762132a0a940974086b943a761a590a39873a273827321739143965296719571a3414031a621762192a032a0a94097409140))).map Grid.toRows)
private def box27686_31_gram2488_run32 : Option (Grid 12) := box27686_31_gram2488_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2488_run32_eq : (box27686_31_gram2488_run0.bind (run row27686Orientation.signs 32 0x9761762196b898b661a597a39873217391439671a6218621762132a0a940974086b943a761a590a39873a273827321739143965296719571a3414031a621762192a032a0a94097409140)) = box27686_31_gram2488_run32 := by decide +kernel

private def box27686_31_gram2488_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2488_run32.bind (run row27686Orientation.signs 5 0x9761762196b898b661a5))).map Grid.toRows)
private def box27686_31_gram2488_run64 : Option (Grid 12) := box27686_31_gram2488_run64Rows.map Grid.ofRows
private theorem box27686_31_gram2488_run64_eq : (box27686_31_gram2488_run32.bind (run row27686Orientation.signs 5 0x9761762196b898b661a5)) = box27686_31_gram2488_run64 := by decide +kernel

private theorem box27686_31_gram2488_run : box27686_31_gram2487_left.bind (run row27686Orientation.signs 69 0x9761762196b898b661a597a39873217391439671a6218621762132a0a940974086b943a761a590a39873a273827321739143965296719571a3414031a621762192a032a0a9409740914043a761a587a392a381a390a3a27352732173a073a653914376926352a341403192a032a03270a940974043a797a392a390a3a2735273a0736372537170313270) = box27686_31_gram2488_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0x9761762196b898b661a597a39873217391439671a6218621762132a0a940974086b943a761a590a39873a273827321739143965296719571a3414031a621762192a032a0a9409740914043a761a587a392a381a390a3a27352732173a073a653914376926352a341403192a032a03270a940974043a797a392a390a3a2735273a0736372537170313270 box27686_31_gram2488_run0_eq (run_from_eq row27686Orientation.signs 32 5 0x9761762196b898b661a597a39873217391439671a6218621762132a0a940974086b943a761a590a39873a273827321739143965296719571a3414031a621762192a032a0a94097409140 box27686_31_gram2488_run32_eq (box27686_31_gram2488_run64_eq))

def box27686_31_gram2488 : Tree 12 := .close 69 0x9761762196b898b661a597a39873217391439671a6218621762132a0a940974086b943a761a590a39873a273827321739143965296719571a3414031a621762192a032a0a9409740914043a761a587a392a381a390a3a27352732173a073a653914376926352a341403192a032a03270a940974043a797a392a390a3a2735273a0736372537170313270
private theorem box27686_31_gram2488_checked : box27686_31_gram2488.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2487_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2488_run (by decide +kernel)

private def box27686_31_gram2489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2487_right.bind (run row27686Orientation.signs 32 0x86b996b898b69873967186217621974086b961a58193987382739143904396714031a62176219740914043a761a54031a62161a587a3a2732173a6539143904376926352a34192a03270974043a797a392a3a27352736372537170313270))).map Grid.toRows)
private def box27686_31_gram2489_run0 : Option (Grid 12) := box27686_31_gram2489_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2489_run0_eq : (box27686_31_gram2487_right.bind (run row27686Orientation.signs 32 0x86b996b898b69873967186217621974086b961a58193987382739143904396714031a62176219740914043a761a54031a62161a587a3a2732173a6539143904376926352a34192a03270974043a797a392a3a27352736372537170313270)) = box27686_31_gram2489_run0 := by decide +kernel

private def box27686_31_gram2489_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2489_run0.bind (run row27686Orientation.signs 15 0x86b996b898b69873967186217621974086b961a581939873827391439043))).map Grid.toRows)
private def box27686_31_gram2489_run32 : Option (Grid 12) := box27686_31_gram2489_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2489_run32_eq : (box27686_31_gram2489_run0.bind (run row27686Orientation.signs 15 0x86b996b898b69873967186217621974086b961a581939873827391439043)) = box27686_31_gram2489_run32 := by decide +kernel

private theorem box27686_31_gram2489_run : box27686_31_gram2487_right.bind (run row27686Orientation.signs 47 0x86b996b898b69873967186217621974086b961a58193987382739143904396714031a62176219740914043a761a54031a62161a587a3a2732173a6539143904376926352a34192a03270974043a797a392a3a27352736372537170313270) = box27686_31_gram2489_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x86b996b898b69873967186217621974086b961a58193987382739143904396714031a62176219740914043a761a54031a62161a587a3a2732173a6539143904376926352a34192a03270974043a797a392a3a27352736372537170313270 box27686_31_gram2489_run0_eq (box27686_31_gram2489_run32_eq)

def box27686_31_gram2489 : Tree 12 := .close 47 0x86b996b898b69873967186217621974086b961a58193987382739143904396714031a62176219740914043a761a54031a62161a587a3a2732173a6539143904376926352a34192a03270974043a797a392a3a27352736372537170313270
private theorem box27686_31_gram2489_checked : box27686_31_gram2489.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2487_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2489_run (by decide +kernel)

def box27686_31_gram2487 : Tree 12 := .split 12 0xa940984084a780a3a073a3414031a67575a1a47143717031 3 7 (39811208868844) box27686_31_gram2488 box27686_31_gram2489
private theorem box27686_31_gram2487_checked : box27686_31_gram2487.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2481_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2487_run box27686_31_gram2487_left_eq box27686_31_gram2487_right_eq box27686_31_gram2488_checked box27686_31_gram2489_checked

def box27686_31_gram2481 : Tree 12 := .split 5 0x87a1403143a787a3a471 1 7 (-84797596348971) box27686_31_gram2482 box27686_31_gram2487
theorem box27686_31_gram2481_checked : box27686_31_gram2481.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2467_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2481_run box27686_31_gram2481_left_eq box27686_31_gram2481_right_eq box27686_31_gram2482_checked box27686_31_gram2487_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
