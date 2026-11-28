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
private def box27686_31_gram2592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2566_right.bind (run row27686Orientation.signs 2 0x92409731))).map Grid.toRows)
private def box27686_31_gram2592_run0 : Option (Grid 12) := box27686_31_gram2592_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2592_run0_eq : (box27686_31_gram2566_right.bind (run row27686Orientation.signs 2 0x92409731)) = box27686_31_gram2592_run0 := by decide +kernel

private theorem box27686_31_gram2592_run : box27686_31_gram2566_right.bind (run row27686Orientation.signs 2 0x92409731) = box27686_31_gram2592_run0 :=
  box27686_31_gram2592_run0_eq

private def box27686_31_gram2592_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2592_run0 0 0 1 10 (153676122173985) false).map Grid.toRows)
private def box27686_31_gram2592_left : Option (Grid 12) := box27686_31_gram2592_leftRows.map Grid.ofRows
private theorem box27686_31_gram2592_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2592_run0 0 0 1 10 (153676122173985) false = box27686_31_gram2592_left := by decide +kernel

private def box27686_31_gram2592_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2592_run0 0 0 1 10 (153676122173985) true).map Grid.toRows)
private def box27686_31_gram2592_right : Option (Grid 12) := box27686_31_gram2592_rightRows.map Grid.ofRows
private theorem box27686_31_gram2592_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2592_run0 0 0 1 10 (153676122173985) true = box27686_31_gram2592_right := by decide +kernel

private def box27686_31_gram2593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2592_left.bind (run row27686Orientation.signs 3 0x5073705175a1))).map Grid.toRows)
private def box27686_31_gram2593_run0 : Option (Grid 12) := box27686_31_gram2593_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2593_run0_eq : (box27686_31_gram2592_left.bind (run row27686Orientation.signs 3 0x5073705175a1)) = box27686_31_gram2593_run0 := by decide +kernel

private theorem box27686_31_gram2593_run : box27686_31_gram2592_left.bind (run row27686Orientation.signs 3 0x5073705175a1) = box27686_31_gram2593_run0 :=
  box27686_31_gram2593_run0_eq

private def box27686_31_gram2593_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2593_run0 0 0 1 7 (-84797596348971) false).map Grid.toRows)
private def box27686_31_gram2593_left : Option (Grid 12) := box27686_31_gram2593_leftRows.map Grid.ofRows
private theorem box27686_31_gram2593_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2593_run0 0 0 1 7 (-84797596348971) false = box27686_31_gram2593_left := by decide +kernel

private def box27686_31_gram2593_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2593_run0 0 0 1 7 (-84797596348971) true).map Grid.toRows)
private def box27686_31_gram2593_right : Option (Grid 12) := box27686_31_gram2593_rightRows.map Grid.ofRows
private theorem box27686_31_gram2593_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2593_run0 0 0 1 7 (-84797596348971) true = box27686_31_gram2593_right := by decide +kernel

private def box27686_31_gram2594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2593_left.bind (run row27686Orientation.signs 13 0x87a37051a3415031403175a1a471637153714371327175317031))).map Grid.toRows)
private def box27686_31_gram2594_run0 : Option (Grid 12) := box27686_31_gram2594_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2594_run0_eq : (box27686_31_gram2593_left.bind (run row27686Orientation.signs 13 0x87a37051a3415031403175a1a471637153714371327175317031)) = box27686_31_gram2594_run0 := by decide +kernel

private theorem box27686_31_gram2594_run : box27686_31_gram2593_left.bind (run row27686Orientation.signs 13 0x87a37051a3415031403175a1a471637153714371327175317031) = box27686_31_gram2594_run0 :=
  box27686_31_gram2594_run0_eq

private def box27686_31_gram2594_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2594_run0 0 0 3 7 (63243988010995) false).map Grid.toRows)
private def box27686_31_gram2594_left : Option (Grid 12) := box27686_31_gram2594_leftRows.map Grid.ofRows
private theorem box27686_31_gram2594_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2594_run0 0 0 3 7 (63243988010995) false = box27686_31_gram2594_left := by decide +kernel

private def box27686_31_gram2594_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2594_run0 0 0 3 7 (63243988010995) true).map Grid.toRows)
private def box27686_31_gram2594_right : Option (Grid 12) := box27686_31_gram2594_rightRows.map Grid.ofRows
private theorem box27686_31_gram2594_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2594_run0 0 0 3 7 (63243988010995) true = box27686_31_gram2594_right := by decide +kernel

private def box27686_31_gram2595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2594_left.bind (run row27686Orientation.signs 10 0x3270984084a72173807363725371437170313270))).map Grid.toRows)
private def box27686_31_gram2595_run0 : Option (Grid 12) := box27686_31_gram2595_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2595_run0_eq : (box27686_31_gram2594_left.bind (run row27686Orientation.signs 10 0x3270984084a72173807363725371437170313270)) = box27686_31_gram2595_run0 := by decide +kernel

private theorem box27686_31_gram2595_run : box27686_31_gram2594_left.bind (run row27686Orientation.signs 10 0x3270984084a72173807363725371437170313270) = box27686_31_gram2595_run0 :=
  box27686_31_gram2595_run0_eq

private def box27686_31_gram2595_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2595_run0 0 0 1 10 (148073848626440) false).map Grid.toRows)
private def box27686_31_gram2595_left : Option (Grid 12) := box27686_31_gram2595_leftRows.map Grid.ofRows
private theorem box27686_31_gram2595_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2595_run0 0 0 1 10 (148073848626440) false = box27686_31_gram2595_left := by decide +kernel

private def box27686_31_gram2595_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2595_run0 0 0 1 10 (148073848626440) true).map Grid.toRows)
private def box27686_31_gram2595_right : Option (Grid 12) := box27686_31_gram2595_rightRows.map Grid.ofRows
private theorem box27686_31_gram2595_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2595_run0 0 0 1 10 (148073848626440) true = box27686_31_gram2595_right := by decide +kernel

private def box27686_31_gram2596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2595_left.bind (run row27686Orientation.signs 32 0x862186b996b898b661a5967598739573a6218621762182a021a09740954086b961a5967587a396a390a38193a98398739573a273807395439143a051a341543150314031a621762132a021a0a940974043a761a587a3a273a073a6537653635253717051a341403132a043a7a675a273527375a154a1a471a051a341))).map Grid.toRows)
private def box27686_31_gram2596_run0 : Option (Grid 12) := box27686_31_gram2596_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2596_run0_eq : (box27686_31_gram2595_left.bind (run row27686Orientation.signs 32 0x862186b996b898b661a5967598739573a6218621762182a021a09740954086b961a5967587a396a390a38193a98398739573a273807395439143a051a341543150314031a621762132a021a0a940974043a761a587a3a273a073a6537653635253717051a341403132a043a7a675a273527375a154a1a471a051a341)) = box27686_31_gram2596_run0 := by decide +kernel

private def box27686_31_gram2596_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2596_run0.bind (run row27686Orientation.signs 30 0x862186b996b898b661a5967598739573a6218621762182a021a09740954086b961a5967587a396a390a38193a98398739573a273807395439143a051))).map Grid.toRows)
private def box27686_31_gram2596_run32 : Option (Grid 12) := box27686_31_gram2596_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2596_run32_eq : (box27686_31_gram2596_run0.bind (run row27686Orientation.signs 30 0x862186b996b898b661a5967598739573a6218621762182a021a09740954086b961a5967587a396a390a38193a98398739573a273807395439143a051)) = box27686_31_gram2596_run32 := by decide +kernel

private theorem box27686_31_gram2596_run : box27686_31_gram2595_left.bind (run row27686Orientation.signs 62 0x862186b996b898b661a5967598739573a6218621762182a021a09740954086b961a5967587a396a390a38193a98398739573a273807395439143a051a341543150314031a621762132a021a0a940974043a761a587a3a273a073a6537653635253717051a341403132a043a7a675a273527375a154a1a471a051a341) = box27686_31_gram2596_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x862186b996b898b661a5967598739573a6218621762182a021a09740954086b961a5967587a396a390a38193a98398739573a273807395439143a051a341543150314031a621762132a021a0a940974043a761a587a3a273a073a6537653635253717051a341403132a043a7a675a273527375a154a1a471a051a341 box27686_31_gram2596_run0_eq (box27686_31_gram2596_run32_eq)

def box27686_31_gram2596 : Tree 12 := .close 62 0x862186b996b898b661a5967598739573a6218621762182a021a09740954086b961a5967587a396a390a38193a98398739573a273807395439143a051a341543150314031a621762132a021a0a940974043a761a587a3a273a073a6537653635253717051a341403132a043a7a675a273527375a154a1a471a051a341
private theorem box27686_31_gram2596_checked : box27686_31_gram2596.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2595_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2596_run (by decide +kernel)

private def box27686_31_gram2597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2595_right.bind (run row27686Orientation.signs 32 0x97627691976192619631632163a996b898b661a592a39873a27321739671a341a6218621762132a0a940974086b961a5967596a390a3819398739573a2738273217391434031a621762132a021a0a9409740954043a761a587a390a3a273a073a6537653635253717051a3415431403132a0a94043a7a2735273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_31_gram2597_run0 : Option (Grid 12) := box27686_31_gram2597_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2597_run0_eq : (box27686_31_gram2595_right.bind (run row27686Orientation.signs 32 0x97627691976192619631632163a996b898b661a592a39873a27321739671a341a6218621762132a0a940974086b961a5967596a390a3819398739573a2738273217391434031a621762132a021a0a9409740954043a761a587a390a3a273a073a6537653635253717051a3415431403132a0a94043a7a2735273a07375a1a471a051a341)) = box27686_31_gram2597_run0 := by decide +kernel

private def box27686_31_gram2597_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2597_run0.bind (run row27686Orientation.signs 32 0x97627691976192619631632163a996b898b661a592a39873a27321739671a341a6218621762132a0a940974086b961a5967596a390a3819398739573a273827321739143))).map Grid.toRows)
private def box27686_31_gram2597_run32 : Option (Grid 12) := box27686_31_gram2597_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2597_run32_eq : (box27686_31_gram2597_run0.bind (run row27686Orientation.signs 32 0x97627691976192619631632163a996b898b661a592a39873a27321739671a341a6218621762132a0a940974086b961a5967596a390a3819398739573a273827321739143)) = box27686_31_gram2597_run32 := by decide +kernel

private def box27686_31_gram2597_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2597_run32.bind (run row27686Orientation.signs 2 0x97627691))).map Grid.toRows)
private def box27686_31_gram2597_run64 : Option (Grid 12) := box27686_31_gram2597_run64Rows.map Grid.ofRows
private theorem box27686_31_gram2597_run64_eq : (box27686_31_gram2597_run32.bind (run row27686Orientation.signs 2 0x97627691)) = box27686_31_gram2597_run64 := by decide +kernel

private theorem box27686_31_gram2597_run : box27686_31_gram2595_right.bind (run row27686Orientation.signs 66 0x97627691976192619631632163a996b898b661a592a39873a27321739671a341a6218621762132a0a940974086b961a5967596a390a3819398739573a2738273217391434031a621762132a021a0a9409740954043a761a587a390a3a273a073a6537653635253717051a3415431403132a0a94043a7a2735273a07375a1a471a051a341) = box27686_31_gram2597_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x97627691976192619631632163a996b898b661a592a39873a27321739671a341a6218621762132a0a940974086b961a5967596a390a3819398739573a2738273217391434031a621762132a021a0a9409740954043a761a587a390a3a273a073a6537653635253717051a3415431403132a0a94043a7a2735273a07375a1a471a051a341 box27686_31_gram2597_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x97627691976192619631632163a996b898b661a592a39873a27321739671a341a6218621762132a0a940974086b961a5967596a390a3819398739573a273827321739143 box27686_31_gram2597_run32_eq (box27686_31_gram2597_run64_eq))

def box27686_31_gram2597 : Tree 12 := .close 66 0x97627691976192619631632163a996b898b661a592a39873a27321739671a341a6218621762132a0a940974086b961a5967596a390a3819398739573a2738273217391434031a621762132a021a0a9409740954043a761a587a390a3a273a073a6537653635253717051a3415431403132a0a94043a7a2735273a07375a1a471a051a341
private theorem box27686_31_gram2597_checked : box27686_31_gram2597.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2595_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2597_run (by decide +kernel)

def box27686_31_gram2595 : Tree 12 := .split 10 0x3270984084a72173807363725371437170313270 1 10 (148073848626440) box27686_31_gram2596 box27686_31_gram2597
private theorem box27686_31_gram2595_checked : box27686_31_gram2595.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2594_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2595_run box27686_31_gram2595_left_eq box27686_31_gram2595_right_eq box27686_31_gram2596_checked box27686_31_gram2597_checked

private def box27686_31_gram2598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2594_right.bind (run row27686Orientation.signs 32 0x409884a798b696838072873282618621632186b996b898b661a5819386b996b898b69671a6218621762186b996b861a5819398739671a62186217621974086b961a5819398739073807391439671a6217621974061a54031a62143a761a5827390739143a4515431a6219740213043a7617587a3a27361527632a451a3515431403132709840213084a743a787a352738073765363726371537132717051753170313270))).map Grid.toRows)
private def box27686_31_gram2598_run0 : Option (Grid 12) := box27686_31_gram2598_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2598_run0_eq : (box27686_31_gram2594_right.bind (run row27686Orientation.signs 32 0x409884a798b696838072873282618621632186b996b898b661a5819386b996b898b69671a6218621762186b996b861a5819398739671a62186217621974086b961a5819398739073807391439671a6217621974061a54031a62143a761a5827390739143a4515431a6219740213043a7617587a3a27361527632a451a3515431403132709840213084a743a787a352738073765363726371537132717051753170313270)) = box27686_31_gram2598_run0 := by decide +kernel

private def box27686_31_gram2598_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2598_run0.bind (run row27686Orientation.signs 32 0x409884a798b696838072873282618621632186b996b898b661a5819386b996b898b69671a6218621762186b996b861a5819398739671a62186217621974086b961a5819398739073807391439671a6217621974061a54031a62143a761a5827390739143))).map Grid.toRows)
private def box27686_31_gram2598_run32 : Option (Grid 12) := box27686_31_gram2598_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2598_run32_eq : (box27686_31_gram2598_run0.bind (run row27686Orientation.signs 32 0x409884a798b696838072873282618621632186b996b898b661a5819386b996b898b69671a6218621762186b996b861a5819398739671a62186217621974086b961a5819398739073807391439671a6217621974061a54031a62143a761a5827390739143)) = box27686_31_gram2598_run32 := by decide +kernel

private def box27686_31_gram2598_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2598_run32.bind (run row27686Orientation.signs 18 0x409884a798b696838072873282618621632186b996b898b661a5819386b996b898b69671))).map Grid.toRows)
private def box27686_31_gram2598_run64 : Option (Grid 12) := box27686_31_gram2598_run64Rows.map Grid.ofRows
private theorem box27686_31_gram2598_run64_eq : (box27686_31_gram2598_run32.bind (run row27686Orientation.signs 18 0x409884a798b696838072873282618621632186b996b898b661a5819386b996b898b69671)) = box27686_31_gram2598_run64 := by decide +kernel

private theorem box27686_31_gram2598_run : box27686_31_gram2594_right.bind (run row27686Orientation.signs 82 0x409884a798b696838072873282618621632186b996b898b661a5819386b996b898b69671a6218621762186b996b861a5819398739671a62186217621974086b961a5819398739073807391439671a6217621974061a54031a62143a761a5827390739143a4515431a6219740213043a7617587a3a27361527632a451a3515431403132709840213084a743a787a352738073765363726371537132717051753170313270) = box27686_31_gram2598_run64 :=
  run_from_eq row27686Orientation.signs 32 50 0x409884a798b696838072873282618621632186b996b898b661a5819386b996b898b69671a6218621762186b996b861a5819398739671a62186217621974086b961a5819398739073807391439671a6217621974061a54031a62143a761a5827390739143a4515431a6219740213043a7617587a3a27361527632a451a3515431403132709840213084a743a787a352738073765363726371537132717051753170313270 box27686_31_gram2598_run0_eq (run_from_eq row27686Orientation.signs 32 18 0x409884a798b696838072873282618621632186b996b898b661a5819386b996b898b69671a6218621762186b996b861a5819398739671a62186217621974086b961a5819398739073807391439671a6217621974061a54031a62143a761a5827390739143 box27686_31_gram2598_run32_eq (box27686_31_gram2598_run64_eq))

def box27686_31_gram2598 : Tree 12 := .close 82 0x409884a798b696838072873282618621632186b996b898b661a5819386b996b898b69671a6218621762186b996b861a5819398739671a62186217621974086b961a5819398739073807391439671a6217621974061a54031a62143a761a5827390739143a4515431a6219740213043a7617587a3a27361527632a451a3515431403132709840213084a743a787a352738073765363726371537132717051753170313270
private theorem box27686_31_gram2598_checked : box27686_31_gram2598.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2594_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2598_run (by decide +kernel)

def box27686_31_gram2594 : Tree 12 := .split 13 0x87a37051a3415031403175a1a471637153714371327175317031 3 7 (63243988010995) box27686_31_gram2595 box27686_31_gram2598
private theorem box27686_31_gram2594_checked : box27686_31_gram2594.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2593_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2594_run box27686_31_gram2594_left_eq box27686_31_gram2594_right_eq box27686_31_gram2595_checked box27686_31_gram2598_checked

private def box27686_31_gram2599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2593_right.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
private def box27686_31_gram2599_run0 : Option (Grid 12) := box27686_31_gram2599_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2599_run0_eq : (box27686_31_gram2593_right.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_31_gram2599_run0 := by decide +kernel

private theorem box27686_31_gram2599_run : box27686_31_gram2593_right.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_31_gram2599_run0 :=
  box27686_31_gram2599_run0_eq

private def box27686_31_gram2599_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2599_run0 0 0 3 7 (63243988010995) false).map Grid.toRows)
private def box27686_31_gram2599_left : Option (Grid 12) := box27686_31_gram2599_leftRows.map Grid.ofRows
private theorem box27686_31_gram2599_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2599_run0 0 0 3 7 (63243988010995) false = box27686_31_gram2599_left := by decide +kernel

private def box27686_31_gram2599_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2599_run0 0 0 3 7 (63243988010995) true).map Grid.toRows)
private def box27686_31_gram2599_right : Option (Grid 12) := box27686_31_gram2599_rightRows.map Grid.ofRows
private theorem box27686_31_gram2599_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2599_run0 0 0 3 7 (63243988010995) true = box27686_31_gram2599_right := by decide +kernel

private def box27686_31_gram2600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2599_left.bind (run row27686Orientation.signs 16 0x80739043403132a084a743a787a321736372a051a34150313270537143717031))).map Grid.toRows)
private def box27686_31_gram2600_run0 : Option (Grid 12) := box27686_31_gram2600_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2600_run0_eq : (box27686_31_gram2599_left.bind (run row27686Orientation.signs 16 0x80739043403132a084a743a787a321736372a051a34150313270537143717031)) = box27686_31_gram2600_run0 := by decide +kernel

private theorem box27686_31_gram2600_run : box27686_31_gram2599_left.bind (run row27686Orientation.signs 16 0x80739043403132a084a743a787a321736372a051a34150313270537143717031) = box27686_31_gram2600_run0 :=
  box27686_31_gram2600_run0_eq

private def box27686_31_gram2600_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2600_run0 0 0 1 10 (148073848626440) false).map Grid.toRows)
private def box27686_31_gram2600_left : Option (Grid 12) := box27686_31_gram2600_leftRows.map Grid.ofRows
private theorem box27686_31_gram2600_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2600_run0 0 0 1 10 (148073848626440) false = box27686_31_gram2600_left := by decide +kernel

private def box27686_31_gram2600_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2600_run0 0 0 1 10 (148073848626440) true).map Grid.toRows)
private def box27686_31_gram2600_right : Option (Grid 12) := box27686_31_gram2600_rightRows.map Grid.ofRows
private theorem box27686_31_gram2600_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2600_run0 0 0 1 10 (148073848626440) true = box27686_31_gram2600_right := by decide +kernel

private def box27686_31_gram2601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2600_left.bind (run row27686Orientation.signs 32 0x86b996b898b69873967186217621974086b961a587a3819398738273914390439671a3414031a621762132a021a0974043a761a587a3a27391439043a051a34150314031a62132a043a761a5a653765363525371a341a273527375a1a471a3419840))).map Grid.toRows)
private def box27686_31_gram2601_run0 : Option (Grid 12) := box27686_31_gram2601_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2601_run0_eq : (box27686_31_gram2600_left.bind (run row27686Orientation.signs 32 0x86b996b898b69873967186217621974086b961a587a3819398738273914390439671a3414031a621762132a021a0974043a761a587a3a27391439043a051a34150314031a62132a043a761a5a653765363525371a341a273527375a1a471a3419840)) = box27686_31_gram2601_run0 := by decide +kernel

private def box27686_31_gram2601_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2601_run0.bind (run row27686Orientation.signs 17 0x86b996b898b69873967186217621974086b961a587a3819398738273914390439671))).map Grid.toRows)
private def box27686_31_gram2601_run32 : Option (Grid 12) := box27686_31_gram2601_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2601_run32_eq : (box27686_31_gram2601_run0.bind (run row27686Orientation.signs 17 0x86b996b898b69873967186217621974086b961a587a3819398738273914390439671)) = box27686_31_gram2601_run32 := by decide +kernel

private theorem box27686_31_gram2601_run : box27686_31_gram2600_left.bind (run row27686Orientation.signs 49 0x86b996b898b69873967186217621974086b961a587a3819398738273914390439671a3414031a621762132a021a0974043a761a587a3a27391439043a051a34150314031a62132a043a761a5a653765363525371a341a273527375a1a471a3419840) = box27686_31_gram2601_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x86b996b898b69873967186217621974086b961a587a3819398738273914390439671a3414031a621762132a021a0974043a761a587a3a27391439043a051a34150314031a62132a043a761a5a653765363525371a341a273527375a1a471a3419840 box27686_31_gram2601_run0_eq (box27686_31_gram2601_run32_eq)

def box27686_31_gram2601 : Tree 12 := .close 49 0x86b996b898b69873967186217621974086b961a587a3819398738273914390439671a3414031a621762132a021a0974043a761a587a3a27391439043a051a34150314031a62132a043a761a5a653765363525371a341a273527375a1a471a3419840
private theorem box27686_31_gram2601_checked : box27686_31_gram2601.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2600_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2601_run (by decide +kernel)

private def box27686_31_gram2602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2600_right.bind (run row27686Orientation.signs 32 0x608280726072769160819761826186b996b898b661a5819398738073914396719741a6218621762121a0974086b943a761a587a381939873a27382739143904396719741a3414031a621762132a021a0974043a761a587a3a27391439043a051a34150314031a62132a043a761a5a273a073a653765363525371a34132a043a7527375a1a471a051a3419840))).map Grid.toRows)
private def box27686_31_gram2602_run0 : Option (Grid 12) := box27686_31_gram2602_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2602_run0_eq : (box27686_31_gram2600_right.bind (run row27686Orientation.signs 32 0x608280726072769160819761826186b996b898b661a5819398738073914396719741a6218621762121a0974086b943a761a587a381939873a27382739143904396719741a3414031a621762132a021a0974043a761a587a3a27391439043a051a34150314031a62132a043a761a5a273a073a653765363525371a34132a043a7527375a1a471a051a3419840)) = box27686_31_gram2602_run0 := by decide +kernel

private def box27686_31_gram2602_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2602_run0.bind (run row27686Orientation.signs 32 0x608280726072769160819761826186b996b898b661a5819398738073914396719741a6218621762121a0974086b943a761a587a381939873a27382739143904396719741a3414031a6217621))).map Grid.toRows)
private def box27686_31_gram2602_run32 : Option (Grid 12) := box27686_31_gram2602_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2602_run32_eq : (box27686_31_gram2602_run0.bind (run row27686Orientation.signs 32 0x608280726072769160819761826186b996b898b661a5819398738073914396719741a6218621762121a0974086b943a761a587a381939873a27382739143904396719741a3414031a6217621)) = box27686_31_gram2602_run32 := by decide +kernel

private def box27686_31_gram2602_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2602_run32.bind (run row27686Orientation.signs 6 0x608280726072769160819761))).map Grid.toRows)
private def box27686_31_gram2602_run64 : Option (Grid 12) := box27686_31_gram2602_run64Rows.map Grid.ofRows
private theorem box27686_31_gram2602_run64_eq : (box27686_31_gram2602_run32.bind (run row27686Orientation.signs 6 0x608280726072769160819761)) = box27686_31_gram2602_run64 := by decide +kernel

private theorem box27686_31_gram2602_run : box27686_31_gram2600_right.bind (run row27686Orientation.signs 70 0x608280726072769160819761826186b996b898b661a5819398738073914396719741a6218621762121a0974086b943a761a587a381939873a27382739143904396719741a3414031a621762132a021a0974043a761a587a3a27391439043a051a34150314031a62132a043a761a5a273a073a653765363525371a34132a043a7527375a1a471a051a3419840) = box27686_31_gram2602_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x608280726072769160819761826186b996b898b661a5819398738073914396719741a6218621762121a0974086b943a761a587a381939873a27382739143904396719741a3414031a621762132a021a0974043a761a587a3a27391439043a051a34150314031a62132a043a761a5a273a073a653765363525371a34132a043a7527375a1a471a051a3419840 box27686_31_gram2602_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x608280726072769160819761826186b996b898b661a5819398738073914396719741a6218621762121a0974086b943a761a587a381939873a27382739143904396719741a3414031a6217621 box27686_31_gram2602_run32_eq (box27686_31_gram2602_run64_eq))

def box27686_31_gram2602 : Tree 12 := .close 70 0x608280726072769160819761826186b996b898b661a5819398738073914396719741a6218621762121a0974086b943a761a587a381939873a27382739143904396719741a3414031a621762132a021a0974043a761a587a3a27391439043a051a34150314031a62132a043a761a5a273a073a653765363525371a34132a043a7527375a1a471a051a3419840
private theorem box27686_31_gram2602_checked : box27686_31_gram2602.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2600_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2602_run (by decide +kernel)

def box27686_31_gram2600 : Tree 12 := .split 16 0x80739043403132a084a743a787a321736372a051a34150313270537143717031 1 10 (148073848626440) box27686_31_gram2601 box27686_31_gram2602
private theorem box27686_31_gram2600_checked : box27686_31_gram2600.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2599_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2600_run box27686_31_gram2600_left_eq box27686_31_gram2600_right_eq box27686_31_gram2601_checked box27686_31_gram2602_checked

private def box27686_31_gram2603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2599_right.bind (run row27686Orientation.signs 13 0x84a780732173904363724031327043a787a3a371537132717031))).map Grid.toRows)
private def box27686_31_gram2603_run0 : Option (Grid 12) := box27686_31_gram2603_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2603_run0_eq : (box27686_31_gram2599_right.bind (run row27686Orientation.signs 13 0x84a780732173904363724031327043a787a3a371537132717031)) = box27686_31_gram2603_run0 := by decide +kernel

private theorem box27686_31_gram2603_run : box27686_31_gram2599_right.bind (run row27686Orientation.signs 13 0x84a780732173904363724031327043a787a3a371537132717031) = box27686_31_gram2603_run0 :=
  box27686_31_gram2603_run0_eq

private def box27686_31_gram2603_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2603_run0 0 0 1 10 (148073848626440) false).map Grid.toRows)
private def box27686_31_gram2603_left : Option (Grid 12) := box27686_31_gram2603_leftRows.map Grid.ofRows
private theorem box27686_31_gram2603_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2603_run0 0 0 1 10 (148073848626440) false = box27686_31_gram2603_left := by decide +kernel

private def box27686_31_gram2603_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2603_run0 0 0 1 10 (148073848626440) true).map Grid.toRows)
private def box27686_31_gram2603_right : Option (Grid 12) := box27686_31_gram2603_rightRows.map Grid.ofRows
private theorem box27686_31_gram2603_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2603_run0 0 0 1 10 (148073848626440) true = box27686_31_gram2603_right := by decide +kernel

private def box27686_31_gram2604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2603_left.bind (run row27686Orientation.signs 32 0x60828072607276816081826186b996b898b696718621762186b996b898b661a587a39671a62186217621974086b961a5967581939873a273827380739143904396719571a341a621762121a0974043a761a587a3a273765391439043a051a34150314031a62143a761a5a273a65363525371a341984084a743a7527375a1a471a371))).map Grid.toRows)
private def box27686_31_gram2604_run0 : Option (Grid 12) := box27686_31_gram2604_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2604_run0_eq : (box27686_31_gram2603_left.bind (run row27686Orientation.signs 32 0x60828072607276816081826186b996b898b696718621762186b996b898b661a587a39671a62186217621974086b961a5967581939873a273827380739143904396719571a341a621762121a0974043a761a587a3a273765391439043a051a34150314031a62143a761a5a273a65363525371a341984084a743a7527375a1a471a371)) = box27686_31_gram2604_run0 := by decide +kernel

private def box27686_31_gram2604_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2604_run0.bind (run row27686Orientation.signs 32 0x60828072607276816081826186b996b898b696718621762186b996b898b661a587a39671a62186217621974086b961a5967581939873a27382738073914390439671))).map Grid.toRows)
private def box27686_31_gram2604_run32 : Option (Grid 12) := box27686_31_gram2604_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2604_run32_eq : (box27686_31_gram2604_run0.bind (run row27686Orientation.signs 32 0x60828072607276816081826186b996b898b696718621762186b996b898b661a587a39671a62186217621974086b961a5967581939873a27382738073914390439671)) = box27686_31_gram2604_run32 := by decide +kernel

private def box27686_31_gram2604_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2604_run32.bind (run row27686Orientation.signs 1 0x6082))).map Grid.toRows)
private def box27686_31_gram2604_run64 : Option (Grid 12) := box27686_31_gram2604_run64Rows.map Grid.ofRows
private theorem box27686_31_gram2604_run64_eq : (box27686_31_gram2604_run32.bind (run row27686Orientation.signs 1 0x6082)) = box27686_31_gram2604_run64 := by decide +kernel

private theorem box27686_31_gram2604_run : box27686_31_gram2603_left.bind (run row27686Orientation.signs 65 0x60828072607276816081826186b996b898b696718621762186b996b898b661a587a39671a62186217621974086b961a5967581939873a273827380739143904396719571a341a621762121a0974043a761a587a3a273765391439043a051a34150314031a62143a761a5a273a65363525371a341984084a743a7527375a1a471a371) = box27686_31_gram2604_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x60828072607276816081826186b996b898b696718621762186b996b898b661a587a39671a62186217621974086b961a5967581939873a273827380739143904396719571a341a621762121a0974043a761a587a3a273765391439043a051a34150314031a62143a761a5a273a65363525371a341984084a743a7527375a1a471a371 box27686_31_gram2604_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x60828072607276816081826186b996b898b696718621762186b996b898b661a587a39671a62186217621974086b961a5967581939873a27382738073914390439671 box27686_31_gram2604_run32_eq (box27686_31_gram2604_run64_eq))

def box27686_31_gram2604 : Tree 12 := .close 65 0x60828072607276816081826186b996b898b696718621762186b996b898b661a587a39671a62186217621974086b961a5967581939873a273827380739143904396719571a341a621762121a0974043a761a587a3a273765391439043a051a34150314031a62143a761a5a273a65363525371a341984084a743a7527375a1a471a371
private theorem box27686_31_gram2604_checked : box27686_31_gram2604.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2603_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2604_run (by decide +kernel)

private def box27686_31_gram2605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2603_right.bind (run row27686Orientation.signs 32 0x96b898b69671862186b996b898b661a59671a62186217621974086b961a59675819398738273914390439571a621762121a0974043a761a587a3a27391439043a051a34150314031a62143a761a5a273a653765363525371a341527375a1a4719840))).map Grid.toRows)
private def box27686_31_gram2605_run0 : Option (Grid 12) := box27686_31_gram2605_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2605_run0_eq : (box27686_31_gram2603_right.bind (run row27686Orientation.signs 32 0x96b898b69671862186b996b898b661a59671a62186217621974086b961a59675819398738273914390439571a621762121a0974043a761a587a3a27391439043a051a34150314031a62143a761a5a273a653765363525371a341527375a1a4719840)) = box27686_31_gram2605_run0 := by decide +kernel

private def box27686_31_gram2605_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2605_run0.bind (run row27686Orientation.signs 17 0x96b898b69671862186b996b898b661a59671a62186217621974086b961a596758193))).map Grid.toRows)
private def box27686_31_gram2605_run32 : Option (Grid 12) := box27686_31_gram2605_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2605_run32_eq : (box27686_31_gram2605_run0.bind (run row27686Orientation.signs 17 0x96b898b69671862186b996b898b661a59671a62186217621974086b961a596758193)) = box27686_31_gram2605_run32 := by decide +kernel

private theorem box27686_31_gram2605_run : box27686_31_gram2603_right.bind (run row27686Orientation.signs 49 0x96b898b69671862186b996b898b661a59671a62186217621974086b961a59675819398738273914390439571a621762121a0974043a761a587a3a27391439043a051a34150314031a62143a761a5a273a653765363525371a341527375a1a4719840) = box27686_31_gram2605_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x96b898b69671862186b996b898b661a59671a62186217621974086b961a59675819398738273914390439571a621762121a0974043a761a587a3a27391439043a051a34150314031a62143a761a5a273a653765363525371a341527375a1a4719840 box27686_31_gram2605_run0_eq (box27686_31_gram2605_run32_eq)

def box27686_31_gram2605 : Tree 12 := .close 49 0x96b898b69671862186b996b898b661a59671a62186217621974086b961a59675819398738273914390439571a621762121a0974043a761a587a3a27391439043a051a34150314031a62143a761a5a273a653765363525371a341527375a1a4719840
private theorem box27686_31_gram2605_checked : box27686_31_gram2605.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2603_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2605_run (by decide +kernel)

def box27686_31_gram2603 : Tree 12 := .split 13 0x84a780732173904363724031327043a787a3a371537132717031 1 10 (148073848626440) box27686_31_gram2604 box27686_31_gram2605
private theorem box27686_31_gram2603_checked : box27686_31_gram2603.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2599_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2603_run box27686_31_gram2603_left_eq box27686_31_gram2603_right_eq box27686_31_gram2604_checked box27686_31_gram2605_checked

def box27686_31_gram2599 : Tree 12 := .split 2 0x75a1a471 3 7 (63243988010995) box27686_31_gram2600 box27686_31_gram2603
private theorem box27686_31_gram2599_checked : box27686_31_gram2599.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2593_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2599_run box27686_31_gram2599_left_eq box27686_31_gram2599_right_eq box27686_31_gram2600_checked box27686_31_gram2603_checked

def box27686_31_gram2593 : Tree 12 := .split 3 0x5073705175a1 1 7 (-84797596348971) box27686_31_gram2594 box27686_31_gram2599
private theorem box27686_31_gram2593_checked : box27686_31_gram2593.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2592_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2593_run box27686_31_gram2593_left_eq box27686_31_gram2593_right_eq box27686_31_gram2594_checked box27686_31_gram2599_checked

private def box27686_31_gram2606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2592_right.bind (run row27686Orientation.signs 10 0x87a387a1a341403143a750737051a34175a1a471))).map Grid.toRows)
private def box27686_31_gram2606_run0 : Option (Grid 12) := box27686_31_gram2606_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2606_run0_eq : (box27686_31_gram2592_right.bind (run row27686Orientation.signs 10 0x87a387a1a341403143a750737051a34175a1a471)) = box27686_31_gram2606_run0 := by decide +kernel

private theorem box27686_31_gram2606_run : box27686_31_gram2592_right.bind (run row27686Orientation.signs 10 0x87a387a1a341403143a750737051a34175a1a471) = box27686_31_gram2606_run0 :=
  box27686_31_gram2606_run0_eq

private def box27686_31_gram2606_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2606_run0 0 0 1 7 (-84797596348971) false).map Grid.toRows)
private def box27686_31_gram2606_left : Option (Grid 12) := box27686_31_gram2606_leftRows.map Grid.ofRows
private theorem box27686_31_gram2606_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2606_run0 0 0 1 7 (-84797596348971) false = box27686_31_gram2606_left := by decide +kernel

private def box27686_31_gram2606_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2606_run0 0 0 1 7 (-84797596348971) true).map Grid.toRows)
private def box27686_31_gram2606_right : Option (Grid 12) := box27686_31_gram2606_rightRows.map Grid.ofRows
private theorem box27686_31_gram2606_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2606_run0 0 0 1 7 (-84797596348971) true = box27686_31_gram2606_right := by decide +kernel

private def box27686_31_gram2607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2606_left.bind (run row27686Orientation.signs 32 0x43a761a587a390a3a27321739143a451a34154314031a62132a0a94043a761a5a2732173a45154314031a62132a043a761a590a3a2732173a6536352a45154315273765332a043a7a2736372a3513270a9405371a451a0517051543150314031984084a743a7a675807375a1a4715371327175317031))).map Grid.toRows)
private def box27686_31_gram2607_run0 : Option (Grid 12) := box27686_31_gram2607_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2607_run0_eq : (box27686_31_gram2606_left.bind (run row27686Orientation.signs 32 0x43a761a587a390a3a27321739143a451a34154314031a62132a0a94043a761a5a2732173a45154314031a62132a043a761a590a3a2732173a6536352a45154315273765332a043a7a2736372a3513270a9405371a451a0517051543150314031984084a743a7a675807375a1a4715371327175317031)) = box27686_31_gram2607_run0 := by decide +kernel

private def box27686_31_gram2607_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2607_run0.bind (run row27686Orientation.signs 27 0x43a761a587a390a3a27321739143a451a34154314031a62132a0a94043a761a5a2732173a45154314031a62132a043a761a590a3a273))).map Grid.toRows)
private def box27686_31_gram2607_run32 : Option (Grid 12) := box27686_31_gram2607_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2607_run32_eq : (box27686_31_gram2607_run0.bind (run row27686Orientation.signs 27 0x43a761a587a390a3a27321739143a451a34154314031a62132a0a94043a761a5a2732173a45154314031a62132a043a761a590a3a273)) = box27686_31_gram2607_run32 := by decide +kernel

private theorem box27686_31_gram2607_run : box27686_31_gram2606_left.bind (run row27686Orientation.signs 59 0x43a761a587a390a3a27321739143a451a34154314031a62132a0a94043a761a5a2732173a45154314031a62132a043a761a590a3a2732173a6536352a45154315273765332a043a7a2736372a3513270a9405371a451a0517051543150314031984084a743a7a675807375a1a4715371327175317031) = box27686_31_gram2607_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x43a761a587a390a3a27321739143a451a34154314031a62132a0a94043a761a5a2732173a45154314031a62132a043a761a590a3a2732173a6536352a45154315273765332a043a7a2736372a3513270a9405371a451a0517051543150314031984084a743a7a675807375a1a4715371327175317031 box27686_31_gram2607_run0_eq (box27686_31_gram2607_run32_eq)

private def box27686_31_gram2607_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2607_run32 0 0 3 7 (63243988010995) false).map Grid.toRows)
private def box27686_31_gram2607_left : Option (Grid 12) := box27686_31_gram2607_leftRows.map Grid.ofRows
private theorem box27686_31_gram2607_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2607_run32 0 0 3 7 (63243988010995) false = box27686_31_gram2607_left := by decide +kernel

private def box27686_31_gram2607_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2607_run32 0 0 3 7 (63243988010995) true).map Grid.toRows)
private def box27686_31_gram2607_right : Option (Grid 12) := box27686_31_gram2607_rightRows.map Grid.ofRows
private theorem box27686_31_gram2607_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2607_run32 0 0 3 7 (63243988010995) true = box27686_31_gram2607_right := by decide +kernel

private def box27686_31_gram2608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2607_left.bind (run row27686Orientation.signs 32 0x96b898b69873967186217621974086b996b861a587a38193987382732173914390439671a3414031a6218621762132a0974086b943a761a587a390a381939873a27382732173a073914396714371a451a341543170314031a621762132a0a9409740))).map Grid.toRows)
private def box27686_31_gram2608_run0 : Option (Grid 12) := box27686_31_gram2608_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2608_run0_eq : (box27686_31_gram2607_left.bind (run row27686Orientation.signs 32 0x96b898b69873967186217621974086b996b861a587a38193987382732173914390439671a3414031a6218621762132a0974086b943a761a587a390a381939873a27382732173a073914396714371a451a341543170314031a621762132a0a9409740)) = box27686_31_gram2608_run0 := by decide +kernel

private def box27686_31_gram2608_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2608_run0.bind (run row27686Orientation.signs 17 0x96b898b69873967186217621974086b996b861a587a3819398738273217391439043))).map Grid.toRows)
private def box27686_31_gram2608_run32 : Option (Grid 12) := box27686_31_gram2608_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2608_run32_eq : (box27686_31_gram2608_run0.bind (run row27686Orientation.signs 17 0x96b898b69873967186217621974086b996b861a587a3819398738273217391439043)) = box27686_31_gram2608_run32 := by decide +kernel

private theorem box27686_31_gram2608_run : box27686_31_gram2607_left.bind (run row27686Orientation.signs 49 0x96b898b69873967186217621974086b996b861a587a38193987382732173914390439671a3414031a6218621762132a0974086b943a761a587a390a381939873a27382732173a073914396714371a451a341543170314031a621762132a0a9409740) = box27686_31_gram2608_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x96b898b69873967186217621974086b996b861a587a38193987382732173914390439671a3414031a6218621762132a0974086b943a761a587a390a381939873a27382732173a073914396714371a451a341543170314031a621762132a0a9409740 box27686_31_gram2608_run0_eq (box27686_31_gram2608_run32_eq)

def box27686_31_gram2608 : Tree 12 := .close 49 0x96b898b69873967186217621974086b996b861a587a38193987382732173914390439671a3414031a6218621762132a0974086b943a761a587a390a381939873a27382732173a073914396714371a451a341543170314031a621762132a0a9409740
private theorem box27686_31_gram2608_checked : box27686_31_gram2608.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2607_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2608_run (by decide +kernel)

private def box27686_31_gram2609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2607_right.bind (run row27686Orientation.signs 6 0xa751753171a5753171a57531))).map Grid.toRows)
private def box27686_31_gram2609_run0 : Option (Grid 12) := box27686_31_gram2609_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2609_run0_eq : (box27686_31_gram2607_right.bind (run row27686Orientation.signs 6 0xa751753171a5753171a57531)) = box27686_31_gram2609_run0 := by decide +kernel

private theorem box27686_31_gram2609_run : box27686_31_gram2607_right.bind (run row27686Orientation.signs 6 0xa751753171a5753171a57531) = box27686_31_gram2609_run0 :=
  box27686_31_gram2609_run0_eq

def box27686_31_gram2609 : Tree 12 := .close 6 0xa751753171a5753171a57531
private theorem box27686_31_gram2609_checked : box27686_31_gram2609.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2607_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2609_run (by decide +kernel)

def box27686_31_gram2607 : Tree 12 := .split 59 0x43a761a587a390a3a27321739143a451a34154314031a62132a0a94043a761a5a2732173a45154314031a62132a043a761a590a3a2732173a6536352a45154315273765332a043a7a2736372a3513270a9405371a451a0517051543150314031984084a743a7a675807375a1a4715371327175317031 3 7 (63243988010995) box27686_31_gram2608 box27686_31_gram2609
private theorem box27686_31_gram2607_checked : box27686_31_gram2607.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2606_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2607_run box27686_31_gram2607_left_eq box27686_31_gram2607_right_eq box27686_31_gram2608_checked box27686_31_gram2609_checked

private def box27686_31_gram2610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2606_right.bind (run row27686Orientation.signs 18 0x984084a776a287a132a0a273a051705150314031327043a7a675807375a1a47153717031))).map Grid.toRows)
private def box27686_31_gram2610_run0 : Option (Grid 12) := box27686_31_gram2610_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2610_run0_eq : (box27686_31_gram2606_right.bind (run row27686Orientation.signs 18 0x984084a776a287a132a0a273a051705150314031327043a7a675807375a1a47153717031)) = box27686_31_gram2610_run0 := by decide +kernel

private theorem box27686_31_gram2610_run : box27686_31_gram2606_right.bind (run row27686Orientation.signs 18 0x984084a776a287a132a0a273a051705150314031327043a7a675807375a1a47153717031) = box27686_31_gram2610_run0 :=
  box27686_31_gram2610_run0_eq

private def box27686_31_gram2610_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2610_run0 0 0 3 7 (63243988010995) false).map Grid.toRows)
private def box27686_31_gram2610_left : Option (Grid 12) := box27686_31_gram2610_leftRows.map Grid.ofRows
private theorem box27686_31_gram2610_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2610_run0 0 0 3 7 (63243988010995) false = box27686_31_gram2610_left := by decide +kernel

private def box27686_31_gram2610_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2610_run0 0 0 3 7 (63243988010995) true).map Grid.toRows)
private def box27686_31_gram2610_right : Option (Grid 12) := box27686_31_gram2610_rightRows.map Grid.ofRows
private theorem box27686_31_gram2610_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2610_run0 0 0 3 7 (63243988010995) true = box27686_31_gram2610_right := by decide +kernel

private def box27686_31_gram2611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2610_left.bind (run row27686Orientation.signs 32 0x529696b898b696718621762186b961a59671a621762161a57692a62161a592a381939873a27382735273a65363529571974192a032a0a940974087a352732173914390436372a051a34150314031327043a7a37153717031))).map Grid.toRows)
private def box27686_31_gram2611_run0 : Option (Grid 12) := box27686_31_gram2611_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2611_run0_eq : (box27686_31_gram2610_left.bind (run row27686Orientation.signs 32 0x529696b898b696718621762186b961a59671a621762161a57692a62161a592a381939873a27382735273a65363529571974192a032a0a940974087a352732173914390436372a051a34150314031327043a7a37153717031)) = box27686_31_gram2611_run0 := by decide +kernel

private def box27686_31_gram2611_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2611_run0.bind (run row27686Orientation.signs 12 0x529696b898b696718621762186b961a59671a621762161a5))).map Grid.toRows)
private def box27686_31_gram2611_run32 : Option (Grid 12) := box27686_31_gram2611_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2611_run32_eq : (box27686_31_gram2611_run0.bind (run row27686Orientation.signs 12 0x529696b898b696718621762186b961a59671a621762161a5)) = box27686_31_gram2611_run32 := by decide +kernel

private theorem box27686_31_gram2611_run : box27686_31_gram2610_left.bind (run row27686Orientation.signs 44 0x529696b898b696718621762186b961a59671a621762161a57692a62161a592a381939873a27382735273a65363529571974192a032a0a940974087a352732173914390436372a051a34150314031327043a7a37153717031) = box27686_31_gram2611_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x529696b898b696718621762186b961a59671a621762161a57692a62161a592a381939873a27382735273a65363529571974192a032a0a940974087a352732173914390436372a051a34150314031327043a7a37153717031 box27686_31_gram2611_run0_eq (box27686_31_gram2611_run32_eq)

def box27686_31_gram2611 : Tree 12 := .close 44 0x529696b898b696718621762186b961a59671a621762161a57692a62161a592a381939873a27382735273a65363529571974192a032a0a940974087a352732173914390436372a051a34150314031327043a7a37153717031
private theorem box27686_31_gram2611_checked : box27686_31_gram2611.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2610_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2611_run (by decide +kernel)

private def box27686_31_gram2612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2610_right.bind (run row27686Orientation.signs 32 0x862186b996b898b681939671862186b996b898b661a59671a6218621762186b961a59671a621762161a5a62161a581939873a2738273a621974032a761a587a3a2732173a653914390436352a3414031327043a752736372a3715371327170313270))).map Grid.toRows)
private def box27686_31_gram2612_run0 : Option (Grid 12) := box27686_31_gram2612_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2612_run0_eq : (box27686_31_gram2610_right.bind (run row27686Orientation.signs 32 0x862186b996b898b681939671862186b996b898b661a59671a6218621762186b961a59671a621762161a5a62161a581939873a2738273a621974032a761a587a3a2732173a653914390436352a3414031327043a752736372a3715371327170313270)) = box27686_31_gram2612_run0 := by decide +kernel

private def box27686_31_gram2612_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2612_run0.bind (run row27686Orientation.signs 17 0x862186b996b898b681939671862186b996b898b661a59671a6218621762186b961a5))).map Grid.toRows)
private def box27686_31_gram2612_run32 : Option (Grid 12) := box27686_31_gram2612_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2612_run32_eq : (box27686_31_gram2612_run0.bind (run row27686Orientation.signs 17 0x862186b996b898b681939671862186b996b898b661a59671a6218621762186b961a5)) = box27686_31_gram2612_run32 := by decide +kernel

private theorem box27686_31_gram2612_run : box27686_31_gram2610_right.bind (run row27686Orientation.signs 49 0x862186b996b898b681939671862186b996b898b661a59671a6218621762186b961a59671a621762161a5a62161a581939873a2738273a621974032a761a587a3a2732173a653914390436352a3414031327043a752736372a3715371327170313270) = box27686_31_gram2612_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x862186b996b898b681939671862186b996b898b661a59671a6218621762186b961a59671a621762161a5a62161a581939873a2738273a621974032a761a587a3a2732173a653914390436352a3414031327043a752736372a3715371327170313270 box27686_31_gram2612_run0_eq (box27686_31_gram2612_run32_eq)

def box27686_31_gram2612 : Tree 12 := .close 49 0x862186b996b898b681939671862186b996b898b661a59671a6218621762186b961a59671a621762161a5a62161a581939873a2738273a621974032a761a587a3a2732173a653914390436352a3414031327043a752736372a3715371327170313270
private theorem box27686_31_gram2612_checked : box27686_31_gram2612.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2610_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2612_run (by decide +kernel)

def box27686_31_gram2610 : Tree 12 := .split 18 0x984084a776a287a132a0a273a051705150314031327043a7a675807375a1a47153717031 3 7 (63243988010995) box27686_31_gram2611 box27686_31_gram2612
private theorem box27686_31_gram2610_checked : box27686_31_gram2610.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2606_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2610_run box27686_31_gram2610_left_eq box27686_31_gram2610_right_eq box27686_31_gram2611_checked box27686_31_gram2612_checked

def box27686_31_gram2606 : Tree 12 := .split 10 0x87a387a1a341403143a750737051a34175a1a471 1 7 (-84797596348971) box27686_31_gram2607 box27686_31_gram2610
private theorem box27686_31_gram2606_checked : box27686_31_gram2606.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2592_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2606_run box27686_31_gram2606_left_eq box27686_31_gram2606_right_eq box27686_31_gram2607_checked box27686_31_gram2610_checked

def box27686_31_gram2592 : Tree 12 := .split 2 0x92409731 1 10 (153676122173985) box27686_31_gram2593 box27686_31_gram2606
theorem box27686_31_gram2592_checked : box27686_31_gram2592.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2566_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2592_run box27686_31_gram2592_left_eq box27686_31_gram2592_right_eq box27686_31_gram2593_checked box27686_31_gram2606_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
