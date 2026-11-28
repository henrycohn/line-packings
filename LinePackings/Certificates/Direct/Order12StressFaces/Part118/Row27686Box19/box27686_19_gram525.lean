module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

/-! # Gram checks for row 27686 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_19_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram524_left.bind (run row27686Orientation.signs 9 0x849340314371a931923075a371a3a0737031))).map Grid.toRows)
private def box27686_19_gram525_run0 : Option (Grid 12) := box27686_19_gram525_run0Rows.map Grid.ofRows
private theorem box27686_19_gram525_run0_eq : (box27686_19_gram524_left.bind (run row27686Orientation.signs 9 0x849340314371a931923075a371a3a0737031)) = box27686_19_gram525_run0 := by decide +kernel

private theorem box27686_19_gram525_run : box27686_19_gram524_left.bind (run row27686Orientation.signs 9 0x849340314371a931923075a371a3a0737031) = box27686_19_gram525_run0 :=
  box27686_19_gram525_run0_eq

private def box27686_19_gram525_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram525_run0 0 0 1 10 (173806113020974) false).map Grid.toRows)
private def box27686_19_gram525_left : Option (Grid 12) := box27686_19_gram525_leftRows.map Grid.ofRows
private theorem box27686_19_gram525_left_eq : splitChild? row27686Orientation.signs box27686_19_gram525_run0 0 0 1 10 (173806113020974) false = box27686_19_gram525_left := by decide +kernel

private def box27686_19_gram525_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram525_run0 0 0 1 10 (173806113020974) true).map Grid.toRows)
private def box27686_19_gram525_right : Option (Grid 12) := box27686_19_gram525_rightRows.map Grid.ofRows
private theorem box27686_19_gram525_right_eq : splitChild? row27686Orientation.signs box27686_19_gram525_run0 0 0 1 10 (173806113020974) true = box27686_19_gram525_right := by decide +kernel

private def box27686_19_gram526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram525_left.bind (run row27686Orientation.signs 12 0x984080a38471a03197a387a381a387a1a341a940a471a031))).map Grid.toRows)
private def box27686_19_gram526_run0 : Option (Grid 12) := box27686_19_gram526_run0Rows.map Grid.ofRows
private theorem box27686_19_gram526_run0_eq : (box27686_19_gram525_left.bind (run row27686Orientation.signs 12 0x984080a38471a03197a387a381a387a1a341a940a471a031)) = box27686_19_gram526_run0 := by decide +kernel

private theorem box27686_19_gram526_run : box27686_19_gram525_left.bind (run row27686Orientation.signs 12 0x984080a38471a03197a387a381a387a1a341a940a471a031) = box27686_19_gram526_run0 :=
  box27686_19_gram526_run0_eq

private def box27686_19_gram526_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram526_run0 0 0 3 7 (-18512424242896) false).map Grid.toRows)
private def box27686_19_gram526_left : Option (Grid 12) := box27686_19_gram526_leftRows.map Grid.ofRows
private theorem box27686_19_gram526_left_eq : splitChild? row27686Orientation.signs box27686_19_gram526_run0 0 0 3 7 (-18512424242896) false = box27686_19_gram526_left := by decide +kernel

private def box27686_19_gram526_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram526_run0 0 0 3 7 (-18512424242896) true).map Grid.toRows)
private def box27686_19_gram526_right : Option (Grid 12) := box27686_19_gram526_rightRows.map Grid.ofRows
private theorem box27686_19_gram526_right_eq : splitChild? row27686Orientation.signs box27686_19_gram526_run0 0 0 3 7 (-18512424242896) true = box27686_19_gram526_right := by decide +kernel

private def box27686_19_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram526_left.bind (run row27686Orientation.signs 32 0xb753b732b532b781537132a0b3a9a9b8b7a8b398b265b193ba83a9739873b573a273527332709740b3a8b398b79497a387a375a3a983b78390839873a0738073914387a175a1a371537143717031974087a375a371a390a370a3))).map Grid.toRows)
private def box27686_19_gram527_run0 : Option (Grid 12) := box27686_19_gram527_run0Rows.map Grid.ofRows
private theorem box27686_19_gram527_run0_eq : (box27686_19_gram526_left.bind (run row27686Orientation.signs 32 0xb753b732b532b781537132a0b3a9a9b8b7a8b398b265b193ba83a9739873b573a273527332709740b3a8b398b79497a387a375a3a983b78390839873a0738073914387a175a1a371537143717031974087a375a371a390a370a3)) = box27686_19_gram527_run0 := by decide +kernel

private def box27686_19_gram527_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram527_run0.bind (run row27686Orientation.signs 13 0xb753b732b532b781537132a0b3a9a9b8b7a8b398b265b193ba83))).map Grid.toRows)
private def box27686_19_gram527_run32 : Option (Grid 12) := box27686_19_gram527_run32Rows.map Grid.ofRows
private theorem box27686_19_gram527_run32_eq : (box27686_19_gram527_run0.bind (run row27686Orientation.signs 13 0xb753b732b532b781537132a0b3a9a9b8b7a8b398b265b193ba83)) = box27686_19_gram527_run32 := by decide +kernel

private theorem box27686_19_gram527_run : box27686_19_gram526_left.bind (run row27686Orientation.signs 45 0xb753b732b532b781537132a0b3a9a9b8b7a8b398b265b193ba83a9739873b573a273527332709740b3a8b398b79497a387a375a3a983b78390839873a0738073914387a175a1a371537143717031974087a375a371a390a370a3) = box27686_19_gram527_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0xb753b732b532b781537132a0b3a9a9b8b7a8b398b265b193ba83a9739873b573a273527332709740b3a8b398b79497a387a375a3a983b78390839873a0738073914387a175a1a371537143717031974087a375a371a390a370a3 box27686_19_gram527_run0_eq (box27686_19_gram527_run32_eq)

def box27686_19_gram527 : Tree 12 := .close 45 0xb753b732b532b781537132a0b3a9a9b8b7a8b398b265b193ba83a9739873b573a273527332709740b3a8b398b79497a387a375a3a983b78390839873a0738073914387a175a1a371537143717031974087a375a371a390a370a3
private theorem box27686_19_gram527_checked : box27686_19_gram527.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram526_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram527_run (by decide +kernel)

private def box27686_19_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram526_right.bind (run row27686Orientation.signs 8 0xb39898733270a940974087a390a37031))).map Grid.toRows)
private def box27686_19_gram528_run0 : Option (Grid 12) := box27686_19_gram528_run0Rows.map Grid.ofRows
private theorem box27686_19_gram528_run0_eq : (box27686_19_gram526_right.bind (run row27686Orientation.signs 8 0xb39898733270a940974087a390a37031)) = box27686_19_gram528_run0 := by decide +kernel

private theorem box27686_19_gram528_run : box27686_19_gram526_right.bind (run row27686Orientation.signs 8 0xb39898733270a940974087a390a37031) = box27686_19_gram528_run0 :=
  box27686_19_gram528_run0_eq

private def box27686_19_gram528_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram528_run0 0 0 1 7 (-105871764795004) false).map Grid.toRows)
private def box27686_19_gram528_left : Option (Grid 12) := box27686_19_gram528_leftRows.map Grid.ofRows
private theorem box27686_19_gram528_left_eq : splitChild? row27686Orientation.signs box27686_19_gram528_run0 0 0 1 7 (-105871764795004) false = box27686_19_gram528_left := by decide +kernel

private def box27686_19_gram528_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram528_run0 0 0 1 7 (-105871764795004) true).map Grid.toRows)
private def box27686_19_gram528_right : Option (Grid 12) := box27686_19_gram528_rightRows.map Grid.ofRows
private theorem box27686_19_gram528_right_eq : splitChild? row27686Orientation.signs box27686_19_gram528_run0 0 0 1 7 (-105871764795004) true = box27686_19_gram528_right := by decide +kernel

private def box27686_19_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram528_left.bind (run row27686Orientation.signs 32 0xb253b562b352b532b3a9a9b8b2a852b6b265b2a3b573527382a1ba81b7815371a940b398b198b79475a390a38793b193a98397839873a2738273917353713270a94097409140b3a887a3a07375a1a471a3717031))).map Grid.toRows)
private def box27686_19_gram529_run0 : Option (Grid 12) := box27686_19_gram529_run0Rows.map Grid.ofRows
private theorem box27686_19_gram529_run0_eq : (box27686_19_gram528_left.bind (run row27686Orientation.signs 32 0xb253b562b352b532b3a9a9b8b2a852b6b265b2a3b573527382a1ba81b7815371a940b398b198b79475a390a38793b193a98397839873a2738273917353713270a94097409140b3a887a3a07375a1a471a3717031)) = box27686_19_gram529_run0 := by decide +kernel

private def box27686_19_gram529_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram529_run0.bind (run row27686Orientation.signs 10 0xb253b562b352b532b3a9a9b8b2a852b6b265b2a3))).map Grid.toRows)
private def box27686_19_gram529_run32 : Option (Grid 12) := box27686_19_gram529_run32Rows.map Grid.ofRows
private theorem box27686_19_gram529_run32_eq : (box27686_19_gram529_run0.bind (run row27686Orientation.signs 10 0xb253b562b352b532b3a9a9b8b2a852b6b265b2a3)) = box27686_19_gram529_run32 := by decide +kernel

private theorem box27686_19_gram529_run : box27686_19_gram528_left.bind (run row27686Orientation.signs 42 0xb253b562b352b532b3a9a9b8b2a852b6b265b2a3b573527382a1ba81b7815371a940b398b198b79475a390a38793b193a98397839873a2738273917353713270a94097409140b3a887a3a07375a1a471a3717031) = box27686_19_gram529_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0xb253b562b352b532b3a9a9b8b2a852b6b265b2a3b573527382a1ba81b7815371a940b398b198b79475a390a38793b193a98397839873a2738273917353713270a94097409140b3a887a3a07375a1a471a3717031 box27686_19_gram529_run0_eq (box27686_19_gram529_run32_eq)

def box27686_19_gram529 : Tree 12 := .close 42 0xb253b562b352b532b3a9a9b8b2a852b6b265b2a3b573527382a1ba81b7815371a940b398b198b79475a390a38793b193a98397839873a2738273917353713270a94097409140b3a887a3a07375a1a471a3717031
private theorem box27686_19_gram529_checked : box27686_19_gram529.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram528_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram529_run (by decide +kernel)

private def box27686_19_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram528_right.bind (run row27686Orientation.signs 32 0x529696739573769263525371632196a092a032a0a9409740632095b8a67575a321a390a3b5738573a27352732173605285a175a1a4715371a341a0315031403132a0a940b7a875a390a350a3ba83a983b783a2735273a173a07387a175a1a471a371537143717031))).map Grid.toRows)
private def box27686_19_gram530_run0 : Option (Grid 12) := box27686_19_gram530_run0Rows.map Grid.ofRows
private theorem box27686_19_gram530_run0_eq : (box27686_19_gram528_right.bind (run row27686Orientation.signs 32 0x529696739573769263525371632196a092a032a0a9409740632095b8a67575a321a390a3b5738573a27352732173605285a175a1a4715371a341a0315031403132a0a940b7a875a390a350a3ba83a983b783a2735273a173a07387a175a1a471a371537143717031)) = box27686_19_gram530_run0 := by decide +kernel

private def box27686_19_gram530_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram530_run0.bind (run row27686Orientation.signs 20 0x529696739573769263525371632196a092a032a0a9409740632095b8a67575a321a390a3b5738573))).map Grid.toRows)
private def box27686_19_gram530_run32 : Option (Grid 12) := box27686_19_gram530_run32Rows.map Grid.ofRows
private theorem box27686_19_gram530_run32_eq : (box27686_19_gram530_run0.bind (run row27686Orientation.signs 20 0x529696739573769263525371632196a092a032a0a9409740632095b8a67575a321a390a3b5738573)) = box27686_19_gram530_run32 := by decide +kernel

private theorem box27686_19_gram530_run : box27686_19_gram528_right.bind (run row27686Orientation.signs 52 0x529696739573769263525371632196a092a032a0a9409740632095b8a67575a321a390a3b5738573a27352732173605285a175a1a4715371a341a0315031403132a0a940b7a875a390a350a3ba83a983b783a2735273a173a07387a175a1a471a371537143717031) = box27686_19_gram530_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x529696739573769263525371632196a092a032a0a9409740632095b8a67575a321a390a3b5738573a27352732173605285a175a1a4715371a341a0315031403132a0a940b7a875a390a350a3ba83a983b783a2735273a173a07387a175a1a471a371537143717031 box27686_19_gram530_run0_eq (box27686_19_gram530_run32_eq)

def box27686_19_gram530 : Tree 12 := .close 52 0x529696739573769263525371632196a092a032a0a9409740632095b8a67575a321a390a3b5738573a27352732173605285a175a1a4715371a341a0315031403132a0a940b7a875a390a350a3ba83a983b783a2735273a173a07387a175a1a471a371537143717031
private theorem box27686_19_gram530_checked : box27686_19_gram530.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram528_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram530_run (by decide +kernel)

def box27686_19_gram528 : Tree 12 := .split 8 0xb39898733270a940974087a390a37031 1 7 (-105871764795004) box27686_19_gram529 box27686_19_gram530
private theorem box27686_19_gram528_checked : box27686_19_gram528.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram526_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram528_run box27686_19_gram528_left_eq box27686_19_gram528_right_eq box27686_19_gram529_checked box27686_19_gram530_checked

def box27686_19_gram526 : Tree 12 := .split 12 0x984080a38471a03197a387a381a387a1a341a940a471a031 3 7 (-18512424242896) box27686_19_gram527 box27686_19_gram528
private theorem box27686_19_gram526_checked : box27686_19_gram526.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram525_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram526_run box27686_19_gram526_left_eq box27686_19_gram526_right_eq box27686_19_gram527_checked box27686_19_gram528_checked

private def box27686_19_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram525_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_19_gram531_run0 : Option (Grid 12) := box27686_19_gram531_run0Rows.map Grid.ofRows
private theorem box27686_19_gram531_run0_eq : (box27686_19_gram525_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_19_gram531_run0 := by decide +kernel

private theorem box27686_19_gram531_run : box27686_19_gram525_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_19_gram531_run0 :=
  box27686_19_gram531_run0_eq

def box27686_19_gram531 : Tree 12 := .close 1 0xa031
private theorem box27686_19_gram531_checked : box27686_19_gram531.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram525_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram531_run (by decide +kernel)

def box27686_19_gram525 : Tree 12 := .split 9 0x849340314371a931923075a371a3a0737031 1 10 (173806113020974) box27686_19_gram526 box27686_19_gram531
theorem box27686_19_gram525_checked : box27686_19_gram525.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram524_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram525_run box27686_19_gram525_left_eq box27686_19_gram525_right_eq box27686_19_gram526_checked box27686_19_gram531_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
