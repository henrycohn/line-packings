module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

/-! # Gram checks for row 27686 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_16_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram396_left.bind (run row27686Orientation.signs 1 0x5073))).map Grid.toRows)
private def box27686_16_gram397_run0 : Option (Grid 12) := box27686_16_gram397_run0Rows.map Grid.ofRows
private theorem box27686_16_gram397_run0_eq : (box27686_16_gram396_left.bind (run row27686Orientation.signs 1 0x5073)) = box27686_16_gram397_run0 := by decide +kernel

private theorem box27686_16_gram397_run : box27686_16_gram396_left.bind (run row27686Orientation.signs 1 0x5073) = box27686_16_gram397_run0 :=
  box27686_16_gram397_run0_eq

private def box27686_16_gram397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram397_run0 0 0 1 10 (149210258988269) false).map Grid.toRows)
private def box27686_16_gram397_left : Option (Grid 12) := box27686_16_gram397_leftRows.map Grid.ofRows
private theorem box27686_16_gram397_left_eq : splitChild? row27686Orientation.signs box27686_16_gram397_run0 0 0 1 10 (149210258988269) false = box27686_16_gram397_left := by decide +kernel

private def box27686_16_gram397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram397_run0 0 0 1 10 (149210258988269) true).map Grid.toRows)
private def box27686_16_gram397_right : Option (Grid 12) := box27686_16_gram397_rightRows.map Grid.ofRows
private theorem box27686_16_gram397_right_eq : splitChild? row27686Orientation.signs box27686_16_gram397_run0 0 0 1 10 (149210258988269) true = box27686_16_gram397_right := by decide +kernel

private def box27686_16_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram397_left.bind (run row27686Orientation.signs 5 0xa940a04187a1a471a051))).map Grid.toRows)
private def box27686_16_gram398_run0 : Option (Grid 12) := box27686_16_gram398_run0Rows.map Grid.ofRows
private theorem box27686_16_gram398_run0_eq : (box27686_16_gram397_left.bind (run row27686Orientation.signs 5 0xa940a04187a1a471a051)) = box27686_16_gram398_run0 := by decide +kernel

private theorem box27686_16_gram398_run : box27686_16_gram397_left.bind (run row27686Orientation.signs 5 0xa940a04187a1a471a051) = box27686_16_gram398_run0 :=
  box27686_16_gram398_run0_eq

private def box27686_16_gram398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram398_run0 0 0 1 7 (-103035995500933) false).map Grid.toRows)
private def box27686_16_gram398_left : Option (Grid 12) := box27686_16_gram398_leftRows.map Grid.ofRows
private theorem box27686_16_gram398_left_eq : splitChild? row27686Orientation.signs box27686_16_gram398_run0 0 0 1 7 (-103035995500933) false = box27686_16_gram398_left := by decide +kernel

private def box27686_16_gram398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram398_run0 0 0 1 7 (-103035995500933) true).map Grid.toRows)
private def box27686_16_gram398_right : Option (Grid 12) := box27686_16_gram398_rightRows.map Grid.ofRows
private theorem box27686_16_gram398_right_eq : splitChild? row27686Orientation.signs box27686_16_gram398_run0 0 0 1 7 (-103035995500933) true = box27686_16_gram398_right := by decide +kernel

private def box27686_16_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram398_left.bind (run row27686Orientation.signs 25 0xa9409073a05150319840974087a38493907380735073987184715371a3414031974084a787a375a1a471a371437197417031))).map Grid.toRows)
private def box27686_16_gram399_run0 : Option (Grid 12) := box27686_16_gram399_run0Rows.map Grid.ofRows
private theorem box27686_16_gram399_run0_eq : (box27686_16_gram398_left.bind (run row27686Orientation.signs 25 0xa9409073a05150319840974087a38493907380735073987184715371a3414031974084a787a375a1a471a371437197417031)) = box27686_16_gram399_run0 := by decide +kernel

private theorem box27686_16_gram399_run : box27686_16_gram398_left.bind (run row27686Orientation.signs 25 0xa9409073a05150319840974087a38493907380735073987184715371a3414031974084a787a375a1a471a371437197417031) = box27686_16_gram399_run0 :=
  box27686_16_gram399_run0_eq

private def box27686_16_gram399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram399_run0 0 0 3 7 (-1977516806376) false).map Grid.toRows)
private def box27686_16_gram399_left : Option (Grid 12) := box27686_16_gram399_leftRows.map Grid.ofRows
private theorem box27686_16_gram399_left_eq : splitChild? row27686Orientation.signs box27686_16_gram399_run0 0 0 3 7 (-1977516806376) false = box27686_16_gram399_left := by decide +kernel

private def box27686_16_gram399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram399_run0 0 0 3 7 (-1977516806376) true).map Grid.toRows)
private def box27686_16_gram399_right : Option (Grid 12) := box27686_16_gram399_rightRows.map Grid.ofRows
private theorem box27686_16_gram399_right_eq : splitChild? row27686Orientation.signs box27686_16_gram399_run0 0 0 3 7 (-1977516806376) true = box27686_16_gram399_right := by decide +kernel

private def box27686_16_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram399_left.bind (run row27686Orientation.signs 21 0x52b6b2a3b573a2735273b79292a032709740b3a9b398b79497a392a3a9839873a273a371537170313270))).map Grid.toRows)
private def box27686_16_gram400_run0 : Option (Grid 12) := box27686_16_gram400_run0Rows.map Grid.ofRows
private theorem box27686_16_gram400_run0_eq : (box27686_16_gram399_left.bind (run row27686Orientation.signs 21 0x52b6b2a3b573a2735273b79292a032709740b3a9b398b79497a392a3a9839873a273a371537170313270)) = box27686_16_gram400_run0 := by decide +kernel

private theorem box27686_16_gram400_run : box27686_16_gram399_left.bind (run row27686Orientation.signs 21 0x52b6b2a3b573a2735273b79292a032709740b3a9b398b79497a392a3a9839873a273a371537170313270) = box27686_16_gram400_run0 :=
  box27686_16_gram400_run0_eq

def box27686_16_gram400 : Tree 12 := .close 21 0x52b6b2a3b573a2735273b79292a032709740b3a9b398b79497a392a3a9839873a273a371537170313270
private theorem box27686_16_gram400_checked : box27686_16_gram400.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram399_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram400_run (by decide +kernel)

private def box27686_16_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram399_right.bind (run row27686Orientation.signs 21 0x52b6b2a3b573a2735273b79292a032709740b3a9b398b79497a392a3a9839873a273a073a37170313270))).map Grid.toRows)
private def box27686_16_gram401_run0 : Option (Grid 12) := box27686_16_gram401_run0Rows.map Grid.ofRows
private theorem box27686_16_gram401_run0_eq : (box27686_16_gram399_right.bind (run row27686Orientation.signs 21 0x52b6b2a3b573a2735273b79292a032709740b3a9b398b79497a392a3a9839873a273a073a37170313270)) = box27686_16_gram401_run0 := by decide +kernel

private theorem box27686_16_gram401_run : box27686_16_gram399_right.bind (run row27686Orientation.signs 21 0x52b6b2a3b573a2735273b79292a032709740b3a9b398b79497a392a3a9839873a273a073a37170313270) = box27686_16_gram401_run0 :=
  box27686_16_gram401_run0_eq

def box27686_16_gram401 : Tree 12 := .close 21 0x52b6b2a3b573a2735273b79292a032709740b3a9b398b79497a392a3a9839873a273a073a37170313270
private theorem box27686_16_gram401_checked : box27686_16_gram401.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram399_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram401_run (by decide +kernel)

def box27686_16_gram399 : Tree 12 := .split 25 0xa9409073a05150319840974087a38493907380735073987184715371a3414031974084a787a375a1a471a371437197417031 3 7 (-1977516806376) box27686_16_gram400 box27686_16_gram401
private theorem box27686_16_gram399_checked : box27686_16_gram399.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram398_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram399_run box27686_16_gram399_left_eq box27686_16_gram399_right_eq box27686_16_gram400_checked box27686_16_gram401_checked

private def box27686_16_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram398_right.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a65363526320879360525031a9409840974087a38493a273527321738073847153719741a3414031327084a798a387a3914387a175a1a471a371637143717031))).map Grid.toRows)
private def box27686_16_gram402_run0 : Option (Grid 12) := box27686_16_gram402_run0Rows.map Grid.ofRows
private theorem box27686_16_gram402_run0_eq : (box27686_16_gram398_right.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a65363526320879360525031a9409840974087a38493a273527321738073847153719741a3414031327084a798a387a3914387a175a1a471a371637143717031)) = box27686_16_gram402_run0 := by decide +kernel

private def box27686_16_gram402_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram402_run0.bind (run row27686Orientation.signs 15 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5))).map Grid.toRows)
private def box27686_16_gram402_run32 : Option (Grid 12) := box27686_16_gram402_run32Rows.map Grid.ofRows
private theorem box27686_16_gram402_run32_eq : (box27686_16_gram402_run0.bind (run row27686Orientation.signs 15 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5)) = box27686_16_gram402_run32 := by decide +kernel

private theorem box27686_16_gram402_run : box27686_16_gram398_right.bind (run row27686Orientation.signs 47 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a65363526320879360525031a9409840974087a38493a273527321738073847153719741a3414031327084a798a387a3914387a175a1a471a371637143717031) = box27686_16_gram402_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a65363526320879360525031a9409840974087a38493a273527321738073847153719741a3414031327084a798a387a3914387a175a1a471a371637143717031 box27686_16_gram402_run0_eq (box27686_16_gram402_run32_eq)

private def box27686_16_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram402_run32 0 0 3 7 (-1977516806376) false).map Grid.toRows)
private def box27686_16_gram402_left : Option (Grid 12) := box27686_16_gram402_leftRows.map Grid.ofRows
private theorem box27686_16_gram402_left_eq : splitChild? row27686Orientation.signs box27686_16_gram402_run32 0 0 3 7 (-1977516806376) false = box27686_16_gram402_left := by decide +kernel

private def box27686_16_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram402_run32 0 0 3 7 (-1977516806376) true).map Grid.toRows)
private def box27686_16_gram402_right : Option (Grid 12) := box27686_16_gram402_rightRows.map Grid.ofRows
private theorem box27686_16_gram402_right_eq : splitChild? row27686Orientation.signs box27686_16_gram402_run32 0 0 3 7 (-1977516806376) true = box27686_16_gram402_right := by decide +kernel

private def box27686_16_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram402_left.bind (run row27686Orientation.signs 32 0x869196818621914086b996b861a581739671a621862186b961a587939873a273827391738173217376929671a62192a03270a940974061a597a387a392a390a38793a9839873a2732173a073765391436352a371537143717031a6213270))).map Grid.toRows)
private def box27686_16_gram403_run0 : Option (Grid 12) := box27686_16_gram403_run0Rows.map Grid.ofRows
private theorem box27686_16_gram403_run0_eq : (box27686_16_gram402_left.bind (run row27686Orientation.signs 32 0x869196818621914086b996b861a581739671a621862186b961a587939873a273827391738173217376929671a62192a03270a940974061a597a387a392a390a38793a9839873a2732173a073765391436352a371537143717031a6213270)) = box27686_16_gram403_run0 := by decide +kernel

private def box27686_16_gram403_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram403_run0.bind (run row27686Orientation.signs 15 0x869196818621914086b996b861a581739671a621862186b961a587939873))).map Grid.toRows)
private def box27686_16_gram403_run32 : Option (Grid 12) := box27686_16_gram403_run32Rows.map Grid.ofRows
private theorem box27686_16_gram403_run32_eq : (box27686_16_gram403_run0.bind (run row27686Orientation.signs 15 0x869196818621914086b996b861a581739671a621862186b961a587939873)) = box27686_16_gram403_run32 := by decide +kernel

private theorem box27686_16_gram403_run : box27686_16_gram402_left.bind (run row27686Orientation.signs 47 0x869196818621914086b996b861a581739671a621862186b961a587939873a273827391738173217376929671a62192a03270a940974061a597a387a392a390a38793a9839873a2732173a073765391436352a371537143717031a6213270) = box27686_16_gram403_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x869196818621914086b996b861a581739671a621862186b961a587939873a273827391738173217376929671a62192a03270a940974061a597a387a392a390a38793a9839873a2732173a073765391436352a371537143717031a6213270 box27686_16_gram403_run0_eq (box27686_16_gram403_run32_eq)

def box27686_16_gram403 : Tree 12 := .close 47 0x869196818621914086b996b861a581739671a621862186b961a587939873a273827391738173217376929671a62192a03270a940974061a597a387a392a390a38793a9839873a2732173a073765391436352a371537143717031a6213270
private theorem box27686_16_gram403_checked : box27686_16_gram403.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram402_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram403_run (by decide +kernel)

private def box27686_16_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram402_right.bind (run row27686Orientation.signs 32 0x96b898b696a598739573956296715371a621862192a0a940974086b996b861a575a392a3a9839873a2738273527391738173217376929671a051a3414031a621862192a03270a9409740914061a597a387a392a390a38793a9839873a27382732173a073507376539143a371537143717031a6213270))).map Grid.toRows)
private def box27686_16_gram404_run0 : Option (Grid 12) := box27686_16_gram404_run0Rows.map Grid.ofRows
private theorem box27686_16_gram404_run0_eq : (box27686_16_gram402_right.bind (run row27686Orientation.signs 32 0x96b898b696a598739573956296715371a621862192a0a940974086b996b861a575a392a3a9839873a2738273527391738173217376929671a051a3414031a621862192a03270a9409740914061a597a387a392a390a38793a9839873a27382732173a073507376539143a371537143717031a6213270)) = box27686_16_gram404_run0 := by decide +kernel

private def box27686_16_gram404_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram404_run0.bind (run row27686Orientation.signs 27 0x96b898b696a598739573956296715371a621862192a0a940974086b996b861a575a392a3a9839873a273827352739173817321737692))).map Grid.toRows)
private def box27686_16_gram404_run32 : Option (Grid 12) := box27686_16_gram404_run32Rows.map Grid.ofRows
private theorem box27686_16_gram404_run32_eq : (box27686_16_gram404_run0.bind (run row27686Orientation.signs 27 0x96b898b696a598739573956296715371a621862192a0a940974086b996b861a575a392a3a9839873a273827352739173817321737692)) = box27686_16_gram404_run32 := by decide +kernel

private theorem box27686_16_gram404_run : box27686_16_gram402_right.bind (run row27686Orientation.signs 59 0x96b898b696a598739573956296715371a621862192a0a940974086b996b861a575a392a3a9839873a2738273527391738173217376929671a051a3414031a621862192a03270a9409740914061a597a387a392a390a38793a9839873a27382732173a073507376539143a371537143717031a6213270) = box27686_16_gram404_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x96b898b696a598739573956296715371a621862192a0a940974086b996b861a575a392a3a9839873a2738273527391738173217376929671a051a3414031a621862192a03270a9409740914061a597a387a392a390a38793a9839873a27382732173a073507376539143a371537143717031a6213270 box27686_16_gram404_run0_eq (box27686_16_gram404_run32_eq)

def box27686_16_gram404 : Tree 12 := .close 59 0x96b898b696a598739573956296715371a621862192a0a940974086b996b861a575a392a3a9839873a2738273527391738173217376929671a051a3414031a621862192a03270a9409740914061a597a387a392a390a38793a9839873a27382732173a073507376539143a371537143717031a6213270
private theorem box27686_16_gram404_checked : box27686_16_gram404.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram402_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram404_run (by decide +kernel)

def box27686_16_gram402 : Tree 12 := .split 47 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a65363526320879360525031a9409840974087a38493a273527321738073847153719741a3414031327084a798a387a3914387a175a1a471a371637143717031 3 7 (-1977516806376) box27686_16_gram403 box27686_16_gram404
private theorem box27686_16_gram402_checked : box27686_16_gram402.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram398_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram402_run box27686_16_gram402_left_eq box27686_16_gram402_right_eq box27686_16_gram403_checked box27686_16_gram404_checked

def box27686_16_gram398 : Tree 12 := .split 5 0xa940a04187a1a471a051 1 7 (-103035995500933) box27686_16_gram399 box27686_16_gram402
private theorem box27686_16_gram398_checked : box27686_16_gram398.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram397_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram398_run box27686_16_gram398_left_eq box27686_16_gram398_right_eq box27686_16_gram399_checked box27686_16_gram402_checked

private def box27686_16_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram397_right.bind (run row27686Orientation.signs 15 0x8493a94098a387a380a3a341a041a94084a787a387a1a471a051a341a041))).map Grid.toRows)
private def box27686_16_gram405_run0 : Option (Grid 12) := box27686_16_gram405_run0Rows.map Grid.ofRows
private theorem box27686_16_gram405_run0_eq : (box27686_16_gram397_right.bind (run row27686Orientation.signs 15 0x8493a94098a387a380a3a341a041a94084a787a387a1a471a051a341a041)) = box27686_16_gram405_run0 := by decide +kernel

private theorem box27686_16_gram405_run : box27686_16_gram397_right.bind (run row27686Orientation.signs 15 0x8493a94098a387a380a3a341a041a94084a787a387a1a471a051a341a041) = box27686_16_gram405_run0 :=
  box27686_16_gram405_run0_eq

private def box27686_16_gram405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram405_run0 0 0 1 7 (-103035995500933) false).map Grid.toRows)
private def box27686_16_gram405_left : Option (Grid 12) := box27686_16_gram405_leftRows.map Grid.ofRows
private theorem box27686_16_gram405_left_eq : splitChild? row27686Orientation.signs box27686_16_gram405_run0 0 0 1 7 (-103035995500933) false = box27686_16_gram405_left := by decide +kernel

private def box27686_16_gram405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram405_run0 0 0 1 7 (-103035995500933) true).map Grid.toRows)
private def box27686_16_gram405_right : Option (Grid 12) := box27686_16_gram405_rightRows.map Grid.ofRows
private theorem box27686_16_gram405_right_eq : splitChild? row27686Orientation.signs box27686_16_gram405_run0 0 0 1 7 (-103035995500933) true = box27686_16_gram405_right := by decide +kernel

private def box27686_16_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram405_left.bind (run row27686Orientation.signs 17 0x9740b39887a387939873a3414031984097408073507375a1a4718471437197417031))).map Grid.toRows)
private def box27686_16_gram406_run0 : Option (Grid 12) := box27686_16_gram406_run0Rows.map Grid.ofRows
private theorem box27686_16_gram406_run0_eq : (box27686_16_gram405_left.bind (run row27686Orientation.signs 17 0x9740b39887a387939873a3414031984097408073507375a1a4718471437197417031)) = box27686_16_gram406_run0 := by decide +kernel

private theorem box27686_16_gram406_run : box27686_16_gram405_left.bind (run row27686Orientation.signs 17 0x9740b39887a387939873a3414031984097408073507375a1a4718471437197417031) = box27686_16_gram406_run0 :=
  box27686_16_gram406_run0_eq

private def box27686_16_gram406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram406_run0 0 0 3 7 (-1977516806376) false).map Grid.toRows)
private def box27686_16_gram406_left : Option (Grid 12) := box27686_16_gram406_leftRows.map Grid.ofRows
private theorem box27686_16_gram406_left_eq : splitChild? row27686Orientation.signs box27686_16_gram406_run0 0 0 3 7 (-1977516806376) false = box27686_16_gram406_left := by decide +kernel

private def box27686_16_gram406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram406_run0 0 0 3 7 (-1977516806376) true).map Grid.toRows)
private def box27686_16_gram406_right : Option (Grid 12) := box27686_16_gram406_rightRows.map Grid.ofRows
private theorem box27686_16_gram406_right_eq : splitChild? row27686Orientation.signs box27686_16_gram406_run0 0 0 3 7 (-1977516806376) true = box27686_16_gram406_right := by decide +kernel

private def box27686_16_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram406_left.bind (run row27686Orientation.signs 32 0x7052753252b6b2a3b573ba81b7815031b398b198b375b7948793b193b78397839873a2735273917381735371327097409140b39887a375a387939873a37153717031))).map Grid.toRows)
private def box27686_16_gram407_run0 : Option (Grid 12) := box27686_16_gram407_run0Rows.map Grid.ofRows
private theorem box27686_16_gram407_run0_eq : (box27686_16_gram406_left.bind (run row27686Orientation.signs 32 0x7052753252b6b2a3b573ba81b7815031b398b198b375b7948793b193b78397839873a2735273917381735371327097409140b39887a375a387939873a37153717031)) = box27686_16_gram407_run0 := by decide +kernel

private def box27686_16_gram407_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram407_run0.bind (run row27686Orientation.signs 1 0x7052))).map Grid.toRows)
private def box27686_16_gram407_run32 : Option (Grid 12) := box27686_16_gram407_run32Rows.map Grid.ofRows
private theorem box27686_16_gram407_run32_eq : (box27686_16_gram407_run0.bind (run row27686Orientation.signs 1 0x7052)) = box27686_16_gram407_run32 := by decide +kernel

private theorem box27686_16_gram407_run : box27686_16_gram406_left.bind (run row27686Orientation.signs 33 0x7052753252b6b2a3b573ba81b7815031b398b198b375b7948793b193b78397839873a2735273917381735371327097409140b39887a375a387939873a37153717031) = box27686_16_gram407_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x7052753252b6b2a3b573ba81b7815031b398b198b375b7948793b193b78397839873a2735273917381735371327097409140b39887a375a387939873a37153717031 box27686_16_gram407_run0_eq (box27686_16_gram407_run32_eq)

def box27686_16_gram407 : Tree 12 := .close 33 0x7052753252b6b2a3b573ba81b7815031b398b198b375b7948793b193b78397839873a2735273917381735371327097409140b39887a375a387939873a37153717031
private theorem box27686_16_gram407_checked : box27686_16_gram407.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram406_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram407_run (by decide +kernel)

private def box27686_16_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram406_right.bind (run row27686Orientation.signs 32 0xb253b562b352b532b3a9a9b8b2a852b6b265b2a3b5738273ba32a940b398b265b7948793b78397839873b573a2735273a051a3415031403132709740b398b79487a375a38793b783978398739073537143717031))).map Grid.toRows)
private def box27686_16_gram408_run0 : Option (Grid 12) := box27686_16_gram408_run0Rows.map Grid.ofRows
private theorem box27686_16_gram408_run0_eq : (box27686_16_gram406_right.bind (run row27686Orientation.signs 32 0xb253b562b352b532b3a9a9b8b2a852b6b265b2a3b5738273ba32a940b398b265b7948793b78397839873b573a2735273a051a3415031403132709740b398b79487a375a38793b783978398739073537143717031)) = box27686_16_gram408_run0 := by decide +kernel

private def box27686_16_gram408_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram408_run0.bind (run row27686Orientation.signs 10 0xb253b562b352b532b3a9a9b8b2a852b6b265b2a3))).map Grid.toRows)
private def box27686_16_gram408_run32 : Option (Grid 12) := box27686_16_gram408_run32Rows.map Grid.ofRows
private theorem box27686_16_gram408_run32_eq : (box27686_16_gram408_run0.bind (run row27686Orientation.signs 10 0xb253b562b352b532b3a9a9b8b2a852b6b265b2a3)) = box27686_16_gram408_run32 := by decide +kernel

private theorem box27686_16_gram408_run : box27686_16_gram406_right.bind (run row27686Orientation.signs 42 0xb253b562b352b532b3a9a9b8b2a852b6b265b2a3b5738273ba32a940b398b265b7948793b78397839873b573a2735273a051a3415031403132709740b398b79487a375a38793b783978398739073537143717031) = box27686_16_gram408_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0xb253b562b352b532b3a9a9b8b2a852b6b265b2a3b5738273ba32a940b398b265b7948793b78397839873b573a2735273a051a3415031403132709740b398b79487a375a38793b783978398739073537143717031 box27686_16_gram408_run0_eq (box27686_16_gram408_run32_eq)

def box27686_16_gram408 : Tree 12 := .close 42 0xb253b562b352b532b3a9a9b8b2a852b6b265b2a3b5738273ba32a940b398b265b7948793b78397839873b573a2735273a051a3415031403132709740b398b79487a375a38793b783978398739073537143717031
private theorem box27686_16_gram408_checked : box27686_16_gram408.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram406_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram408_run (by decide +kernel)

def box27686_16_gram406 : Tree 12 := .split 17 0x9740b39887a387939873a3414031984097408073507375a1a4718471437197417031 3 7 (-1977516806376) box27686_16_gram407 box27686_16_gram408
private theorem box27686_16_gram406_checked : box27686_16_gram406.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram405_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram406_run box27686_16_gram406_left_eq box27686_16_gram406_right_eq box27686_16_gram407_checked box27686_16_gram408_checked

private def box27686_16_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram405_right.bind (run row27686Orientation.signs 32 0x61a576a2a62161a5a62161a5a621974061a5a621914061a590a3a621a94061a5a6536352a05150316320a675605282a187a375a3a2735273217350735371a34140313270984097a375a384938073914375a1a4718471a371437170319840))).map Grid.toRows)
private def box27686_16_gram409_run0 : Option (Grid 12) := box27686_16_gram409_run0Rows.map Grid.ofRows
private theorem box27686_16_gram409_run0_eq : (box27686_16_gram405_right.bind (run row27686Orientation.signs 32 0x61a576a2a62161a5a62161a5a621974061a5a621914061a590a3a621a94061a5a6536352a05150316320a675605282a187a375a3a2735273217350735371a34140313270984097a375a384938073914375a1a4718471a371437170319840)) = box27686_16_gram409_run0 := by decide +kernel

private def box27686_16_gram409_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram409_run0.bind (run row27686Orientation.signs 15 0x61a576a2a62161a5a62161a5a621974061a5a621914061a590a3a621a940))).map Grid.toRows)
private def box27686_16_gram409_run32 : Option (Grid 12) := box27686_16_gram409_run32Rows.map Grid.ofRows
private theorem box27686_16_gram409_run32_eq : (box27686_16_gram409_run0.bind (run row27686Orientation.signs 15 0x61a576a2a62161a5a62161a5a621974061a5a621914061a590a3a621a940)) = box27686_16_gram409_run32 := by decide +kernel

private theorem box27686_16_gram409_run : box27686_16_gram405_right.bind (run row27686Orientation.signs 47 0x61a576a2a62161a5a62161a5a621974061a5a621914061a590a3a621a94061a5a6536352a05150316320a675605282a187a375a3a2735273217350735371a34140313270984097a375a384938073914375a1a4718471a371437170319840) = box27686_16_gram409_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x61a576a2a62161a5a62161a5a621974061a5a621914061a590a3a621a94061a5a6536352a05150316320a675605282a187a375a3a2735273217350735371a34140313270984097a375a384938073914375a1a4718471a371437170319840 box27686_16_gram409_run0_eq (box27686_16_gram409_run32_eq)

private def box27686_16_gram409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram409_run32 0 0 3 7 (-1977516806376) false).map Grid.toRows)
private def box27686_16_gram409_left : Option (Grid 12) := box27686_16_gram409_leftRows.map Grid.ofRows
private theorem box27686_16_gram409_left_eq : splitChild? row27686Orientation.signs box27686_16_gram409_run32 0 0 3 7 (-1977516806376) false = box27686_16_gram409_left := by decide +kernel

private def box27686_16_gram409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram409_run32 0 0 3 7 (-1977516806376) true).map Grid.toRows)
private def box27686_16_gram409_right : Option (Grid 12) := box27686_16_gram409_rightRows.map Grid.ofRows
private theorem box27686_16_gram409_right_eq : splitChild? row27686Orientation.signs box27686_16_gram409_run32 0 0 3 7 (-1977516806376) true = box27686_16_gram409_right := by decide +kernel

private def box27686_16_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram409_left.bind (run row27686Orientation.signs 32 0x7693967397537692637297629562769196816371862192a0a9409740914086b996b861a592a390a397839873a2738273527391738173217396715371a0514031a621862192a03270a940974086b961a5a67587a375a390a38793a9839873a27382732173a073507391439671a371537143717031a6213270))).map Grid.toRows)
private def box27686_16_gram410_run0 : Option (Grid 12) := box27686_16_gram410_run0Rows.map Grid.ofRows
private theorem box27686_16_gram410_run0_eq : (box27686_16_gram409_left.bind (run row27686Orientation.signs 32 0x7693967397537692637297629562769196816371862192a0a9409740914086b996b861a592a390a397839873a2738273527391738173217396715371a0514031a621862192a03270a940974086b961a5a67587a375a390a38793a9839873a27382732173a073507391439671a371537143717031a6213270)) = box27686_16_gram410_run0 := by decide +kernel

private def box27686_16_gram410_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram410_run0.bind (run row27686Orientation.signs 28 0x7693967397537692637297629562769196816371862192a0a9409740914086b996b861a592a390a397839873a27382735273917381732173))).map Grid.toRows)
private def box27686_16_gram410_run32 : Option (Grid 12) := box27686_16_gram410_run32Rows.map Grid.ofRows
private theorem box27686_16_gram410_run32_eq : (box27686_16_gram410_run0.bind (run row27686Orientation.signs 28 0x7693967397537692637297629562769196816371862192a0a9409740914086b996b861a592a390a397839873a27382735273917381732173)) = box27686_16_gram410_run32 := by decide +kernel

private theorem box27686_16_gram410_run : box27686_16_gram409_left.bind (run row27686Orientation.signs 60 0x7693967397537692637297629562769196816371862192a0a9409740914086b996b861a592a390a397839873a2738273527391738173217396715371a0514031a621862192a03270a940974086b961a5a67587a375a390a38793a9839873a27382732173a073507391439671a371537143717031a6213270) = box27686_16_gram410_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x7693967397537692637297629562769196816371862192a0a9409740914086b996b861a592a390a397839873a2738273527391738173217396715371a0514031a621862192a03270a940974086b961a5a67587a375a390a38793a9839873a27382732173a073507391439671a371537143717031a6213270 box27686_16_gram410_run0_eq (box27686_16_gram410_run32_eq)

def box27686_16_gram410 : Tree 12 := .close 60 0x7693967397537692637297629562769196816371862192a0a9409740914086b996b861a592a390a397839873a2738273527391738173217396715371a0514031a621862192a03270a940974086b961a5a67587a375a390a38793a9839873a27382732173a073507391439671a371537143717031a6213270
private theorem box27686_16_gram410_checked : box27686_16_gram410.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram409_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram410_run (by decide +kernel)

private def box27686_16_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram409_right.bind (run row27686Orientation.signs 32 0x769396737692637297627691967192a0a9409740914096b861a590a397839873a273a07376a2a3414031a62186213270a940974086b987a39873a27382732173a073914396716371437170313270))).map Grid.toRows)
private def box27686_16_gram411_run0 : Option (Grid 12) := box27686_16_gram411_run0Rows.map Grid.ofRows
private theorem box27686_16_gram411_run0_eq : (box27686_16_gram409_right.bind (run row27686Orientation.signs 32 0x769396737692637297627691967192a0a9409740914096b861a590a397839873a273a07376a2a3414031a62186213270a940974086b987a39873a27382732173a073914396716371437170313270)) = box27686_16_gram411_run0 := by decide +kernel

private def box27686_16_gram411_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram411_run0.bind (run row27686Orientation.signs 7 0x7693967376926372976276919671))).map Grid.toRows)
private def box27686_16_gram411_run32 : Option (Grid 12) := box27686_16_gram411_run32Rows.map Grid.ofRows
private theorem box27686_16_gram411_run32_eq : (box27686_16_gram411_run0.bind (run row27686Orientation.signs 7 0x7693967376926372976276919671)) = box27686_16_gram411_run32 := by decide +kernel

private theorem box27686_16_gram411_run : box27686_16_gram409_right.bind (run row27686Orientation.signs 39 0x769396737692637297627691967192a0a9409740914096b861a590a397839873a273a07376a2a3414031a62186213270a940974086b987a39873a27382732173a073914396716371437170313270) = box27686_16_gram411_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x769396737692637297627691967192a0a9409740914096b861a590a397839873a273a07376a2a3414031a62186213270a940974086b987a39873a27382732173a073914396716371437170313270 box27686_16_gram411_run0_eq (box27686_16_gram411_run32_eq)

def box27686_16_gram411 : Tree 12 := .close 39 0x769396737692637297627691967192a0a9409740914096b861a590a397839873a273a07376a2a3414031a62186213270a940974086b987a39873a27382732173a073914396716371437170313270
private theorem box27686_16_gram411_checked : box27686_16_gram411.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram409_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram411_run (by decide +kernel)

def box27686_16_gram409 : Tree 12 := .split 47 0x61a576a2a62161a5a62161a5a621974061a5a621914061a590a3a621a94061a5a6536352a05150316320a675605282a187a375a3a2735273217350735371a34140313270984097a375a384938073914375a1a4718471a371437170319840 3 7 (-1977516806376) box27686_16_gram410 box27686_16_gram411
private theorem box27686_16_gram409_checked : box27686_16_gram409.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram405_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram409_run box27686_16_gram409_left_eq box27686_16_gram409_right_eq box27686_16_gram410_checked box27686_16_gram411_checked

def box27686_16_gram405 : Tree 12 := .split 15 0x8493a94098a387a380a3a341a041a94084a787a387a1a471a051a341a041 1 7 (-103035995500933) box27686_16_gram406 box27686_16_gram409
private theorem box27686_16_gram405_checked : box27686_16_gram405.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram397_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram405_run box27686_16_gram405_left_eq box27686_16_gram405_right_eq box27686_16_gram406_checked box27686_16_gram409_checked

def box27686_16_gram397 : Tree 12 := .split 1 0x5073 1 10 (149210258988269) box27686_16_gram398 box27686_16_gram405
theorem box27686_16_gram397_checked : box27686_16_gram397.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram396_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram397_run box27686_16_gram397_left_eq box27686_16_gram397_right_eq box27686_16_gram398_checked box27686_16_gram405_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
