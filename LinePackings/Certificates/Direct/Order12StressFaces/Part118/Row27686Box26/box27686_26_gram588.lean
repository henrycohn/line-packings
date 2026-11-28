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
private theorem box27686_26_gram588_run : box27686_26_gram572_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram572_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram572_right

private def box27686_26_gram588_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram572_right 0 0 1 7 (-106910469005981) false).map Grid.toRows)
private def box27686_26_gram588_left : Option (Grid 12) := box27686_26_gram588_leftRows.map Grid.ofRows
private theorem box27686_26_gram588_left_eq : splitChild? row27686Orientation.signs box27686_26_gram572_right 0 0 1 7 (-106910469005981) false = box27686_26_gram588_left := by decide +kernel

private def box27686_26_gram588_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram572_right 0 0 1 7 (-106910469005981) true).map Grid.toRows)
private def box27686_26_gram588_right : Option (Grid 12) := box27686_26_gram588_rightRows.map Grid.ofRows
private theorem box27686_26_gram588_right_eq : splitChild? row27686Orientation.signs box27686_26_gram572_right 0 0 1 7 (-106910469005981) true = box27686_26_gram588_right := by decide +kernel

private def box27686_26_gram589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram588_left.bind (run row27686Orientation.signs 26 0xa94098408493a9839840849390738091987184719740914084a78793807398714031974087a3a0739143a471a371437197417031))).map Grid.toRows)
private def box27686_26_gram589_run0 : Option (Grid 12) := box27686_26_gram589_run0Rows.map Grid.ofRows
private theorem box27686_26_gram589_run0_eq : (box27686_26_gram588_left.bind (run row27686Orientation.signs 26 0xa94098408493a9839840849390738091987184719740914084a78793807398714031974087a3a0739143a471a371437197417031)) = box27686_26_gram589_run0 := by decide +kernel

private theorem box27686_26_gram589_run : box27686_26_gram588_left.bind (run row27686Orientation.signs 26 0xa94098408493a9839840849390738091987184719740914084a78793807398714031974087a3a0739143a471a371437197417031) = box27686_26_gram589_run0 :=
  box27686_26_gram589_run0_eq

private def box27686_26_gram589_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram589_run0 0 0 1 10 (129440497827532) false).map Grid.toRows)
private def box27686_26_gram589_left : Option (Grid 12) := box27686_26_gram589_leftRows.map Grid.ofRows
private theorem box27686_26_gram589_left_eq : splitChild? row27686Orientation.signs box27686_26_gram589_run0 0 0 1 10 (129440497827532) false = box27686_26_gram589_left := by decide +kernel

private def box27686_26_gram589_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram589_run0 0 0 1 10 (129440497827532) true).map Grid.toRows)
private def box27686_26_gram589_right : Option (Grid 12) := box27686_26_gram589_rightRows.map Grid.ofRows
private theorem box27686_26_gram589_right_eq : splitChild? row27686Orientation.signs box27686_26_gram589_run0 0 0 1 10 (129440497827532) true = box27686_26_gram589_right := by decide +kernel

private def box27686_26_gram590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram589_left.bind (run row27686Orientation.signs 32 0xa094a084a98380737051a34187a084a0a490a370a94050a980a7a09490a38793a98380735073a341a041a490a940984090a4a094957497a387a380a3a98375a154a1a471a371a341a041))).map Grid.toRows)
private def box27686_26_gram590_run0 : Option (Grid 12) := box27686_26_gram590_run0Rows.map Grid.ofRows
private theorem box27686_26_gram590_run0_eq : (box27686_26_gram589_left.bind (run row27686Orientation.signs 32 0xa094a084a98380737051a34187a084a0a490a370a94050a980a7a09490a38793a98380735073a341a041a490a940984090a4a094957497a387a380a3a98375a154a1a471a371a341a041)) = box27686_26_gram590_run0 := by decide +kernel

private def box27686_26_gram590_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram590_run0.bind (run row27686Orientation.signs 5 0xa094a084a98380737051))).map Grid.toRows)
private def box27686_26_gram590_run32 : Option (Grid 12) := box27686_26_gram590_run32Rows.map Grid.ofRows
private theorem box27686_26_gram590_run32_eq : (box27686_26_gram590_run0.bind (run row27686Orientation.signs 5 0xa094a084a98380737051)) = box27686_26_gram590_run32 := by decide +kernel

private theorem box27686_26_gram590_run : box27686_26_gram589_left.bind (run row27686Orientation.signs 37 0xa094a084a98380737051a34187a084a0a490a370a94050a980a7a09490a38793a98380735073a341a041a490a940984090a4a094957497a387a380a3a98375a154a1a471a371a341a041) = box27686_26_gram590_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0xa094a084a98380737051a34187a084a0a490a370a94050a980a7a09490a38793a98380735073a341a041a490a940984090a4a094957497a387a380a3a98375a154a1a471a371a341a041 box27686_26_gram590_run0_eq (box27686_26_gram590_run32_eq)

def box27686_26_gram590 : Tree 12 := .close 37 0xa094a084a98380737051a34187a084a0a490a370a94050a980a7a09490a38793a98380735073a341a041a490a940984090a4a094957497a387a380a3a98375a154a1a471a371a341a041
private theorem box27686_26_gram590_checked : box27686_26_gram590.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram589_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram590_run (by decide +kernel)

private def box27686_26_gram591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram589_right.bind (run row27686Orientation.signs 7 0x87a3a341a940974075a1a471a041))).map Grid.toRows)
private def box27686_26_gram591_run0 : Option (Grid 12) := box27686_26_gram591_run0Rows.map Grid.ofRows
private theorem box27686_26_gram591_run0_eq : (box27686_26_gram589_right.bind (run row27686Orientation.signs 7 0x87a3a341a940974075a1a471a041)) = box27686_26_gram591_run0 := by decide +kernel

private theorem box27686_26_gram591_run : box27686_26_gram589_right.bind (run row27686Orientation.signs 7 0x87a3a341a940974075a1a471a041) = box27686_26_gram591_run0 :=
  box27686_26_gram591_run0_eq

private def box27686_26_gram591_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram591_run0 0 0 3 7 (-9372321647120) false).map Grid.toRows)
private def box27686_26_gram591_left : Option (Grid 12) := box27686_26_gram591_leftRows.map Grid.ofRows
private theorem box27686_26_gram591_left_eq : splitChild? row27686Orientation.signs box27686_26_gram591_run0 0 0 3 7 (-9372321647120) false = box27686_26_gram591_left := by decide +kernel

private def box27686_26_gram591_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram591_run0 0 0 3 7 (-9372321647120) true).map Grid.toRows)
private def box27686_26_gram591_right : Option (Grid 12) := box27686_26_gram591_rightRows.map Grid.ofRows
private theorem box27686_26_gram591_right_eq : splitChild? row27686Orientation.signs box27686_26_gram591_run0 0 0 3 7 (-9372321647120) true = box27686_26_gram591_right := by decide +kernel

private def box27686_26_gram592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram591_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b732b3a9a9b8b7a8b375b265b573ba32b732b3a9b2658793b783b573a9409740b3a9b398b7839873a27352739073a04140313270a9409740b398b79497a387a390a38793a9839873a073a371537143717031))).map Grid.toRows)
private def box27686_26_gram592_run0 : Option (Grid 12) := box27686_26_gram592_run0Rows.map Grid.ofRows
private theorem box27686_26_gram592_run0_eq : (box27686_26_gram591_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b732b3a9a9b8b7a8b375b265b573ba32b732b3a9b2658793b783b573a9409740b3a9b398b7839873a27352739073a04140313270a9409740b398b79497a387a390a38793a9839873a073a371537143717031)) = box27686_26_gram592_run0 := by decide +kernel

private def box27686_26_gram592_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram592_run0.bind (run row27686Orientation.signs 13 0x52b6b265b573b273b732b3a9a9b8b7a8b375b265b573ba32b732))).map Grid.toRows)
private def box27686_26_gram592_run32 : Option (Grid 12) := box27686_26_gram592_run32Rows.map Grid.ofRows
private theorem box27686_26_gram592_run32_eq : (box27686_26_gram592_run0.bind (run row27686Orientation.signs 13 0x52b6b265b573b273b732b3a9a9b8b7a8b375b265b573ba32b732)) = box27686_26_gram592_run32 := by decide +kernel

private theorem box27686_26_gram592_run : box27686_26_gram591_left.bind (run row27686Orientation.signs 45 0x52b6b265b573b273b732b3a9a9b8b7a8b375b265b573ba32b732b3a9b2658793b783b573a9409740b3a9b398b7839873a27352739073a04140313270a9409740b398b79497a387a390a38793a9839873a073a371537143717031) = box27686_26_gram592_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x52b6b265b573b273b732b3a9a9b8b7a8b375b265b573ba32b732b3a9b2658793b783b573a9409740b3a9b398b7839873a27352739073a04140313270a9409740b398b79497a387a390a38793a9839873a073a371537143717031 box27686_26_gram592_run0_eq (box27686_26_gram592_run32_eq)

def box27686_26_gram592 : Tree 12 := .close 45 0x52b6b265b573b273b732b3a9a9b8b7a8b375b265b573ba32b732b3a9b2658793b783b573a9409740b3a9b398b7839873a27352739073a04140313270a9409740b398b79497a387a390a38793a9839873a073a371537143717031
private theorem box27686_26_gram592_checked : box27686_26_gram592.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram591_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram592_run (by decide +kernel)

private def box27686_26_gram593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram591_right.bind (run row27686Orientation.signs 32 0xb75475b3b793b493b753b56254a1b281b3a9a9b8b7a8b19852b6b1a5b375b265b2a3b57382738173ba32b732b781b3a9b198b2658793b1939873b573a9409740b3a9b398b794917497a387a3a983b7839873a273527321739073a051a34140313270a9409740b39897a387a390a38793a9839873a0735073a371537143717031))).map Grid.toRows)
private def box27686_26_gram593_run0 : Option (Grid 12) := box27686_26_gram593_run0Rows.map Grid.ofRows
private theorem box27686_26_gram593_run0_eq : (box27686_26_gram591_right.bind (run row27686Orientation.signs 32 0xb75475b3b793b493b753b56254a1b281b3a9a9b8b7a8b19852b6b1a5b375b265b2a3b57382738173ba32b732b781b3a9b198b2658793b1939873b573a9409740b3a9b398b794917497a387a3a983b7839873a273527321739073a051a34140313270a9409740b39897a387a390a38793a9839873a0735073a371537143717031)) = box27686_26_gram593_run0 := by decide +kernel

private def box27686_26_gram593_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram593_run0.bind (run row27686Orientation.signs 32 0xb75475b3b793b493b753b56254a1b281b3a9a9b8b7a8b19852b6b1a5b375b265b2a3b57382738173ba32b732b781b3a9b198b2658793b1939873b573a9409740))).map Grid.toRows)
private def box27686_26_gram593_run32 : Option (Grid 12) := box27686_26_gram593_run32Rows.map Grid.ofRows
private theorem box27686_26_gram593_run32_eq : (box27686_26_gram593_run0.bind (run row27686Orientation.signs 32 0xb75475b3b793b493b753b56254a1b281b3a9a9b8b7a8b19852b6b1a5b375b265b2a3b57382738173ba32b732b781b3a9b198b2658793b1939873b573a9409740)) = box27686_26_gram593_run32 := by decide +kernel

private theorem box27686_26_gram593_run : box27686_26_gram591_right.bind (run row27686Orientation.signs 64 0xb75475b3b793b493b753b56254a1b281b3a9a9b8b7a8b19852b6b1a5b375b265b2a3b57382738173ba32b732b781b3a9b198b2658793b1939873b573a9409740b3a9b398b794917497a387a3a983b7839873a273527321739073a051a34140313270a9409740b39897a387a390a38793a9839873a0735073a371537143717031) = box27686_26_gram593_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0xb75475b3b793b493b753b56254a1b281b3a9a9b8b7a8b19852b6b1a5b375b265b2a3b57382738173ba32b732b781b3a9b198b2658793b1939873b573a9409740b3a9b398b794917497a387a3a983b7839873a273527321739073a051a34140313270a9409740b39897a387a390a38793a9839873a0735073a371537143717031 box27686_26_gram593_run0_eq (box27686_26_gram593_run32_eq)

def box27686_26_gram593 : Tree 12 := .close 64 0xb75475b3b793b493b753b56254a1b281b3a9a9b8b7a8b19852b6b1a5b375b265b2a3b57382738173ba32b732b781b3a9b198b2658793b1939873b573a9409740b3a9b398b794917497a387a3a983b7839873a273527321739073a051a34140313270a9409740b39897a387a390a38793a9839873a0735073a371537143717031
private theorem box27686_26_gram593_checked : box27686_26_gram593.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram591_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram593_run (by decide +kernel)

def box27686_26_gram591 : Tree 12 := .split 7 0x87a3a341a940974075a1a471a041 3 7 (-9372321647120) box27686_26_gram592 box27686_26_gram593
private theorem box27686_26_gram591_checked : box27686_26_gram591.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram589_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram591_run box27686_26_gram591_left_eq box27686_26_gram591_right_eq box27686_26_gram592_checked box27686_26_gram593_checked

def box27686_26_gram589 : Tree 12 := .split 26 0xa94098408493a9839840849390738091987184719740914084a78793807398714031974087a3a0739143a471a371437197417031 1 10 (129440497827532) box27686_26_gram590 box27686_26_gram591
private theorem box27686_26_gram589_checked : box27686_26_gram589.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram588_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram589_run box27686_26_gram589_left_eq box27686_26_gram589_right_eq box27686_26_gram590_checked box27686_26_gram591_checked

private def box27686_26_gram594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram588_right.bind (run row27686Orientation.signs 6 0x983197314031914343717031))).map Grid.toRows)
private def box27686_26_gram594_run0 : Option (Grid 12) := box27686_26_gram594_run0Rows.map Grid.ofRows
private theorem box27686_26_gram594_run0_eq : (box27686_26_gram588_right.bind (run row27686Orientation.signs 6 0x983197314031914343717031)) = box27686_26_gram594_run0 := by decide +kernel

private theorem box27686_26_gram594_run : box27686_26_gram588_right.bind (run row27686Orientation.signs 6 0x983197314031914343717031) = box27686_26_gram594_run0 :=
  box27686_26_gram594_run0_eq

private def box27686_26_gram594_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram594_run0 0 0 1 10 (129440497827532) false).map Grid.toRows)
private def box27686_26_gram594_left : Option (Grid 12) := box27686_26_gram594_leftRows.map Grid.ofRows
private theorem box27686_26_gram594_left_eq : splitChild? row27686Orientation.signs box27686_26_gram594_run0 0 0 1 10 (129440497827532) false = box27686_26_gram594_left := by decide +kernel

private def box27686_26_gram594_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram594_run0 0 0 1 10 (129440497827532) true).map Grid.toRows)
private def box27686_26_gram594_right : Option (Grid 12) := box27686_26_gram594_rightRows.map Grid.ofRows
private theorem box27686_26_gram594_right_eq : splitChild? row27686Orientation.signs box27686_26_gram594_run0 0 0 1 10 (129440497827532) true = box27686_26_gram594_right := by decide +kernel

private def box27686_26_gram595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram594_left.bind (run row27686Orientation.signs 32 0xb265b573b792b7a8b265b573b792ba328741b265b573b792b265b573b39892a3b7839873a27352738471874132709740b398b79481737051503192a0a94087a387938493a98397839873a273507398715371a341a041974087a3a07375a1a471a371))).map Grid.toRows)
private def box27686_26_gram595_run0 : Option (Grid 12) := box27686_26_gram595_run0Rows.map Grid.ofRows
private theorem box27686_26_gram595_run0_eq : (box27686_26_gram594_left.bind (run row27686Orientation.signs 32 0xb265b573b792b7a8b265b573b792ba328741b265b573b792b265b573b39892a3b7839873a27352738471874132709740b398b79481737051503192a0a94087a387938493a98397839873a273507398715371a341a041974087a3a07375a1a471a371)) = box27686_26_gram595_run0 := by decide +kernel

private def box27686_26_gram595_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram595_run0.bind (run row27686Orientation.signs 17 0xb265b573b792b7a8b265b573b792ba328741b265b573b792b265b573b39892a3b783))).map Grid.toRows)
private def box27686_26_gram595_run32 : Option (Grid 12) := box27686_26_gram595_run32Rows.map Grid.ofRows
private theorem box27686_26_gram595_run32_eq : (box27686_26_gram595_run0.bind (run row27686Orientation.signs 17 0xb265b573b792b7a8b265b573b792ba328741b265b573b792b265b573b39892a3b783)) = box27686_26_gram595_run32 := by decide +kernel

private theorem box27686_26_gram595_run : box27686_26_gram594_left.bind (run row27686Orientation.signs 49 0xb265b573b792b7a8b265b573b792ba328741b265b573b792b265b573b39892a3b7839873a27352738471874132709740b398b79481737051503192a0a94087a387938493a98397839873a273507398715371a341a041974087a3a07375a1a471a371) = box27686_26_gram595_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0xb265b573b792b7a8b265b573b792ba328741b265b573b792b265b573b39892a3b7839873a27352738471874132709740b398b79481737051503192a0a94087a387938493a98397839873a273507398715371a341a041974087a3a07375a1a471a371 box27686_26_gram595_run0_eq (box27686_26_gram595_run32_eq)

private def box27686_26_gram595_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram595_run32 0 0 3 7 (-9372321647120) false).map Grid.toRows)
private def box27686_26_gram595_left : Option (Grid 12) := box27686_26_gram595_leftRows.map Grid.ofRows
private theorem box27686_26_gram595_left_eq : splitChild? row27686Orientation.signs box27686_26_gram595_run32 0 0 3 7 (-9372321647120) false = box27686_26_gram595_left := by decide +kernel

private def box27686_26_gram595_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram595_run32 0 0 3 7 (-9372321647120) true).map Grid.toRows)
private def box27686_26_gram595_right : Option (Grid 12) := box27686_26_gram595_rightRows.map Grid.ofRows
private theorem box27686_26_gram595_right_eq : splitChild? row27686Orientation.signs box27686_26_gram595_run32 0 0 3 7 (-9372321647120) true = box27686_26_gram595_right := by decide +kernel

private def box27686_26_gram596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram595_left.bind (run row27686Orientation.signs 22 0x52b6b265b573b2735273b7323270b7a8b398b26598a387a38793a983b5735273b792ba32a371537170313270))).map Grid.toRows)
private def box27686_26_gram596_run0 : Option (Grid 12) := box27686_26_gram596_run0Rows.map Grid.ofRows
private theorem box27686_26_gram596_run0_eq : (box27686_26_gram595_left.bind (run row27686Orientation.signs 22 0x52b6b265b573b2735273b7323270b7a8b398b26598a387a38793a983b5735273b792ba32a371537170313270)) = box27686_26_gram596_run0 := by decide +kernel

private theorem box27686_26_gram596_run : box27686_26_gram595_left.bind (run row27686Orientation.signs 22 0x52b6b265b573b2735273b7323270b7a8b398b26598a387a38793a983b5735273b792ba32a371537170313270) = box27686_26_gram596_run0 :=
  box27686_26_gram596_run0_eq

def box27686_26_gram596 : Tree 12 := .close 22 0x52b6b265b573b2735273b7323270b7a8b398b26598a387a38793a983b5735273b792ba32a371537170313270
private theorem box27686_26_gram596_checked : box27686_26_gram596.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram595_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram596_run (by decide +kernel)

private def box27686_26_gram597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram595_right.bind (run row27686Orientation.signs 16 0x52b6b265b573b2735273b7323270b7a8b39898a387a38793b792ba32a3717031))).map Grid.toRows)
private def box27686_26_gram597_run0 : Option (Grid 12) := box27686_26_gram597_run0Rows.map Grid.ofRows
private theorem box27686_26_gram597_run0_eq : (box27686_26_gram595_right.bind (run row27686Orientation.signs 16 0x52b6b265b573b2735273b7323270b7a8b39898a387a38793b792ba32a3717031)) = box27686_26_gram597_run0 := by decide +kernel

private theorem box27686_26_gram597_run : box27686_26_gram595_right.bind (run row27686Orientation.signs 16 0x52b6b265b573b2735273b7323270b7a8b39898a387a38793b792ba32a3717031) = box27686_26_gram597_run0 :=
  box27686_26_gram597_run0_eq

def box27686_26_gram597 : Tree 12 := .close 16 0x52b6b265b573b2735273b7323270b7a8b39898a387a38793b792ba32a3717031
private theorem box27686_26_gram597_checked : box27686_26_gram597.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram595_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram597_run (by decide +kernel)

def box27686_26_gram595 : Tree 12 := .split 49 0xb265b573b792b7a8b265b573b792ba328741b265b573b792b265b573b39892a3b7839873a27352738471874132709740b398b79481737051503192a0a94087a387938493a98397839873a273507398715371a341a041974087a3a07375a1a471a371 3 7 (-9372321647120) box27686_26_gram596 box27686_26_gram597
private theorem box27686_26_gram595_checked : box27686_26_gram595.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram594_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram595_run box27686_26_gram595_left_eq box27686_26_gram595_right_eq box27686_26_gram596_checked box27686_26_gram597_checked

private def box27686_26_gram598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram594_right.bind (run row27686Orientation.signs 12 0x98408493847198408493807384a787a387a175a1a471a371))).map Grid.toRows)
private def box27686_26_gram598_run0 : Option (Grid 12) := box27686_26_gram598_run0Rows.map Grid.ofRows
private theorem box27686_26_gram598_run0_eq : (box27686_26_gram594_right.bind (run row27686Orientation.signs 12 0x98408493847198408493807384a787a387a175a1a471a371)) = box27686_26_gram598_run0 := by decide +kernel

private theorem box27686_26_gram598_run : box27686_26_gram594_right.bind (run row27686Orientation.signs 12 0x98408493847198408493807384a787a387a175a1a471a371) = box27686_26_gram598_run0 :=
  box27686_26_gram598_run0_eq

private def box27686_26_gram598_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram598_run0 0 0 3 7 (-9372321647120) false).map Grid.toRows)
private def box27686_26_gram598_left : Option (Grid 12) := box27686_26_gram598_leftRows.map Grid.ofRows
private theorem box27686_26_gram598_left_eq : splitChild? row27686Orientation.signs box27686_26_gram598_run0 0 0 3 7 (-9372321647120) false = box27686_26_gram598_left := by decide +kernel

private def box27686_26_gram598_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram598_run0 0 0 3 7 (-9372321647120) true).map Grid.toRows)
private def box27686_26_gram598_right : Option (Grid 12) := box27686_26_gram598_rightRows.map Grid.ofRows
private theorem box27686_26_gram598_right_eq : splitChild? row27686Orientation.signs box27686_26_gram598_run0 0 0 3 7 (-9372321647120) true = box27686_26_gram598_right := by decide +kernel

private def box27686_26_gram599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram598_left.bind (run row27686Orientation.signs 26 0xb783b39887939873827360529740632090a3879352736052503140313270a940974087a3a9835273a073a3715371437170313270))).map Grid.toRows)
private def box27686_26_gram599_run0 : Option (Grid 12) := box27686_26_gram599_run0Rows.map Grid.ofRows
private theorem box27686_26_gram599_run0_eq : (box27686_26_gram598_left.bind (run row27686Orientation.signs 26 0xb783b39887939873827360529740632090a3879352736052503140313270a940974087a3a9835273a073a3715371437170313270)) = box27686_26_gram599_run0 := by decide +kernel

private theorem box27686_26_gram599_run : box27686_26_gram598_left.bind (run row27686Orientation.signs 26 0xb783b39887939873827360529740632090a3879352736052503140313270a940974087a3a9835273a073a3715371437170313270) = box27686_26_gram599_run0 :=
  box27686_26_gram599_run0_eq

private def box27686_26_gram599_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram599_run0 0 0 1 7 (-101251313512863) false).map Grid.toRows)
private def box27686_26_gram599_left : Option (Grid 12) := box27686_26_gram599_leftRows.map Grid.ofRows
private theorem box27686_26_gram599_left_eq : splitChild? row27686Orientation.signs box27686_26_gram599_run0 0 0 1 7 (-101251313512863) false = box27686_26_gram599_left := by decide +kernel

private def box27686_26_gram599_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram599_run0 0 0 1 7 (-101251313512863) true).map Grid.toRows)
private def box27686_26_gram599_right : Option (Grid 12) := box27686_26_gram599_rightRows.map Grid.ofRows
private theorem box27686_26_gram599_right_eq : splitChild? row27686Orientation.signs box27686_26_gram599_run0 0 0 1 7 (-101251313512863) true = box27686_26_gram599_right := by decide +kernel

private def box27686_26_gram600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram599_left.bind (run row27686Orientation.signs 32 0x65b996b895b8b59895b696a59873b5738573a6539562635295718571537187419621862192a0967082703270a9409740a62084a761a5b794917497a387a392a390a380a38493a983a273527381732173a0738073a6537653635275a1a471a371537143717031))).map Grid.toRows)
private def box27686_26_gram600_run0 : Option (Grid 12) := box27686_26_gram600_run0Rows.map Grid.ofRows
private theorem box27686_26_gram600_run0_eq : (box27686_26_gram599_left.bind (run row27686Orientation.signs 32 0x65b996b895b8b59895b696a59873b5738573a6539562635295718571537187419621862192a0967082703270a9409740a62084a761a5b794917497a387a392a390a380a38493a983a273527381732173a0738073a6537653635275a1a471a371537143717031)) = box27686_26_gram600_run0 := by decide +kernel

private def box27686_26_gram600_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram600_run0.bind (run row27686Orientation.signs 19 0x65b996b895b8b59895b696a59873b5738573a6539562635295718571537187419621862192a0))).map Grid.toRows)
private def box27686_26_gram600_run32 : Option (Grid 12) := box27686_26_gram600_run32Rows.map Grid.ofRows
private theorem box27686_26_gram600_run32_eq : (box27686_26_gram600_run0.bind (run row27686Orientation.signs 19 0x65b996b895b8b59895b696a59873b5738573a6539562635295718571537187419621862192a0)) = box27686_26_gram600_run32 := by decide +kernel

private theorem box27686_26_gram600_run : box27686_26_gram599_left.bind (run row27686Orientation.signs 51 0x65b996b895b8b59895b696a59873b5738573a6539562635295718571537187419621862192a0967082703270a9409740a62084a761a5b794917497a387a392a390a380a38493a983a273527381732173a0738073a6537653635275a1a471a371537143717031) = box27686_26_gram600_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x65b996b895b8b59895b696a59873b5738573a6539562635295718571537187419621862192a0967082703270a9409740a62084a761a5b794917497a387a392a390a380a38493a983a273527381732173a0738073a6537653635275a1a471a371537143717031 box27686_26_gram600_run0_eq (box27686_26_gram600_run32_eq)

def box27686_26_gram600 : Tree 12 := .close 51 0x65b996b895b8b59895b696a59873b5738573a6539562635295718571537187419621862192a0967082703270a9409740a62084a761a5b794917497a387a392a390a380a38493a983a273527381732173a0738073a6537653635275a1a471a371537143717031
private theorem box27686_26_gram600_checked : box27686_26_gram600.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram599_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram600_run (by decide +kernel)

private def box27686_26_gram601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram599_right.bind (run row27686Orientation.signs 30 0x845185b995b8b59895b696a39873b5739573857396a18571974061a5a675b79497a387a38493a983a6539143635275a15471a3716371537143717031))).map Grid.toRows)
private def box27686_26_gram601_run0 : Option (Grid 12) := box27686_26_gram601_run0Rows.map Grid.ofRows
private theorem box27686_26_gram601_run0_eq : (box27686_26_gram599_right.bind (run row27686Orientation.signs 30 0x845185b995b8b59895b696a39873b5739573857396a18571974061a5a675b79497a387a38493a983a6539143635275a15471a3716371537143717031)) = box27686_26_gram601_run0 := by decide +kernel

private theorem box27686_26_gram601_run : box27686_26_gram599_right.bind (run row27686Orientation.signs 30 0x845185b995b8b59895b696a39873b5739573857396a18571974061a5a675b79497a387a38493a983a6539143635275a15471a3716371537143717031) = box27686_26_gram601_run0 :=
  box27686_26_gram601_run0_eq

def box27686_26_gram601 : Tree 12 := .close 30 0x845185b995b8b59895b696a39873b5739573857396a18571974061a5a675b79497a387a38493a983a6539143635275a15471a3716371537143717031
private theorem box27686_26_gram601_checked : box27686_26_gram601.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram599_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram601_run (by decide +kernel)

def box27686_26_gram599 : Tree 12 := .split 26 0xb783b39887939873827360529740632090a3879352736052503140313270a940974087a3a9835273a073a3715371437170313270 1 7 (-101251313512863) box27686_26_gram600 box27686_26_gram601
private theorem box27686_26_gram599_checked : box27686_26_gram599.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram598_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram599_run box27686_26_gram599_left_eq box27686_26_gram599_right_eq box27686_26_gram600_checked box27686_26_gram601_checked

private def box27686_26_gram602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram598_right.bind (run row27686Orientation.signs 25 0xb3989873a9409740632087a390a3879352737653605240313270a94097406320a9835273a0735073a3715371437170313270))).map Grid.toRows)
private def box27686_26_gram602_run0 : Option (Grid 12) := box27686_26_gram602_run0Rows.map Grid.ofRows
private theorem box27686_26_gram602_run0_eq : (box27686_26_gram598_right.bind (run row27686Orientation.signs 25 0xb3989873a9409740632087a390a3879352737653605240313270a94097406320a9835273a0735073a3715371437170313270)) = box27686_26_gram602_run0 := by decide +kernel

private theorem box27686_26_gram602_run : box27686_26_gram598_right.bind (run row27686Orientation.signs 25 0xb3989873a9409740632087a390a3879352737653605240313270a94097406320a9835273a0735073a3715371437170313270) = box27686_26_gram602_run0 :=
  box27686_26_gram602_run0_eq

private def box27686_26_gram602_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram602_run0 0 0 1 7 (-101251313512863) false).map Grid.toRows)
private def box27686_26_gram602_left : Option (Grid 12) := box27686_26_gram602_leftRows.map Grid.ofRows
private theorem box27686_26_gram602_left_eq : splitChild? row27686Orientation.signs box27686_26_gram602_run0 0 0 1 7 (-101251313512863) false = box27686_26_gram602_left := by decide +kernel

private def box27686_26_gram602_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram602_run0 0 0 1 7 (-101251313512863) true).map Grid.toRows)
private def box27686_26_gram602_right : Option (Grid 12) := box27686_26_gram602_rightRows.map Grid.ofRows
private theorem box27686_26_gram602_right_eq : splitChild? row27686Orientation.signs box27686_26_gram602_run0 0 0 1 7 (-101251313512863) true = box27686_26_gram602_right := by decide +kernel

private def box27686_26_gram603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram602_left.bind (run row27686Orientation.signs 32 0x529696a55273a653635295715371973192a096703270a9409740a675a094917497a395a392a390a3a983a2735273a07376536072635275a1a471a371637153717031))).map Grid.toRows)
private def box27686_26_gram603_run0 : Option (Grid 12) := box27686_26_gram603_run0Rows.map Grid.ofRows
private theorem box27686_26_gram603_run0_eq : (box27686_26_gram602_left.bind (run row27686Orientation.signs 32 0x529696a55273a653635295715371973192a096703270a9409740a675a094917497a395a392a390a3a983a2735273a07376536072635275a1a471a371637153717031)) = box27686_26_gram603_run0 := by decide +kernel

private def box27686_26_gram603_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram603_run0.bind (run row27686Orientation.signs 1 0x5296))).map Grid.toRows)
private def box27686_26_gram603_run32 : Option (Grid 12) := box27686_26_gram603_run32Rows.map Grid.ofRows
private theorem box27686_26_gram603_run32_eq : (box27686_26_gram603_run0.bind (run row27686Orientation.signs 1 0x5296)) = box27686_26_gram603_run32 := by decide +kernel

private theorem box27686_26_gram603_run : box27686_26_gram602_left.bind (run row27686Orientation.signs 33 0x529696a55273a653635295715371973192a096703270a9409740a675a094917497a395a392a390a3a983a2735273a07376536072635275a1a471a371637153717031) = box27686_26_gram603_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x529696a55273a653635295715371973192a096703270a9409740a675a094917497a395a392a390a3a983a2735273a07376536072635275a1a471a371637153717031 box27686_26_gram603_run0_eq (box27686_26_gram603_run32_eq)

def box27686_26_gram603 : Tree 12 := .close 33 0x529696a55273a653635295715371973192a096703270a9409740a675a094917497a395a392a390a3a983a2735273a07376536072635275a1a471a371637153717031
private theorem box27686_26_gram603_checked : box27686_26_gram603.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram602_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram603_run (by decide +kernel)

private def box27686_26_gram604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram602_right.bind (run row27686Orientation.signs 32 0x85b995b8b59895b698a398739673b5738573b792769263529671957185715371874192a03270a94061a5b794917497a387a390a38493a983a27352738173a073a6537653635275a1a3716371537143717031))).map Grid.toRows)
private def box27686_26_gram604_run0 : Option (Grid 12) := box27686_26_gram604_run0Rows.map Grid.ofRows
private theorem box27686_26_gram604_run0_eq : (box27686_26_gram602_right.bind (run row27686Orientation.signs 32 0x85b995b8b59895b698a398739673b5738573b792769263529671957185715371874192a03270a94061a5b794917497a387a390a38493a983a27352738173a073a6537653635275a1a3716371537143717031)) = box27686_26_gram604_run0 := by decide +kernel

private def box27686_26_gram604_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram604_run0.bind (run row27686Orientation.signs 9 0x85b995b8b59895b698a398739673b5738573))).map Grid.toRows)
private def box27686_26_gram604_run32 : Option (Grid 12) := box27686_26_gram604_run32Rows.map Grid.ofRows
private theorem box27686_26_gram604_run32_eq : (box27686_26_gram604_run0.bind (run row27686Orientation.signs 9 0x85b995b8b59895b698a398739673b5738573)) = box27686_26_gram604_run32 := by decide +kernel

private theorem box27686_26_gram604_run : box27686_26_gram602_right.bind (run row27686Orientation.signs 41 0x85b995b8b59895b698a398739673b5738573b792769263529671957185715371874192a03270a94061a5b794917497a387a390a38493a983a27352738173a073a6537653635275a1a3716371537143717031) = box27686_26_gram604_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x85b995b8b59895b698a398739673b5738573b792769263529671957185715371874192a03270a94061a5b794917497a387a390a38493a983a27352738173a073a6537653635275a1a3716371537143717031 box27686_26_gram604_run0_eq (box27686_26_gram604_run32_eq)

def box27686_26_gram604 : Tree 12 := .close 41 0x85b995b8b59895b698a398739673b5738573b792769263529671957185715371874192a03270a94061a5b794917497a387a390a38493a983a27352738173a073a6537653635275a1a3716371537143717031
private theorem box27686_26_gram604_checked : box27686_26_gram604.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram602_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram604_run (by decide +kernel)

def box27686_26_gram602 : Tree 12 := .split 25 0xb3989873a9409740632087a390a3879352737653605240313270a94097406320a9835273a0735073a3715371437170313270 1 7 (-101251313512863) box27686_26_gram603 box27686_26_gram604
private theorem box27686_26_gram602_checked : box27686_26_gram602.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram598_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram602_run box27686_26_gram602_left_eq box27686_26_gram602_right_eq box27686_26_gram603_checked box27686_26_gram604_checked

def box27686_26_gram598 : Tree 12 := .split 12 0x98408493847198408493807384a787a387a175a1a471a371 3 7 (-9372321647120) box27686_26_gram599 box27686_26_gram602
private theorem box27686_26_gram598_checked : box27686_26_gram598.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram594_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram598_run box27686_26_gram598_left_eq box27686_26_gram598_right_eq box27686_26_gram599_checked box27686_26_gram602_checked

def box27686_26_gram594 : Tree 12 := .split 6 0x983197314031914343717031 1 10 (129440497827532) box27686_26_gram595 box27686_26_gram598
private theorem box27686_26_gram594_checked : box27686_26_gram594.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram588_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram594_run box27686_26_gram594_left_eq box27686_26_gram594_right_eq box27686_26_gram595_checked box27686_26_gram598_checked

def box27686_26_gram588 : Tree 12 := .split 0 0x0 1 7 (-106910469005981) box27686_26_gram589 box27686_26_gram594
theorem box27686_26_gram588_checked : box27686_26_gram588.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram572_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram588_run box27686_26_gram588_left_eq box27686_26_gram588_right_eq box27686_26_gram589_checked box27686_26_gram594_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
