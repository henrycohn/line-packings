module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

/-! # Gram checks for row 27686 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_20_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram460_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_20_gram461_run0 : Option (Grid 12) := box27686_20_gram461_run0Rows.map Grid.ofRows
private theorem box27686_20_gram461_run0_eq : (box27686_20_gram460_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_20_gram461_run0 := by decide +kernel

private theorem box27686_20_gram461_run : box27686_20_gram460_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_20_gram461_run0 :=
  box27686_20_gram461_run0_eq

private def box27686_20_gram461_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram461_run0 0 0 3 7 (5707186192698) false).map Grid.toRows)
private def box27686_20_gram461_left : Option (Grid 12) := box27686_20_gram461_leftRows.map Grid.ofRows
private theorem box27686_20_gram461_left_eq : splitChild? row27686Orientation.signs box27686_20_gram461_run0 0 0 3 7 (5707186192698) false = box27686_20_gram461_left := by decide +kernel

private def box27686_20_gram461_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram461_run0 0 0 3 7 (5707186192698) true).map Grid.toRows)
private def box27686_20_gram461_right : Option (Grid 12) := box27686_20_gram461_rightRows.map Grid.ofRows
private theorem box27686_20_gram461_right_eq : splitChild? row27686Orientation.signs box27686_20_gram461_run0 0 0 3 7 (5707186192698) true = box27686_20_gram461_right := by decide +kernel

private def box27686_20_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram461_left.bind (run row27686Orientation.signs 2 0x91434371))).map Grid.toRows)
private def box27686_20_gram462_run0 : Option (Grid 12) := box27686_20_gram462_run0Rows.map Grid.ofRows
private theorem box27686_20_gram462_run0_eq : (box27686_20_gram461_left.bind (run row27686Orientation.signs 2 0x91434371)) = box27686_20_gram462_run0 := by decide +kernel

private theorem box27686_20_gram462_run : box27686_20_gram461_left.bind (run row27686Orientation.signs 2 0x91434371) = box27686_20_gram462_run0 :=
  box27686_20_gram462_run0_eq

private def box27686_20_gram462_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram462_run0 0 0 1 7 (-104582511931713) false).map Grid.toRows)
private def box27686_20_gram462_left : Option (Grid 12) := box27686_20_gram462_leftRows.map Grid.ofRows
private theorem box27686_20_gram462_left_eq : splitChild? row27686Orientation.signs box27686_20_gram462_run0 0 0 1 7 (-104582511931713) false = box27686_20_gram462_left := by decide +kernel

private def box27686_20_gram462_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram462_run0 0 0 1 7 (-104582511931713) true).map Grid.toRows)
private def box27686_20_gram462_right : Option (Grid 12) := box27686_20_gram462_rightRows.map Grid.ofRows
private theorem box27686_20_gram462_right_eq : splitChild? row27686Orientation.signs box27686_20_gram462_run0 0 0 1 7 (-104582511931713) true = box27686_20_gram462_right := by decide +kernel

private def box27686_20_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram462_left.bind (run row27686Orientation.signs 24 0xb78387939840974090738471974084a797a387938493a983807398714031a940974087a3a073a471a371437197417031))).map Grid.toRows)
private def box27686_20_gram463_run0 : Option (Grid 12) := box27686_20_gram463_run0Rows.map Grid.ofRows
private theorem box27686_20_gram463_run0_eq : (box27686_20_gram462_left.bind (run row27686Orientation.signs 24 0xb78387939840974090738471974084a797a387938493a983807398714031a940974087a3a073a471a371437197417031)) = box27686_20_gram463_run0 := by decide +kernel

private theorem box27686_20_gram463_run : box27686_20_gram462_left.bind (run row27686Orientation.signs 24 0xb78387939840974090738471974084a797a387938493a983807398714031a940974087a3a073a471a371437197417031) = box27686_20_gram463_run0 :=
  box27686_20_gram463_run0_eq

private def box27686_20_gram463_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram463_run0 0 0 1 10 (127490167093844) false).map Grid.toRows)
private def box27686_20_gram463_left : Option (Grid 12) := box27686_20_gram463_leftRows.map Grid.ofRows
private theorem box27686_20_gram463_left_eq : splitChild? row27686Orientation.signs box27686_20_gram463_run0 0 0 1 10 (127490167093844) false = box27686_20_gram463_left := by decide +kernel

private def box27686_20_gram463_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram463_run0 0 0 1 10 (127490167093844) true).map Grid.toRows)
private def box27686_20_gram463_right : Option (Grid 12) := box27686_20_gram463_rightRows.map Grid.ofRows
private theorem box27686_20_gram463_right_eq : splitChild? row27686Orientation.signs box27686_20_gram463_run0 0 0 1 10 (127490167093844) true = box27686_20_gram463_right := by decide +kernel

private def box27686_20_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram463_left.bind (run row27686Orientation.signs 5 0xa094a983a471a371a341))).map Grid.toRows)
private def box27686_20_gram464_run0 : Option (Grid 12) := box27686_20_gram464_run0Rows.map Grid.ofRows
private theorem box27686_20_gram464_run0_eq : (box27686_20_gram463_left.bind (run row27686Orientation.signs 5 0xa094a983a471a371a341)) = box27686_20_gram464_run0 := by decide +kernel

private theorem box27686_20_gram464_run : box27686_20_gram463_left.bind (run row27686Orientation.signs 5 0xa094a983a471a371a341) = box27686_20_gram464_run0 :=
  box27686_20_gram464_run0_eq

def box27686_20_gram464 : Tree 12 := .close 5 0xa094a983a471a371a341
private theorem box27686_20_gram464_checked : box27686_20_gram464.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram463_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram464_run (by decide +kernel)

private def box27686_20_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram463_right.bind (run row27686Orientation.signs 32 0x85b985a995b8b59895a498a3a983b5739573857354a195718571a341a490a940b398b794a094917497a387a3a9839873817390735371a341a041a49097a387a3a98375a1a471a371a041))).map Grid.toRows)
private def box27686_20_gram465_run0 : Option (Grid 12) := box27686_20_gram465_run0Rows.map Grid.ofRows
private theorem box27686_20_gram465_run0_eq : (box27686_20_gram463_right.bind (run row27686Orientation.signs 32 0x85b985a995b8b59895a498a3a983b5739573857354a195718571a341a490a940b398b794a094917497a387a3a9839873817390735371a341a041a49097a387a3a98375a1a471a371a041)) = box27686_20_gram465_run0 := by decide +kernel

private def box27686_20_gram465_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram465_run0.bind (run row27686Orientation.signs 5 0x85b985a995b8b59895a4))).map Grid.toRows)
private def box27686_20_gram465_run32 : Option (Grid 12) := box27686_20_gram465_run32Rows.map Grid.ofRows
private theorem box27686_20_gram465_run32_eq : (box27686_20_gram465_run0.bind (run row27686Orientation.signs 5 0x85b985a995b8b59895a4)) = box27686_20_gram465_run32 := by decide +kernel

private theorem box27686_20_gram465_run : box27686_20_gram463_right.bind (run row27686Orientation.signs 37 0x85b985a995b8b59895a498a3a983b5739573857354a195718571a341a490a940b398b794a094917497a387a3a9839873817390735371a341a041a49097a387a3a98375a1a471a371a041) = box27686_20_gram465_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x85b985a995b8b59895a498a3a983b5739573857354a195718571a341a490a940b398b794a094917497a387a3a9839873817390735371a341a041a49097a387a3a98375a1a471a371a041 box27686_20_gram465_run0_eq (box27686_20_gram465_run32_eq)

def box27686_20_gram465 : Tree 12 := .close 37 0x85b985a995b8b59895a498a3a983b5739573857354a195718571a341a490a940b398b794a094917497a387a3a9839873817390735371a341a041a49097a387a3a98375a1a471a371a041
private theorem box27686_20_gram465_checked : box27686_20_gram465.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram463_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram465_run (by decide +kernel)

def box27686_20_gram463 : Tree 12 := .split 24 0xb78387939840974090738471974084a797a387938493a983807398714031a940974087a3a073a471a371437197417031 1 10 (127490167093844) box27686_20_gram464 box27686_20_gram465
private theorem box27686_20_gram463_checked : box27686_20_gram463.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram462_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram463_run box27686_20_gram463_left_eq box27686_20_gram463_right_eq box27686_20_gram464_checked box27686_20_gram465_checked

private def box27686_20_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram462_right.bind (run row27686Orientation.signs 26 0x8493987397a38793a9839840847184a78793849380919871974091408073973140313270a94087a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_20_gram466_run0 : Option (Grid 12) := box27686_20_gram466_run0Rows.map Grid.ofRows
private theorem box27686_20_gram466_run0_eq : (box27686_20_gram462_right.bind (run row27686Orientation.signs 26 0x8493987397a38793a9839840847184a78793849380919871974091408073973140313270a94087a3a0739143a471a37143717031)) = box27686_20_gram466_run0 := by decide +kernel

private theorem box27686_20_gram466_run : box27686_20_gram462_right.bind (run row27686Orientation.signs 26 0x8493987397a38793a9839840847184a78793849380919871974091408073973140313270a94087a3a0739143a471a37143717031) = box27686_20_gram466_run0 :=
  box27686_20_gram466_run0_eq

private def box27686_20_gram466_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram466_run0 0 0 1 10 (127490167093844) false).map Grid.toRows)
private def box27686_20_gram466_left : Option (Grid 12) := box27686_20_gram466_leftRows.map Grid.ofRows
private theorem box27686_20_gram466_left_eq : splitChild? row27686Orientation.signs box27686_20_gram466_run0 0 0 1 10 (127490167093844) false = box27686_20_gram466_left := by decide +kernel

private def box27686_20_gram466_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram466_run0 0 0 1 10 (127490167093844) true).map Grid.toRows)
private def box27686_20_gram466_right : Option (Grid 12) := box27686_20_gram466_rightRows.map Grid.ofRows
private theorem box27686_20_gram466_right_eq : splitChild? row27686Orientation.signs box27686_20_gram466_run0 0 0 1 10 (127490167093844) true = box27686_20_gram466_right := by decide +kernel

private def box27686_20_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram466_left.bind (run row27686Orientation.signs 18 0x40a880a4a094a983a073807380918471a341a490a094917497a387a3a983a471a371a341))).map Grid.toRows)
private def box27686_20_gram467_run0 : Option (Grid 12) := box27686_20_gram467_run0Rows.map Grid.ofRows
private theorem box27686_20_gram467_run0_eq : (box27686_20_gram466_left.bind (run row27686Orientation.signs 18 0x40a880a4a094a983a073807380918471a341a490a094917497a387a3a983a471a371a341)) = box27686_20_gram467_run0 := by decide +kernel

private theorem box27686_20_gram467_run : box27686_20_gram466_left.bind (run row27686Orientation.signs 18 0x40a880a4a094a983a073807380918471a341a490a094917497a387a3a983a471a371a341) = box27686_20_gram467_run0 :=
  box27686_20_gram467_run0_eq

def box27686_20_gram467 : Tree 12 := .close 18 0x40a880a4a094a983a073807380918471a341a490a094917497a387a3a983a471a371a341
private theorem box27686_20_gram467_checked : box27686_20_gram467.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram466_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram467_run (by decide +kernel)

private def box27686_20_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram466_right.bind (run row27686Orientation.signs 32 0x732032b8b3a8b375b265b573ba32b732b7a8b3a852b6b265b573b792ba32b2a8b375b265b5738273b792ba328741b265b5738173b79284718741b7a8b265b5738173b792ba3284718741b265b5738173b79284718741b265b5738173847192a0a940b39890a3b7839873a0518741a9409740b398b79497a387a392a390a3a9839873a2735273817350735371a341a04187a375a1a471a371))).map Grid.toRows)
private def box27686_20_gram468_run0 : Option (Grid 12) := box27686_20_gram468_run0Rows.map Grid.ofRows
private theorem box27686_20_gram468_run0_eq : (box27686_20_gram466_right.bind (run row27686Orientation.signs 32 0x732032b8b3a8b375b265b573ba32b732b7a8b3a852b6b265b573b792ba32b2a8b375b265b5738273b792ba328741b265b5738173b79284718741b7a8b265b5738173b792ba3284718741b265b5738173b79284718741b265b5738173847192a0a940b39890a3b7839873a0518741a9409740b398b79497a387a392a390a3a9839873a2735273817350735371a341a04187a375a1a471a371)) = box27686_20_gram468_run0 := by decide +kernel

private def box27686_20_gram468_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram468_run0.bind (run row27686Orientation.signs 32 0x732032b8b3a8b375b265b573ba32b732b7a8b3a852b6b265b573b792ba32b2a8b375b265b5738273b792ba328741b265b5738173b79284718741b7a8b265b5738173b792ba3284718741b265b5738173b79284718741b265))).map Grid.toRows)
private def box27686_20_gram468_run32 : Option (Grid 12) := box27686_20_gram468_run32Rows.map Grid.ofRows
private theorem box27686_20_gram468_run32_eq : (box27686_20_gram468_run0.bind (run row27686Orientation.signs 32 0x732032b8b3a8b375b265b573ba32b732b7a8b3a852b6b265b573b792ba32b2a8b375b265b5738273b792ba328741b265b5738173b79284718741b7a8b265b5738173b792ba3284718741b265b5738173b79284718741b265)) = box27686_20_gram468_run32 := by decide +kernel

private def box27686_20_gram468_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram468_run32.bind (run row27686Orientation.signs 12 0x732032b8b3a8b375b265b573ba32b732b7a8b3a852b6b265))).map Grid.toRows)
private def box27686_20_gram468_run64 : Option (Grid 12) := box27686_20_gram468_run64Rows.map Grid.ofRows
private theorem box27686_20_gram468_run64_eq : (box27686_20_gram468_run32.bind (run row27686Orientation.signs 12 0x732032b8b3a8b375b265b573ba32b732b7a8b3a852b6b265)) = box27686_20_gram468_run64 := by decide +kernel

private theorem box27686_20_gram468_run : box27686_20_gram466_right.bind (run row27686Orientation.signs 76 0x732032b8b3a8b375b265b573ba32b732b7a8b3a852b6b265b573b792ba32b2a8b375b265b5738273b792ba328741b265b5738173b79284718741b7a8b265b5738173b792ba3284718741b265b5738173b79284718741b265b5738173847192a0a940b39890a3b7839873a0518741a9409740b398b79497a387a392a390a3a9839873a2735273817350735371a341a04187a375a1a471a371) = box27686_20_gram468_run64 :=
  run_from_eq row27686Orientation.signs 32 44 0x732032b8b3a8b375b265b573ba32b732b7a8b3a852b6b265b573b792ba32b2a8b375b265b5738273b792ba328741b265b5738173b79284718741b7a8b265b5738173b792ba3284718741b265b5738173b79284718741b265b5738173847192a0a940b39890a3b7839873a0518741a9409740b398b79497a387a392a390a3a9839873a2735273817350735371a341a04187a375a1a471a371 box27686_20_gram468_run0_eq (run_from_eq row27686Orientation.signs 32 12 0x732032b8b3a8b375b265b573ba32b732b7a8b3a852b6b265b573b792ba32b2a8b375b265b5738273b792ba328741b265b5738173b79284718741b7a8b265b5738173b792ba3284718741b265b5738173b79284718741b265 box27686_20_gram468_run32_eq (box27686_20_gram468_run64_eq))

def box27686_20_gram468 : Tree 12 := .close 76 0x732032b8b3a8b375b265b573ba32b732b7a8b3a852b6b265b573b792ba32b2a8b375b265b5738273b792ba328741b265b5738173b79284718741b7a8b265b5738173b792ba3284718741b265b5738173b79284718741b265b5738173847192a0a940b39890a3b7839873a0518741a9409740b398b79497a387a392a390a3a9839873a2735273817350735371a341a04187a375a1a471a371
private theorem box27686_20_gram468_checked : box27686_20_gram468.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram466_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram468_run (by decide +kernel)

def box27686_20_gram466 : Tree 12 := .split 26 0x8493987397a38793a9839840847184a78793849380919871974091408073973140313270a94087a3a0739143a471a37143717031 1 10 (127490167093844) box27686_20_gram467 box27686_20_gram468
private theorem box27686_20_gram466_checked : box27686_20_gram466.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram462_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram466_run box27686_20_gram466_left_eq box27686_20_gram466_right_eq box27686_20_gram467_checked box27686_20_gram468_checked

def box27686_20_gram462 : Tree 12 := .split 2 0x91434371 1 7 (-104582511931713) box27686_20_gram463 box27686_20_gram466
private theorem box27686_20_gram462_checked : box27686_20_gram462.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram461_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram462_run box27686_20_gram462_left_eq box27686_20_gram462_right_eq box27686_20_gram463_checked box27686_20_gram466_checked

private def box27686_20_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram461_right.bind (run row27686Orientation.signs 6 0xa05140315073914343717031))).map Grid.toRows)
private def box27686_20_gram469_run0 : Option (Grid 12) := box27686_20_gram469_run0Rows.map Grid.ofRows
private theorem box27686_20_gram469_run0_eq : (box27686_20_gram461_right.bind (run row27686Orientation.signs 6 0xa05140315073914343717031)) = box27686_20_gram469_run0 := by decide +kernel

private theorem box27686_20_gram469_run : box27686_20_gram461_right.bind (run row27686Orientation.signs 6 0xa05140315073914343717031) = box27686_20_gram469_run0 :=
  box27686_20_gram469_run0_eq

private def box27686_20_gram469_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram469_run0 0 0 1 7 (-104582511931713) false).map Grid.toRows)
private def box27686_20_gram469_left : Option (Grid 12) := box27686_20_gram469_leftRows.map Grid.ofRows
private theorem box27686_20_gram469_left_eq : splitChild? row27686Orientation.signs box27686_20_gram469_run0 0 0 1 7 (-104582511931713) false = box27686_20_gram469_left := by decide +kernel

private def box27686_20_gram469_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram469_run0 0 0 1 7 (-104582511931713) true).map Grid.toRows)
private def box27686_20_gram469_right : Option (Grid 12) := box27686_20_gram469_rightRows.map Grid.ofRows
private theorem box27686_20_gram469_right_eq : splitChild? row27686Orientation.signs box27686_20_gram469_run0 0 0 1 7 (-104582511931713) true = box27686_20_gram469_right := by decide +kernel

private def box27686_20_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram469_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b352b732b7a852b6b265ba73b573b732b781b3a9b198a38752b6b265917497a387a38793a9839873b573b2738173b781a341a490a9409740b3a9b7a8b198a084917497a387a38793a9839873817390738073ba81a341a041a490a9409740b19884a7a084917497a387a3a98398739173817390738073a341a49084a7a08497a387a38793b193a9839073a3418041a4909740b39884a797a387938493a9839873907380739871974097a387a3a9835273a073907398715371a34140313270a940974087a39173914375a1a471a371437197417031))).map Grid.toRows)
private def box27686_20_gram470_run0 : Option (Grid 12) := box27686_20_gram470_run0Rows.map Grid.ofRows
private theorem box27686_20_gram470_run0_eq : (box27686_20_gram469_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b352b732b7a852b6b265ba73b573b732b781b3a9b198a38752b6b265917497a387a38793a9839873b573b2738173b781a341a490a9409740b3a9b7a8b198a084917497a387a38793a9839873817390738073ba81a341a041a490a9409740b19884a7a084917497a387a3a98398739173817390738073a341a49084a7a08497a387a38793b193a9839073a3418041a4909740b39884a797a387938493a9839873907380739871974097a387a3a9835273a073907398715371a34140313270a940974087a39173914375a1a471a371437197417031)) = box27686_20_gram470_run0 := by decide +kernel

private def box27686_20_gram470_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram470_run0.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b352b732b7a852b6b265ba73b573b732b781b3a9b198a38752b6b265917497a387a38793a9839873b573b2738173b781a341a490a9409740b3a9b7a8b198a084917497a387a38793a9839873817390738073ba81a341a041a490a9409740b19884a7a084917497a387a3a98398739173817390738073a341a49084a7a08497a387a38793b193a9839073a3418041a4909740b398))).map Grid.toRows)
private def box27686_20_gram470_run32 : Option (Grid 12) := box27686_20_gram470_run32Rows.map Grid.ofRows
private theorem box27686_20_gram470_run32_eq : (box27686_20_gram470_run0.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b352b732b7a852b6b265ba73b573b732b781b3a9b198a38752b6b265917497a387a38793a9839873b573b2738173b781a341a490a9409740b3a9b7a8b198a084917497a387a38793a9839873817390738073ba81a341a041a490a9409740b19884a7a084917497a387a3a98398739173817390738073a341a49084a7a08497a387a38793b193a9839073a3418041a4909740b398)) = box27686_20_gram470_run32 := by decide +kernel

private def box27686_20_gram470_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram470_run32.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b352b732b7a852b6b265ba73b573b732b781b3a9b198a38752b6b265917497a387a38793a9839873b573b2738173b781a341a490a9409740b3a9b7a8b198a084917497a387a38793a9839873817390738073ba81))).map Grid.toRows)
private def box27686_20_gram470_run64 : Option (Grid 12) := box27686_20_gram470_run64Rows.map Grid.ofRows
private theorem box27686_20_gram470_run64_eq : (box27686_20_gram470_run32.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b352b732b7a852b6b265ba73b573b732b781b3a9b198a38752b6b265917497a387a38793a9839873b573b2738173b781a341a490a9409740b3a9b7a8b198a084917497a387a38793a9839873817390738073ba81)) = box27686_20_gram470_run64 := by decide +kernel

private def box27686_20_gram470_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram470_run64.bind (run row27686Orientation.signs 14 0x52b6b265b573b273b352b732b7a852b6b265ba73b573b732b781b3a9))).map Grid.toRows)
private def box27686_20_gram470_run96 : Option (Grid 12) := box27686_20_gram470_run96Rows.map Grid.ofRows
private theorem box27686_20_gram470_run96_eq : (box27686_20_gram470_run64.bind (run row27686Orientation.signs 14 0x52b6b265b573b273b352b732b7a852b6b265ba73b573b732b781b3a9)) = box27686_20_gram470_run96 := by decide +kernel

private theorem box27686_20_gram470_run : box27686_20_gram469_left.bind (run row27686Orientation.signs 110 0x52b6b265b573b273b352b732b7a852b6b265ba73b573b732b781b3a9b198a38752b6b265917497a387a38793a9839873b573b2738173b781a341a490a9409740b3a9b7a8b198a084917497a387a38793a9839873817390738073ba81a341a041a490a9409740b19884a7a084917497a387a3a98398739173817390738073a341a49084a7a08497a387a38793b193a9839073a3418041a4909740b39884a797a387938493a9839873907380739871974097a387a3a9835273a073907398715371a34140313270a940974087a39173914375a1a471a371437197417031) = box27686_20_gram470_run96 :=
  run_from_eq row27686Orientation.signs 32 78 0x52b6b265b573b273b352b732b7a852b6b265ba73b573b732b781b3a9b198a38752b6b265917497a387a38793a9839873b573b2738173b781a341a490a9409740b3a9b7a8b198a084917497a387a38793a9839873817390738073ba81a341a041a490a9409740b19884a7a084917497a387a3a98398739173817390738073a341a49084a7a08497a387a38793b193a9839073a3418041a4909740b39884a797a387938493a9839873907380739871974097a387a3a9835273a073907398715371a34140313270a940974087a39173914375a1a471a371437197417031 box27686_20_gram470_run0_eq (run_from_eq row27686Orientation.signs 32 46 0x52b6b265b573b273b352b732b7a852b6b265ba73b573b732b781b3a9b198a38752b6b265917497a387a38793a9839873b573b2738173b781a341a490a9409740b3a9b7a8b198a084917497a387a38793a9839873817390738073ba81a341a041a490a9409740b19884a7a084917497a387a3a98398739173817390738073a341a49084a7a08497a387a38793b193a9839073a3418041a4909740b398 box27686_20_gram470_run32_eq (run_from_eq row27686Orientation.signs 32 14 0x52b6b265b573b273b352b732b7a852b6b265ba73b573b732b781b3a9b198a38752b6b265917497a387a38793a9839873b573b2738173b781a341a490a9409740b3a9b7a8b198a084917497a387a38793a9839873817390738073ba81 box27686_20_gram470_run64_eq (box27686_20_gram470_run96_eq)))

def box27686_20_gram470 : Tree 12 := .close 110 0x52b6b265b573b273b352b732b7a852b6b265ba73b573b732b781b3a9b198a38752b6b265917497a387a38793a9839873b573b2738173b781a341a490a9409740b3a9b7a8b198a084917497a387a38793a9839873817390738073ba81a341a041a490a9409740b19884a7a084917497a387a3a98398739173817390738073a341a49084a7a08497a387a38793b193a9839073a3418041a4909740b39884a797a387938493a9839873907380739871974097a387a3a9835273a073907398715371a34140313270a940974087a39173914375a1a471a371437197417031
private theorem box27686_20_gram470_checked : box27686_20_gram470.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram469_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram470_run (by decide +kernel)

private def box27686_20_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram469_right.bind (run row27686Orientation.signs 22 0xb783b3988793987397a387938493a9839871a9409740914087a3a341403132709143a471a371437197317031))).map Grid.toRows)
private def box27686_20_gram471_run0 : Option (Grid 12) := box27686_20_gram471_run0Rows.map Grid.ofRows
private theorem box27686_20_gram471_run0_eq : (box27686_20_gram469_right.bind (run row27686Orientation.signs 22 0xb783b3988793987397a387938493a9839871a9409740914087a3a341403132709143a471a371437197317031)) = box27686_20_gram471_run0 := by decide +kernel

private theorem box27686_20_gram471_run : box27686_20_gram469_right.bind (run row27686Orientation.signs 22 0xb783b3988793987397a387938493a9839871a9409740914087a3a341403132709143a471a371437197317031) = box27686_20_gram471_run0 :=
  box27686_20_gram471_run0_eq

private def box27686_20_gram471_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram471_run0 0 0 1 10 (127490167093844) false).map Grid.toRows)
private def box27686_20_gram471_left : Option (Grid 12) := box27686_20_gram471_leftRows.map Grid.ofRows
private theorem box27686_20_gram471_left_eq : splitChild? row27686Orientation.signs box27686_20_gram471_run0 0 0 1 10 (127490167093844) false = box27686_20_gram471_left := by decide +kernel

private def box27686_20_gram471_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram471_run0 0 0 1 10 (127490167093844) true).map Grid.toRows)
private def box27686_20_gram471_right : Option (Grid 12) := box27686_20_gram471_rightRows.map Grid.ofRows
private theorem box27686_20_gram471_right_eq : splitChild? row27686Orientation.signs box27686_20_gram471_run0 0 0 1 10 (127490167093844) true = box27686_20_gram471_right := by decide +kernel

private def box27686_20_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram471_left.bind (run row27686Orientation.signs 10 0x40a884a780a7a09480a3a983a471a371a341a041))).map Grid.toRows)
private def box27686_20_gram472_run0 : Option (Grid 12) := box27686_20_gram472_run0Rows.map Grid.ofRows
private theorem box27686_20_gram472_run0_eq : (box27686_20_gram471_left.bind (run row27686Orientation.signs 10 0x40a884a780a7a09480a3a983a471a371a341a041)) = box27686_20_gram472_run0 := by decide +kernel

private theorem box27686_20_gram472_run : box27686_20_gram471_left.bind (run row27686Orientation.signs 10 0x40a884a780a7a09480a3a983a471a371a341a041) = box27686_20_gram472_run0 :=
  box27686_20_gram472_run0_eq

def box27686_20_gram472 : Tree 12 := .close 10 0x40a884a780a7a09480a3a983a471a371a341a041
private theorem box27686_20_gram472_checked : box27686_20_gram472.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram471_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram472_run (by decide +kernel)

private def box27686_20_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram471_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a273b792ba32a34192a0a4909740b398b265b79498a392a390a3a98397839873b573a341a490a940b398b79487a390a3a9839873a2735273a0735371a341a94087a3a07375a1a471a341))).map Grid.toRows)
private def box27686_20_gram473_run0 : Option (Grid 12) := box27686_20_gram473_run0Rows.map Grid.ofRows
private theorem box27686_20_gram473_run0_eq : (box27686_20_gram471_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a273b792ba32a34192a0a4909740b398b265b79498a392a390a3a98397839873b573a341a490a940b398b79487a390a3a9839873a2735273a0735371a341a94087a3a07375a1a471a341)) = box27686_20_gram473_run0 := by decide +kernel

private def box27686_20_gram473_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram473_run0.bind (run row27686Orientation.signs 8 0x52b6b2a3b573a273b792ba32a34192a0))).map Grid.toRows)
private def box27686_20_gram473_run32 : Option (Grid 12) := box27686_20_gram473_run32Rows.map Grid.ofRows
private theorem box27686_20_gram473_run32_eq : (box27686_20_gram473_run0.bind (run row27686Orientation.signs 8 0x52b6b2a3b573a273b792ba32a34192a0)) = box27686_20_gram473_run32 := by decide +kernel

private theorem box27686_20_gram473_run : box27686_20_gram471_right.bind (run row27686Orientation.signs 40 0x52b6b2a3b573a273b792ba32a34192a0a4909740b398b265b79498a392a390a3a98397839873b573a341a490a940b398b79487a390a3a9839873a2735273a0735371a341a94087a3a07375a1a471a341) = box27686_20_gram473_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x52b6b2a3b573a273b792ba32a34192a0a4909740b398b265b79498a392a390a3a98397839873b573a341a490a940b398b79487a390a3a9839873a2735273a0735371a341a94087a3a07375a1a471a341 box27686_20_gram473_run0_eq (box27686_20_gram473_run32_eq)

def box27686_20_gram473 : Tree 12 := .close 40 0x52b6b2a3b573a273b792ba32a34192a0a4909740b398b265b79498a392a390a3a98397839873b573a341a490a940b398b79487a390a3a9839873a2735273a0735371a341a94087a3a07375a1a471a341
private theorem box27686_20_gram473_checked : box27686_20_gram473.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram471_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram473_run (by decide +kernel)

def box27686_20_gram471 : Tree 12 := .split 22 0xb783b3988793987397a387938493a9839871a9409740914087a3a341403132709143a471a371437197317031 1 10 (127490167093844) box27686_20_gram472 box27686_20_gram473
private theorem box27686_20_gram471_checked : box27686_20_gram471.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram469_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram471_run box27686_20_gram471_left_eq box27686_20_gram471_right_eq box27686_20_gram472_checked box27686_20_gram473_checked

def box27686_20_gram469 : Tree 12 := .split 6 0xa05140315073914343717031 1 7 (-104582511931713) box27686_20_gram470 box27686_20_gram471
private theorem box27686_20_gram469_checked : box27686_20_gram469.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram461_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram469_run box27686_20_gram469_left_eq box27686_20_gram469_right_eq box27686_20_gram470_checked box27686_20_gram471_checked

def box27686_20_gram461 : Tree 12 := .split 1 0x75a1 3 7 (5707186192698) box27686_20_gram462 box27686_20_gram469
theorem box27686_20_gram461_checked : box27686_20_gram461.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram460_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram461_run box27686_20_gram461_left_eq box27686_20_gram461_right_eq box27686_20_gram462_checked box27686_20_gram469_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
