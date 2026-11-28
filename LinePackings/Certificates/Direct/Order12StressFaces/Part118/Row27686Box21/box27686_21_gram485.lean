module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

/-! # Gram checks for row 27686 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_21_gram485_run : box27686_21_gram484_left.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram484_left :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram484_left

private def box27686_21_gram485_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram484_left 0 0 3 7 (6139022941609) false).map Grid.toRows)
private def box27686_21_gram485_left : Option (Grid 12) := box27686_21_gram485_leftRows.map Grid.ofRows
private theorem box27686_21_gram485_left_eq : splitChild? row27686Orientation.signs box27686_21_gram484_left 0 0 3 7 (6139022941609) false = box27686_21_gram485_left := by decide +kernel

private def box27686_21_gram485_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram484_left 0 0 3 7 (6139022941609) true).map Grid.toRows)
private def box27686_21_gram485_right : Option (Grid 12) := box27686_21_gram485_rightRows.map Grid.ofRows
private theorem box27686_21_gram485_right_eq : splitChild? row27686Orientation.signs box27686_21_gram484_left 0 0 3 7 (6139022941609) true = box27686_21_gram485_right := by decide +kernel

private def box27686_21_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram485_left.bind (run row27686Orientation.signs 2 0x91434371))).map Grid.toRows)
private def box27686_21_gram486_run0 : Option (Grid 12) := box27686_21_gram486_run0Rows.map Grid.ofRows
private theorem box27686_21_gram486_run0_eq : (box27686_21_gram485_left.bind (run row27686Orientation.signs 2 0x91434371)) = box27686_21_gram486_run0 := by decide +kernel

private theorem box27686_21_gram486_run : box27686_21_gram485_left.bind (run row27686Orientation.signs 2 0x91434371) = box27686_21_gram486_run0 :=
  box27686_21_gram486_run0_eq

private def box27686_21_gram486_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram486_run0 0 0 1 7 (-104969822908417) false).map Grid.toRows)
private def box27686_21_gram486_left : Option (Grid 12) := box27686_21_gram486_leftRows.map Grid.ofRows
private theorem box27686_21_gram486_left_eq : splitChild? row27686Orientation.signs box27686_21_gram486_run0 0 0 1 7 (-104969822908417) false = box27686_21_gram486_left := by decide +kernel

private def box27686_21_gram486_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram486_run0 0 0 1 7 (-104969822908417) true).map Grid.toRows)
private def box27686_21_gram486_right : Option (Grid 12) := box27686_21_gram486_rightRows.map Grid.ofRows
private theorem box27686_21_gram486_right_eq : splitChild? row27686Orientation.signs box27686_21_gram486_run0 0 0 1 7 (-104969822908417) true = box27686_21_gram486_right := by decide +kernel

private def box27686_21_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram486_left.bind (run row27686Orientation.signs 21 0xb783879398409740847184a7879384938073987140313270a940974087a3a073a471a371437197417031))).map Grid.toRows)
private def box27686_21_gram487_run0 : Option (Grid 12) := box27686_21_gram487_run0Rows.map Grid.ofRows
private theorem box27686_21_gram487_run0_eq : (box27686_21_gram486_left.bind (run row27686Orientation.signs 21 0xb783879398409740847184a7879384938073987140313270a940974087a3a073a471a371437197417031)) = box27686_21_gram487_run0 := by decide +kernel

private theorem box27686_21_gram487_run : box27686_21_gram486_left.bind (run row27686Orientation.signs 21 0xb783879398409740847184a7879384938073987140313270a940974087a3a073a471a371437197417031) = box27686_21_gram487_run0 :=
  box27686_21_gram487_run0_eq

private def box27686_21_gram487_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram487_run0 0 0 1 10 (127832457398717) false).map Grid.toRows)
private def box27686_21_gram487_left : Option (Grid 12) := box27686_21_gram487_leftRows.map Grid.ofRows
private theorem box27686_21_gram487_left_eq : splitChild? row27686Orientation.signs box27686_21_gram487_run0 0 0 1 10 (127832457398717) false = box27686_21_gram487_left := by decide +kernel

private def box27686_21_gram487_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram487_run0 0 0 1 10 (127832457398717) true).map Grid.toRows)
private def box27686_21_gram487_right : Option (Grid 12) := box27686_21_gram487_rightRows.map Grid.ofRows
private theorem box27686_21_gram487_right_eq : splitChild? row27686Orientation.signs box27686_21_gram487_run0 0 0 1 10 (127832457398717) true = box27686_21_gram487_right := by decide +kernel

private def box27686_21_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram487_left.bind (run row27686Orientation.signs 6 0xa094a983a073a471a371a341))).map Grid.toRows)
private def box27686_21_gram488_run0 : Option (Grid 12) := box27686_21_gram488_run0Rows.map Grid.ofRows
private theorem box27686_21_gram488_run0_eq : (box27686_21_gram487_left.bind (run row27686Orientation.signs 6 0xa094a983a073a471a371a341)) = box27686_21_gram488_run0 := by decide +kernel

private theorem box27686_21_gram488_run : box27686_21_gram487_left.bind (run row27686Orientation.signs 6 0xa094a983a073a471a371a341) = box27686_21_gram488_run0 :=
  box27686_21_gram488_run0_eq

def box27686_21_gram488 : Tree 12 := .close 6 0xa094a983a073a471a371a341
private theorem box27686_21_gram488_checked : box27686_21_gram488.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram487_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram488_run (by decide +kernel)

private def box27686_21_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram487_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a2735273ba32b732b781a34132a0a490b3a9b198b265b794a094917497a3b193a983b573a27381739073a341a490a940b3a9b398b79497a3a9839873527390735371a341a041a94097a387a3a98375a1a471a341a041))).map Grid.toRows)
private def box27686_21_gram489_run0 : Option (Grid 12) := box27686_21_gram489_run0Rows.map Grid.ofRows
private theorem box27686_21_gram489_run0_eq : (box27686_21_gram487_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a2735273ba32b732b781a34132a0a490b3a9b198b265b794a094917497a3b193a983b573a27381739073a341a490a940b3a9b398b79497a3a9839873527390735371a341a041a94097a387a3a98375a1a471a341a041)) = box27686_21_gram489_run0 := by decide +kernel

private def box27686_21_gram489_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram489_run0.bind (run row27686Orientation.signs 14 0x52b6b2a3b573a2735273ba32b732b781a34132a0a490b3a9b198b265))).map Grid.toRows)
private def box27686_21_gram489_run32 : Option (Grid 12) := box27686_21_gram489_run32Rows.map Grid.ofRows
private theorem box27686_21_gram489_run32_eq : (box27686_21_gram489_run0.bind (run row27686Orientation.signs 14 0x52b6b2a3b573a2735273ba32b732b781a34132a0a490b3a9b198b265)) = box27686_21_gram489_run32 := by decide +kernel

private theorem box27686_21_gram489_run : box27686_21_gram487_right.bind (run row27686Orientation.signs 46 0x52b6b2a3b573a2735273ba32b732b781a34132a0a490b3a9b198b265b794a094917497a3b193a983b573a27381739073a341a490a940b3a9b398b79497a3a9839873527390735371a341a041a94097a387a3a98375a1a471a341a041) = box27686_21_gram489_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x52b6b2a3b573a2735273ba32b732b781a34132a0a490b3a9b198b265b794a094917497a3b193a983b573a27381739073a341a490a940b3a9b398b79497a3a9839873527390735371a341a041a94097a387a3a98375a1a471a341a041 box27686_21_gram489_run0_eq (box27686_21_gram489_run32_eq)

def box27686_21_gram489 : Tree 12 := .close 46 0x52b6b2a3b573a2735273ba32b732b781a34132a0a490b3a9b198b265b794a094917497a3b193a983b573a27381739073a341a490a940b3a9b398b79497a3a9839873527390735371a341a041a94097a387a3a98375a1a471a341a041
private theorem box27686_21_gram489_checked : box27686_21_gram489.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram487_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram489_run (by decide +kernel)

def box27686_21_gram487 : Tree 12 := .split 21 0xb783879398409740847184a7879384938073987140313270a940974087a3a073a471a371437197417031 1 10 (127832457398717) box27686_21_gram488 box27686_21_gram489
private theorem box27686_21_gram487_checked : box27686_21_gram487.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram486_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram487_run box27686_21_gram487_left_eq box27686_21_gram487_right_eq box27686_21_gram488_checked box27686_21_gram489_checked

private def box27686_21_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram486_right.bind (run row27686Orientation.signs 6 0x973140313270914343717031))).map Grid.toRows)
private def box27686_21_gram490_run0 : Option (Grid 12) := box27686_21_gram490_run0Rows.map Grid.ofRows
private theorem box27686_21_gram490_run0_eq : (box27686_21_gram486_right.bind (run row27686Orientation.signs 6 0x973140313270914343717031)) = box27686_21_gram490_run0 := by decide +kernel

private theorem box27686_21_gram490_run : box27686_21_gram486_right.bind (run row27686Orientation.signs 6 0x973140313270914343717031) = box27686_21_gram490_run0 :=
  box27686_21_gram490_run0_eq

private def box27686_21_gram490_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram490_run0 0 0 1 10 (127832457398717) false).map Grid.toRows)
private def box27686_21_gram490_left : Option (Grid 12) := box27686_21_gram490_leftRows.map Grid.ofRows
private theorem box27686_21_gram490_left_eq : splitChild? row27686Orientation.signs box27686_21_gram490_run0 0 0 1 10 (127832457398717) false = box27686_21_gram490_left := by decide +kernel

private def box27686_21_gram490_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram490_run0 0 0 1 10 (127832457398717) true).map Grid.toRows)
private def box27686_21_gram490_right : Option (Grid 12) := box27686_21_gram490_rightRows.map Grid.ofRows
private theorem box27686_21_gram490_right_eq : splitChild? row27686Orientation.signs box27686_21_gram490_run0 0 0 1 10 (127832457398717) true = box27686_21_gram490_right := by decide +kernel

private def box27686_21_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram490_left.bind (run row27686Orientation.signs 29 0x40a884a780a4a09487a3a98380738091a341a490a094917487a390a387938493a98397839873a341a041a9409740981087a380a3a073a471a371))).map Grid.toRows)
private def box27686_21_gram491_run0 : Option (Grid 12) := box27686_21_gram491_run0Rows.map Grid.ofRows
private theorem box27686_21_gram491_run0_eq : (box27686_21_gram490_left.bind (run row27686Orientation.signs 29 0x40a884a780a4a09487a3a98380738091a341a490a094917487a390a387938493a98397839873a341a041a9409740981087a380a3a073a471a371)) = box27686_21_gram491_run0 := by decide +kernel

private theorem box27686_21_gram491_run : box27686_21_gram490_left.bind (run row27686Orientation.signs 29 0x40a884a780a4a09487a3a98380738091a341a490a094917487a390a387938493a98397839873a341a041a9409740981087a380a3a073a471a371) = box27686_21_gram491_run0 :=
  box27686_21_gram491_run0_eq

def box27686_21_gram491 : Tree 12 := .close 29 0x40a884a780a4a09487a3a98380738091a341a490a094917487a390a387938493a98397839873a341a041a9409740981087a380a3a073a471a371
private theorem box27686_21_gram491_checked : box27686_21_gram491.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram490_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram491_run (by decide +kernel)

private def box27686_21_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram490_right.bind (run row27686Orientation.signs 32 0xb265b573b7a8b792ba32b265b573b792b265b573b792b265b573b792b265b573b792b265b573b7838741817392a0a940b398b79497a392a390a387938493a9839873a0515031974097a387a390a38793a983a273527398715371a341a041a9409740914087a3a073507375a1a471a371))).map Grid.toRows)
private def box27686_21_gram492_run0 : Option (Grid 12) := box27686_21_gram492_run0Rows.map Grid.ofRows
private theorem box27686_21_gram492_run0_eq : (box27686_21_gram490_right.bind (run row27686Orientation.signs 32 0xb265b573b7a8b792ba32b265b573b792b265b573b792b265b573b792b265b573b792b265b573b7838741817392a0a940b398b79497a392a390a387938493a9839873a0515031974097a387a390a38793a983a273527398715371a341a041a9409740914087a3a073507375a1a471a371)) = box27686_21_gram492_run0 := by decide +kernel

private def box27686_21_gram492_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram492_run0.bind (run row27686Orientation.signs 24 0xb265b573b7a8b792ba32b265b573b792b265b573b792b265b573b792b265b573b792b265b573b7838741817392a0a940))).map Grid.toRows)
private def box27686_21_gram492_run32 : Option (Grid 12) := box27686_21_gram492_run32Rows.map Grid.ofRows
private theorem box27686_21_gram492_run32_eq : (box27686_21_gram492_run0.bind (run row27686Orientation.signs 24 0xb265b573b7a8b792ba32b265b573b792b265b573b792b265b573b792b265b573b792b265b573b7838741817392a0a940)) = box27686_21_gram492_run32 := by decide +kernel

private theorem box27686_21_gram492_run : box27686_21_gram490_right.bind (run row27686Orientation.signs 56 0xb265b573b7a8b792ba32b265b573b792b265b573b792b265b573b792b265b573b792b265b573b7838741817392a0a940b398b79497a392a390a387938493a9839873a0515031974097a387a390a38793a983a273527398715371a341a041a9409740914087a3a073507375a1a471a371) = box27686_21_gram492_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0xb265b573b7a8b792ba32b265b573b792b265b573b792b265b573b792b265b573b792b265b573b7838741817392a0a940b398b79497a392a390a387938493a9839873a0515031974097a387a390a38793a983a273527398715371a341a041a9409740914087a3a073507375a1a471a371 box27686_21_gram492_run0_eq (box27686_21_gram492_run32_eq)

private def box27686_21_gram492_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram492_run32 0 0 3 7 (206297789457) false).map Grid.toRows)
private def box27686_21_gram492_left : Option (Grid 12) := box27686_21_gram492_leftRows.map Grid.ofRows
private theorem box27686_21_gram492_left_eq : splitChild? row27686Orientation.signs box27686_21_gram492_run32 0 0 3 7 (206297789457) false = box27686_21_gram492_left := by decide +kernel

private def box27686_21_gram492_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram492_run32 0 0 3 7 (206297789457) true).map Grid.toRows)
private def box27686_21_gram492_right : Option (Grid 12) := box27686_21_gram492_rightRows.map Grid.ofRows
private theorem box27686_21_gram492_right_eq : splitChild? row27686Orientation.signs box27686_21_gram492_run32 0 0 3 7 (206297789457) true = box27686_21_gram492_right := by decide +kernel

private def box27686_21_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram492_left.bind (run row27686Orientation.signs 32 0xb1626152b28121b8b2a8b198b1a5b265917497839873b5738273527381732173b792ba3292a03270a9409740b7a8b398b26597a387a392a38793a9839873b573a2735273a073b792ba32a371537170313270))).map Grid.toRows)
private def box27686_21_gram493_run0 : Option (Grid 12) := box27686_21_gram493_run0Rows.map Grid.ofRows
private theorem box27686_21_gram493_run0_eq : (box27686_21_gram492_left.bind (run row27686Orientation.signs 32 0xb1626152b28121b8b2a8b198b1a5b265917497839873b5738273527381732173b792ba3292a03270a9409740b7a8b398b26597a387a392a38793a9839873b573a2735273a073b792ba32a371537170313270)) = box27686_21_gram493_run0 := by decide +kernel

private def box27686_21_gram493_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram493_run0.bind (run row27686Orientation.signs 9 0xb1626152b28121b8b2a8b198b1a5b2659174))).map Grid.toRows)
private def box27686_21_gram493_run32 : Option (Grid 12) := box27686_21_gram493_run32Rows.map Grid.ofRows
private theorem box27686_21_gram493_run32_eq : (box27686_21_gram493_run0.bind (run row27686Orientation.signs 9 0xb1626152b28121b8b2a8b198b1a5b2659174)) = box27686_21_gram493_run32 := by decide +kernel

private theorem box27686_21_gram493_run : box27686_21_gram492_left.bind (run row27686Orientation.signs 41 0xb1626152b28121b8b2a8b198b1a5b265917497839873b5738273527381732173b792ba3292a03270a9409740b7a8b398b26597a387a392a38793a9839873b573a2735273a073b792ba32a371537170313270) = box27686_21_gram493_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0xb1626152b28121b8b2a8b198b1a5b265917497839873b5738273527381732173b792ba3292a03270a9409740b7a8b398b26597a387a392a38793a9839873b573a2735273a073b792ba32a371537170313270 box27686_21_gram493_run0_eq (box27686_21_gram493_run32_eq)

def box27686_21_gram493 : Tree 12 := .close 41 0xb1626152b28121b8b2a8b198b1a5b265917497839873b5738273527381732173b792ba3292a03270a9409740b7a8b398b26597a387a392a38793a9839873b573a2735273a073b792ba32a371537170313270
private theorem box27686_21_gram493_checked : box27686_21_gram493.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram492_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram493_run (by decide +kernel)

private def box27686_21_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram492_right.bind (run row27686Orientation.signs 32 0x21b8b198b1a5b265b5738273527381732173b792ba3292a03270a9409740b3a9b7a8b398b26597a387a392a390a38793a9839873b573a2735273a073b792ba32a37170313270))).map Grid.toRows)
private def box27686_21_gram494_run0 : Option (Grid 12) := box27686_21_gram494_run0Rows.map Grid.ofRows
private theorem box27686_21_gram494_run0_eq : (box27686_21_gram492_right.bind (run row27686Orientation.signs 32 0x21b8b198b1a5b265b5738273527381732173b792ba3292a03270a9409740b3a9b7a8b398b26597a387a392a390a38793a9839873b573a2735273a073b792ba32a37170313270)) = box27686_21_gram494_run0 := by decide +kernel

private def box27686_21_gram494_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram494_run0.bind (run row27686Orientation.signs 3 0x21b8b198b1a5))).map Grid.toRows)
private def box27686_21_gram494_run32 : Option (Grid 12) := box27686_21_gram494_run32Rows.map Grid.ofRows
private theorem box27686_21_gram494_run32_eq : (box27686_21_gram494_run0.bind (run row27686Orientation.signs 3 0x21b8b198b1a5)) = box27686_21_gram494_run32 := by decide +kernel

private theorem box27686_21_gram494_run : box27686_21_gram492_right.bind (run row27686Orientation.signs 35 0x21b8b198b1a5b265b5738273527381732173b792ba3292a03270a9409740b3a9b7a8b398b26597a387a392a390a38793a9839873b573a2735273a073b792ba32a37170313270) = box27686_21_gram494_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x21b8b198b1a5b265b5738273527381732173b792ba3292a03270a9409740b3a9b7a8b398b26597a387a392a390a38793a9839873b573a2735273a073b792ba32a37170313270 box27686_21_gram494_run0_eq (box27686_21_gram494_run32_eq)

def box27686_21_gram494 : Tree 12 := .close 35 0x21b8b198b1a5b265b5738273527381732173b792ba3292a03270a9409740b3a9b7a8b398b26597a387a392a390a38793a9839873b573a2735273a073b792ba32a37170313270
private theorem box27686_21_gram494_checked : box27686_21_gram494.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram492_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram494_run (by decide +kernel)

def box27686_21_gram492 : Tree 12 := .split 56 0xb265b573b7a8b792ba32b265b573b792b265b573b792b265b573b792b265b573b792b265b573b7838741817392a0a940b398b79497a392a390a387938493a9839873a0515031974097a387a390a38793a983a273527398715371a341a041a9409740914087a3a073507375a1a471a371 3 7 (206297789457) box27686_21_gram493 box27686_21_gram494
private theorem box27686_21_gram492_checked : box27686_21_gram492.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram490_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram492_run box27686_21_gram492_left_eq box27686_21_gram492_right_eq box27686_21_gram493_checked box27686_21_gram494_checked

def box27686_21_gram490 : Tree 12 := .split 6 0x973140313270914343717031 1 10 (127832457398717) box27686_21_gram491 box27686_21_gram492
private theorem box27686_21_gram490_checked : box27686_21_gram490.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram486_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram490_run box27686_21_gram490_left_eq box27686_21_gram490_right_eq box27686_21_gram491_checked box27686_21_gram492_checked

def box27686_21_gram486 : Tree 12 := .split 2 0x91434371 1 7 (-104969822908417) box27686_21_gram487 box27686_21_gram490
private theorem box27686_21_gram486_checked : box27686_21_gram486.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram485_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram486_run box27686_21_gram486_left_eq box27686_21_gram486_right_eq box27686_21_gram487_checked box27686_21_gram490_checked

private theorem box27686_21_gram495_run : box27686_21_gram485_right.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram485_right :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram485_right

private def box27686_21_gram495_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram485_right 0 0 1 7 (-104969822908417) false).map Grid.toRows)
private def box27686_21_gram495_left : Option (Grid 12) := box27686_21_gram495_leftRows.map Grid.ofRows
private theorem box27686_21_gram495_left_eq : splitChild? row27686Orientation.signs box27686_21_gram485_right 0 0 1 7 (-104969822908417) false = box27686_21_gram495_left := by decide +kernel

private def box27686_21_gram495_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram485_right 0 0 1 7 (-104969822908417) true).map Grid.toRows)
private def box27686_21_gram495_right : Option (Grid 12) := box27686_21_gram495_rightRows.map Grid.ofRows
private theorem box27686_21_gram495_right_eq : splitChild? row27686Orientation.signs box27686_21_gram485_right 0 0 1 7 (-104969822908417) true = box27686_21_gram495_right := by decide +kernel

private def box27686_21_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram495_left.bind (run row27686Orientation.signs 29 0xa983a0739073a341a49097a3a98398739073a341a49097a38793a98390739871a9409740914087a3a073a34140319143a471a371437197417031))).map Grid.toRows)
private def box27686_21_gram496_run0 : Option (Grid 12) := box27686_21_gram496_run0Rows.map Grid.ofRows
private theorem box27686_21_gram496_run0_eq : (box27686_21_gram495_left.bind (run row27686Orientation.signs 29 0xa983a0739073a341a49097a3a98398739073a341a49097a38793a98390739871a9409740914087a3a073a34140319143a471a371437197417031)) = box27686_21_gram496_run0 := by decide +kernel

private theorem box27686_21_gram496_run : box27686_21_gram495_left.bind (run row27686Orientation.signs 29 0xa983a0739073a341a49097a3a98398739073a341a49097a38793a98390739871a9409740914087a3a073a34140319143a471a371437197417031) = box27686_21_gram496_run0 :=
  box27686_21_gram496_run0_eq

private def box27686_21_gram496_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram496_run0 0 0 1 10 (127832457398717) false).map Grid.toRows)
private def box27686_21_gram496_left : Option (Grid 12) := box27686_21_gram496_leftRows.map Grid.ofRows
private theorem box27686_21_gram496_left_eq : splitChild? row27686Orientation.signs box27686_21_gram496_run0 0 0 1 10 (127832457398717) false = box27686_21_gram496_left := by decide +kernel

private def box27686_21_gram496_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram496_run0 0 0 1 10 (127832457398717) true).map Grid.toRows)
private def box27686_21_gram496_right : Option (Grid 12) := box27686_21_gram496_rightRows.map Grid.ofRows
private theorem box27686_21_gram496_right_eq : splitChild? row27686Orientation.signs box27686_21_gram496_run0 0 0 1 10 (127832457398717) true = box27686_21_gram496_right := by decide +kernel

private def box27686_21_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram496_left.bind (run row27686Orientation.signs 4 0xa094a983a471a371))).map Grid.toRows)
private def box27686_21_gram497_run0 : Option (Grid 12) := box27686_21_gram497_run0Rows.map Grid.ofRows
private theorem box27686_21_gram497_run0_eq : (box27686_21_gram496_left.bind (run row27686Orientation.signs 4 0xa094a983a471a371)) = box27686_21_gram497_run0 := by decide +kernel

private theorem box27686_21_gram497_run : box27686_21_gram496_left.bind (run row27686Orientation.signs 4 0xa094a983a471a371) = box27686_21_gram497_run0 :=
  box27686_21_gram497_run0_eq

def box27686_21_gram497 : Tree 12 := .close 4 0xa094a983a471a371
private theorem box27686_21_gram497_checked : box27686_21_gram497.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram496_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram497_run (by decide +kernel)

private def box27686_21_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram496_right.bind (run row27686Orientation.signs 8 0xa094a983a0739073a471a341a4909740))).map Grid.toRows)
private def box27686_21_gram498_run0 : Option (Grid 12) := box27686_21_gram498_run0Rows.map Grid.ofRows
private theorem box27686_21_gram498_run0_eq : (box27686_21_gram496_right.bind (run row27686Orientation.signs 8 0xa094a983a0739073a471a341a4909740)) = box27686_21_gram498_run0 := by decide +kernel

private theorem box27686_21_gram498_run : box27686_21_gram496_right.bind (run row27686Orientation.signs 8 0xa094a983a0739073a471a341a4909740) = box27686_21_gram498_run0 :=
  box27686_21_gram498_run0_eq

def box27686_21_gram498 : Tree 12 := .close 8 0xa094a983a0739073a471a341a4909740
private theorem box27686_21_gram498_checked : box27686_21_gram498.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram496_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram498_run (by decide +kernel)

def box27686_21_gram496 : Tree 12 := .split 29 0xa983a0739073a341a49097a3a98398739073a341a49097a38793a98390739871a9409740914087a3a073a34140319143a471a371437197417031 1 10 (127832457398717) box27686_21_gram497 box27686_21_gram498
private theorem box27686_21_gram496_checked : box27686_21_gram496.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram495_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram496_run box27686_21_gram496_left_eq box27686_21_gram496_right_eq box27686_21_gram497_checked box27686_21_gram498_checked

private def box27686_21_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram495_right.bind (run row27686Orientation.signs 22 0x8493984084a78793849380739871a9409740914087a32173a073a3419731403132709143a471a37143717031))).map Grid.toRows)
private def box27686_21_gram499_run0 : Option (Grid 12) := box27686_21_gram499_run0Rows.map Grid.ofRows
private theorem box27686_21_gram499_run0_eq : (box27686_21_gram495_right.bind (run row27686Orientation.signs 22 0x8493984084a78793849380739871a9409740914087a32173a073a3419731403132709143a471a37143717031)) = box27686_21_gram499_run0 := by decide +kernel

private theorem box27686_21_gram499_run : box27686_21_gram495_right.bind (run row27686Orientation.signs 22 0x8493984084a78793849380739871a9409740914087a32173a073a3419731403132709143a471a37143717031) = box27686_21_gram499_run0 :=
  box27686_21_gram499_run0_eq

private def box27686_21_gram499_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram499_run0 0 0 1 10 (127832457398717) false).map Grid.toRows)
private def box27686_21_gram499_left : Option (Grid 12) := box27686_21_gram499_leftRows.map Grid.ofRows
private theorem box27686_21_gram499_left_eq : splitChild? row27686Orientation.signs box27686_21_gram499_run0 0 0 1 10 (127832457398717) false = box27686_21_gram499_left := by decide +kernel

private def box27686_21_gram499_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram499_run0 0 0 1 10 (127832457398717) true).map Grid.toRows)
private def box27686_21_gram499_right : Option (Grid 12) := box27686_21_gram499_rightRows.map Grid.ofRows
private theorem box27686_21_gram499_right_eq : splitChild? row27686Orientation.signs box27686_21_gram499_run0 0 0 1 10 (127832457398717) true = box27686_21_gram499_right := by decide +kernel

private def box27686_21_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram499_left.bind (run row27686Orientation.signs 10 0x40a884a780a7a09487a380a3a983a471a371a341))).map Grid.toRows)
private def box27686_21_gram500_run0 : Option (Grid 12) := box27686_21_gram500_run0Rows.map Grid.ofRows
private theorem box27686_21_gram500_run0_eq : (box27686_21_gram499_left.bind (run row27686Orientation.signs 10 0x40a884a780a7a09487a380a3a983a471a371a341)) = box27686_21_gram500_run0 := by decide +kernel

private theorem box27686_21_gram500_run : box27686_21_gram499_left.bind (run row27686Orientation.signs 10 0x40a884a780a7a09487a380a3a983a471a371a341) = box27686_21_gram500_run0 :=
  box27686_21_gram500_run0_eq

def box27686_21_gram500 : Tree 12 := .close 10 0x40a884a780a7a09487a380a3a983a471a371a341
private theorem box27686_21_gram500_checked : box27686_21_gram500.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram499_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram500_run (by decide +kernel)

private def box27686_21_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram499_right.bind (run row27686Orientation.signs 32 0xa152a25152b6b573b273a273b792a34192a0a490a9409740b3a9b7a8b26587a3b2a392a390a3a983b573a273a073ba81b781a341a490a940b398b198b794917490a38793b193978398738173a0515031a9409740b39887a390a38793a98398735273a07350735371a341a940974087a390a3a983a07375a1a471a341))).map Grid.toRows)
private def box27686_21_gram501_run0 : Option (Grid 12) := box27686_21_gram501_run0Rows.map Grid.ofRows
private theorem box27686_21_gram501_run0_eq : (box27686_21_gram499_right.bind (run row27686Orientation.signs 32 0xa152a25152b6b573b273a273b792a34192a0a490a9409740b3a9b7a8b26587a3b2a392a390a3a983b573a273a073ba81b781a341a490a940b398b198b794917490a38793b193978398738173a0515031a9409740b39887a390a38793a98398735273a07350735371a341a940974087a390a3a983a07375a1a471a341)) = box27686_21_gram501_run0 := by decide +kernel

private def box27686_21_gram501_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram501_run0.bind (run row27686Orientation.signs 30 0xa152a25152b6b573b273a273b792a34192a0a490a9409740b3a9b7a8b26587a3b2a392a390a3a983b573a273a073ba81b781a341a490a940b398b198))).map Grid.toRows)
private def box27686_21_gram501_run32 : Option (Grid 12) := box27686_21_gram501_run32Rows.map Grid.ofRows
private theorem box27686_21_gram501_run32_eq : (box27686_21_gram501_run0.bind (run row27686Orientation.signs 30 0xa152a25152b6b573b273a273b792a34192a0a490a9409740b3a9b7a8b26587a3b2a392a390a3a983b573a273a073ba81b781a341a490a940b398b198)) = box27686_21_gram501_run32 := by decide +kernel

private theorem box27686_21_gram501_run : box27686_21_gram499_right.bind (run row27686Orientation.signs 62 0xa152a25152b6b573b273a273b792a34192a0a490a9409740b3a9b7a8b26587a3b2a392a390a3a983b573a273a073ba81b781a341a490a940b398b198b794917490a38793b193978398738173a0515031a9409740b39887a390a38793a98398735273a07350735371a341a940974087a390a3a983a07375a1a471a341) = box27686_21_gram501_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0xa152a25152b6b573b273a273b792a34192a0a490a9409740b3a9b7a8b26587a3b2a392a390a3a983b573a273a073ba81b781a341a490a940b398b198b794917490a38793b193978398738173a0515031a9409740b39887a390a38793a98398735273a07350735371a341a940974087a390a3a983a07375a1a471a341 box27686_21_gram501_run0_eq (box27686_21_gram501_run32_eq)

def box27686_21_gram501 : Tree 12 := .close 62 0xa152a25152b6b573b273a273b792a34192a0a490a9409740b3a9b7a8b26587a3b2a392a390a3a983b573a273a073ba81b781a341a490a940b398b198b794917490a38793b193978398738173a0515031a9409740b39887a390a38793a98398735273a07350735371a341a940974087a390a3a983a07375a1a471a341
private theorem box27686_21_gram501_checked : box27686_21_gram501.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram499_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram501_run (by decide +kernel)

def box27686_21_gram499 : Tree 12 := .split 22 0x8493984084a78793849380739871a9409740914087a32173a073a3419731403132709143a471a37143717031 1 10 (127832457398717) box27686_21_gram500 box27686_21_gram501
private theorem box27686_21_gram499_checked : box27686_21_gram499.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram495_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram499_run box27686_21_gram499_left_eq box27686_21_gram499_right_eq box27686_21_gram500_checked box27686_21_gram501_checked

def box27686_21_gram495 : Tree 12 := .split 0 0x0 1 7 (-104969822908417) box27686_21_gram496 box27686_21_gram499
private theorem box27686_21_gram495_checked : box27686_21_gram495.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram485_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram495_run box27686_21_gram495_left_eq box27686_21_gram495_right_eq box27686_21_gram496_checked box27686_21_gram499_checked

def box27686_21_gram485 : Tree 12 := .split 0 0x0 3 7 (6139022941609) box27686_21_gram486 box27686_21_gram495
theorem box27686_21_gram485_checked : box27686_21_gram485.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram484_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram485_run box27686_21_gram485_left_eq box27686_21_gram485_right_eq box27686_21_gram486_checked box27686_21_gram495_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
