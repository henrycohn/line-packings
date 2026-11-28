module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

/-! # Gram checks for row 27686 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_28_gram805_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram804_left.bind (run row27686Orientation.signs 4 0x9230914343713270))).map Grid.toRows)
private def box27686_28_gram805_run0 : Option (Grid 12) := box27686_28_gram805_run0Rows.map Grid.ofRows
private theorem box27686_28_gram805_run0_eq : (box27686_28_gram804_left.bind (run row27686Orientation.signs 4 0x9230914343713270)) = box27686_28_gram805_run0 := by decide +kernel

private theorem box27686_28_gram805_run : box27686_28_gram804_left.bind (run row27686Orientation.signs 4 0x9230914343713270) = box27686_28_gram805_run0 :=
  box27686_28_gram805_run0_eq

private def box27686_28_gram805_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram805_run0 0 0 1 7 (-107688636678230) false).map Grid.toRows)
private def box27686_28_gram805_left : Option (Grid 12) := box27686_28_gram805_leftRows.map Grid.ofRows
private theorem box27686_28_gram805_left_eq : splitChild? row27686Orientation.signs box27686_28_gram805_run0 0 0 1 7 (-107688636678230) false = box27686_28_gram805_left := by decide +kernel

private def box27686_28_gram805_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram805_run0 0 0 1 7 (-107688636678230) true).map Grid.toRows)
private def box27686_28_gram805_right : Option (Grid 12) := box27686_28_gram805_rightRows.map Grid.ofRows
private theorem box27686_28_gram805_right_eq : splitChild? row27686Orientation.signs box27686_28_gram805_run0 0 0 1 7 (-107688636678230) true = box27686_28_gram805_right := by decide +kernel

private def box27686_28_gram806_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram805_left.bind (run row27686Orientation.signs 15 0x984084a787938493807398719740914087a3a3414031a471437197417031))).map Grid.toRows)
private def box27686_28_gram806_run0 : Option (Grid 12) := box27686_28_gram806_run0Rows.map Grid.ofRows
private theorem box27686_28_gram806_run0_eq : (box27686_28_gram805_left.bind (run row27686Orientation.signs 15 0x984084a787938493807398719740914087a3a3414031a471437197417031)) = box27686_28_gram806_run0 := by decide +kernel

private theorem box27686_28_gram806_run : box27686_28_gram805_left.bind (run row27686Orientation.signs 15 0x984084a787938493807398719740914087a3a3414031a471437197417031) = box27686_28_gram806_run0 :=
  box27686_28_gram806_run0_eq

private def box27686_28_gram806_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram806_run0 0 0 1 10 (151987267514819) false).map Grid.toRows)
private def box27686_28_gram806_left : Option (Grid 12) := box27686_28_gram806_leftRows.map Grid.ofRows
private theorem box27686_28_gram806_left_eq : splitChild? row27686Orientation.signs box27686_28_gram806_run0 0 0 1 10 (151987267514819) false = box27686_28_gram806_left := by decide +kernel

private def box27686_28_gram806_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram806_run0 0 0 1 10 (151987267514819) true).map Grid.toRows)
private def box27686_28_gram806_right : Option (Grid 12) := box27686_28_gram806_rightRows.map Grid.ofRows
private theorem box27686_28_gram806_right_eq : splitChild? row27686Orientation.signs box27686_28_gram806_run0 0 0 1 10 (151987267514819) true = box27686_28_gram806_right := by decide +kernel

private def box27686_28_gram807_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram806_left.bind (run row27686Orientation.signs 3 0x75a1a471a341))).map Grid.toRows)
private def box27686_28_gram807_run0 : Option (Grid 12) := box27686_28_gram807_run0Rows.map Grid.ofRows
private theorem box27686_28_gram807_run0_eq : (box27686_28_gram806_left.bind (run row27686Orientation.signs 3 0x75a1a471a341)) = box27686_28_gram807_run0 := by decide +kernel

private theorem box27686_28_gram807_run : box27686_28_gram806_left.bind (run row27686Orientation.signs 3 0x75a1a471a341) = box27686_28_gram807_run0 :=
  box27686_28_gram807_run0_eq

private def box27686_28_gram807_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram807_run0 0 0 3 7 (3312937759040) false).map Grid.toRows)
private def box27686_28_gram807_left : Option (Grid 12) := box27686_28_gram807_leftRows.map Grid.ofRows
private theorem box27686_28_gram807_left_eq : splitChild? row27686Orientation.signs box27686_28_gram807_run0 0 0 3 7 (3312937759040) false = box27686_28_gram807_left := by decide +kernel

private def box27686_28_gram807_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram807_run0 0 0 3 7 (3312937759040) true).map Grid.toRows)
private def box27686_28_gram807_right : Option (Grid 12) := box27686_28_gram807_rightRows.map Grid.ofRows
private theorem box27686_28_gram807_right_eq : splitChild? row27686Orientation.signs box27686_28_gram807_run0 0 0 3 7 (3312937759040) true = box27686_28_gram807_right := by decide +kernel

private def box27686_28_gram808_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram807_left.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b3a9a9b8b7a8ba32b265b573b732a940a9b8b397b265b573b7a8b398ba81b781b1988793b193987381739740b39887a387939873a27352739173a0739073a34140313270974087a387939073537143717031))).map Grid.toRows)
private def box27686_28_gram808_run0 : Option (Grid 12) := box27686_28_gram808_run0Rows.map Grid.ofRows
private theorem box27686_28_gram808_run0_eq : (box27686_28_gram807_left.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b3a9a9b8b7a8ba32b265b573b732a940a9b8b397b265b573b7a8b398ba81b781b1988793b193987381739740b39887a387939873a27352739173a0739073a34140313270974087a387939073537143717031)) = box27686_28_gram808_run0 := by decide +kernel

private def box27686_28_gram808_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram808_run0.bind (run row27686Orientation.signs 13 0x52b6b573b273b732b3a9a9b8b7a8ba32b265b573b732a940a9b8))).map Grid.toRows)
private def box27686_28_gram808_run32 : Option (Grid 12) := box27686_28_gram808_run32Rows.map Grid.ofRows
private theorem box27686_28_gram808_run32_eq : (box27686_28_gram808_run0.bind (run row27686Orientation.signs 13 0x52b6b573b273b732b3a9a9b8b7a8ba32b265b573b732a940a9b8)) = box27686_28_gram808_run32 := by decide +kernel

private theorem box27686_28_gram808_run : box27686_28_gram807_left.bind (run row27686Orientation.signs 45 0x52b6b573b273b732b3a9a9b8b7a8ba32b265b573b732a940a9b8b397b265b573b7a8b398ba81b781b1988793b193987381739740b39887a387939873a27352739173a0739073a34140313270974087a387939073537143717031) = box27686_28_gram808_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x52b6b573b273b732b3a9a9b8b7a8ba32b265b573b732a940a9b8b397b265b573b7a8b398ba81b781b1988793b193987381739740b39887a387939873a27352739173a0739073a34140313270974087a387939073537143717031 box27686_28_gram808_run0_eq (box27686_28_gram808_run32_eq)

def box27686_28_gram808 : Tree 12 := .close 45 0x52b6b573b273b732b3a9a9b8b7a8ba32b265b573b732a940a9b8b397b265b573b7a8b398ba81b781b1988793b193987381739740b39887a387939873a27352739173a0739073a34140313270974087a387939073537143717031
private theorem box27686_28_gram808_checked : box27686_28_gram808.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram807_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram808_run (by decide +kernel)

private def box27686_28_gram809_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram807_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b352b732b3a9a9b852b6b2659873b573b273b781a9409740b3a9a9b8b7a887939073ba81a9409740b198b193917381739073b39887939873974087a35273a0739073a341403132709740537143717031))).map Grid.toRows)
private def box27686_28_gram809_run0 : Option (Grid 12) := box27686_28_gram809_run0Rows.map Grid.ofRows
private theorem box27686_28_gram809_run0_eq : (box27686_28_gram807_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b352b732b3a9a9b852b6b2659873b573b273b781a9409740b3a9a9b8b7a887939073ba81a9409740b198b193917381739073b39887939873974087a35273a0739073a341403132709740537143717031)) = box27686_28_gram809_run0 := by decide +kernel

private def box27686_28_gram809_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram809_run0.bind (run row27686Orientation.signs 12 0x52b6b265b573b273b352b732b3a9a9b852b6b2659873b573))).map Grid.toRows)
private def box27686_28_gram809_run32 : Option (Grid 12) := box27686_28_gram809_run32Rows.map Grid.ofRows
private theorem box27686_28_gram809_run32_eq : (box27686_28_gram809_run0.bind (run row27686Orientation.signs 12 0x52b6b265b573b273b352b732b3a9a9b852b6b2659873b573)) = box27686_28_gram809_run32 := by decide +kernel

private theorem box27686_28_gram809_run : box27686_28_gram807_right.bind (run row27686Orientation.signs 44 0x52b6b265b573b273b352b732b3a9a9b852b6b2659873b573b273b781a9409740b3a9a9b8b7a887939073ba81a9409740b198b193917381739073b39887939873974087a35273a0739073a341403132709740537143717031) = box27686_28_gram809_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x52b6b265b573b273b352b732b3a9a9b852b6b2659873b573b273b781a9409740b3a9a9b8b7a887939073ba81a9409740b198b193917381739073b39887939873974087a35273a0739073a341403132709740537143717031 box27686_28_gram809_run0_eq (box27686_28_gram809_run32_eq)

def box27686_28_gram809 : Tree 12 := .close 44 0x52b6b265b573b273b352b732b3a9a9b852b6b2659873b573b273b781a9409740b3a9a9b8b7a887939073ba81a9409740b198b193917381739073b39887939873974087a35273a0739073a341403132709740537143717031
private theorem box27686_28_gram809_checked : box27686_28_gram809.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram807_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram809_run (by decide +kernel)

def box27686_28_gram807 : Tree 12 := .split 3 0x75a1a471a341 3 7 (3312937759040) box27686_28_gram808 box27686_28_gram809
private theorem box27686_28_gram807_checked : box27686_28_gram807.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram806_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram807_run box27686_28_gram807_left_eq box27686_28_gram807_right_eq box27686_28_gram808_checked box27686_28_gram809_checked

private def box27686_28_gram810_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram806_right.bind (run row27686Orientation.signs 3 0x75a1a471a341))).map Grid.toRows)
private def box27686_28_gram810_run0 : Option (Grid 12) := box27686_28_gram810_run0Rows.map Grid.ofRows
private theorem box27686_28_gram810_run0_eq : (box27686_28_gram806_right.bind (run row27686Orientation.signs 3 0x75a1a471a341)) = box27686_28_gram810_run0 := by decide +kernel

private theorem box27686_28_gram810_run : box27686_28_gram806_right.bind (run row27686Orientation.signs 3 0x75a1a471a341) = box27686_28_gram810_run0 :=
  box27686_28_gram810_run0_eq

private def box27686_28_gram810_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram810_run0 0 0 3 7 (3312937759040) false).map Grid.toRows)
private def box27686_28_gram810_left : Option (Grid 12) := box27686_28_gram810_leftRows.map Grid.ofRows
private theorem box27686_28_gram810_left_eq : splitChild? row27686Orientation.signs box27686_28_gram810_run0 0 0 3 7 (3312937759040) false = box27686_28_gram810_left := by decide +kernel

private def box27686_28_gram810_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram810_run0 0 0 3 7 (3312937759040) true).map Grid.toRows)
private def box27686_28_gram810_right : Option (Grid 12) := box27686_28_gram810_rightRows.map Grid.ofRows
private theorem box27686_28_gram810_right_eq : splitChild? row27686Orientation.signs box27686_28_gram810_run0 0 0 3 7 (3312937759040) true = box27686_28_gram810_right := by decide +kernel

private def box27686_28_gram811_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram810_left.bind (run row27686Orientation.signs 32 0x52b6b573b732b7a8b2a8b398b2659873b573a27382735273ba81b7819740b7a8b198b193ba83917381739073b39887a375a387939873a3413270974087a343717031))).map Grid.toRows)
private def box27686_28_gram811_run0 : Option (Grid 12) := box27686_28_gram811_run0Rows.map Grid.ofRows
private theorem box27686_28_gram811_run0_eq : (box27686_28_gram810_left.bind (run row27686Orientation.signs 32 0x52b6b573b732b7a8b2a8b398b2659873b573a27382735273ba81b7819740b7a8b198b193ba83917381739073b39887a375a387939873a3413270974087a343717031)) = box27686_28_gram811_run0 := by decide +kernel

private def box27686_28_gram811_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram811_run0.bind (run row27686Orientation.signs 1 0x52b6))).map Grid.toRows)
private def box27686_28_gram811_run32 : Option (Grid 12) := box27686_28_gram811_run32Rows.map Grid.ofRows
private theorem box27686_28_gram811_run32_eq : (box27686_28_gram811_run0.bind (run row27686Orientation.signs 1 0x52b6)) = box27686_28_gram811_run32 := by decide +kernel

private theorem box27686_28_gram811_run : box27686_28_gram810_left.bind (run row27686Orientation.signs 33 0x52b6b573b732b7a8b2a8b398b2659873b573a27382735273ba81b7819740b7a8b198b193ba83917381739073b39887a375a387939873a3413270974087a343717031) = box27686_28_gram811_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x52b6b573b732b7a8b2a8b398b2659873b573a27382735273ba81b7819740b7a8b198b193ba83917381739073b39887a375a387939873a3413270974087a343717031 box27686_28_gram811_run0_eq (box27686_28_gram811_run32_eq)

def box27686_28_gram811 : Tree 12 := .close 33 0x52b6b573b732b7a8b2a8b398b2659873b573a27382735273ba81b7819740b7a8b198b193ba83917381739073b39887a375a387939873a3413270974087a343717031
private theorem box27686_28_gram811_checked : box27686_28_gram811.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram810_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram811_run (by decide +kernel)

private def box27686_28_gram812_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram810_right.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b3a9a9b8b7a8b398b2659873b573ba81b781a9409740b7a8b398b1988793b193ba8398735273917390739740b39887a39873a0739073a34140313270974087a343717031))).map Grid.toRows)
private def box27686_28_gram812_run0 : Option (Grid 12) := box27686_28_gram812_run0Rows.map Grid.ofRows
private theorem box27686_28_gram812_run0_eq : (box27686_28_gram810_right.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b3a9a9b8b7a8b398b2659873b573ba81b781a9409740b7a8b398b1988793b193ba8398735273917390739740b39887a39873a0739073a34140313270974087a343717031)) = box27686_28_gram812_run0 := by decide +kernel

private def box27686_28_gram812_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram812_run0.bind (run row27686Orientation.signs 6 0x52b6b573b273b732b3a9a9b8))).map Grid.toRows)
private def box27686_28_gram812_run32 : Option (Grid 12) := box27686_28_gram812_run32Rows.map Grid.ofRows
private theorem box27686_28_gram812_run32_eq : (box27686_28_gram812_run0.bind (run row27686Orientation.signs 6 0x52b6b573b273b732b3a9a9b8)) = box27686_28_gram812_run32 := by decide +kernel

private theorem box27686_28_gram812_run : box27686_28_gram810_right.bind (run row27686Orientation.signs 38 0x52b6b573b273b732b3a9a9b8b7a8b398b2659873b573ba81b781a9409740b7a8b398b1988793b193ba8398735273917390739740b39887a39873a0739073a34140313270974087a343717031) = box27686_28_gram812_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x52b6b573b273b732b3a9a9b8b7a8b398b2659873b573ba81b781a9409740b7a8b398b1988793b193ba8398735273917390739740b39887a39873a0739073a34140313270974087a343717031 box27686_28_gram812_run0_eq (box27686_28_gram812_run32_eq)

def box27686_28_gram812 : Tree 12 := .close 38 0x52b6b573b273b732b3a9a9b8b7a8b398b2659873b573ba81b781a9409740b7a8b398b1988793b193ba8398735273917390739740b39887a39873a0739073a34140313270974087a343717031
private theorem box27686_28_gram812_checked : box27686_28_gram812.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram810_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram812_run (by decide +kernel)

def box27686_28_gram810 : Tree 12 := .split 3 0x75a1a471a341 3 7 (3312937759040) box27686_28_gram811 box27686_28_gram812
private theorem box27686_28_gram810_checked : box27686_28_gram810.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram806_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram810_run box27686_28_gram810_left_eq box27686_28_gram810_right_eq box27686_28_gram811_checked box27686_28_gram812_checked

def box27686_28_gram806 : Tree 12 := .split 15 0x984084a787938493807398719740914087a3a3414031a471437197417031 1 10 (151987267514819) box27686_28_gram807 box27686_28_gram810
private theorem box27686_28_gram806_checked : box27686_28_gram806.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram805_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram806_run box27686_28_gram806_left_eq box27686_28_gram806_right_eq box27686_28_gram807_checked box27686_28_gram810_checked

private def box27686_28_gram813_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram805_right.bind (run row27686Orientation.signs 16 0x98408493847198108073403184a787a3914387a1a471a3716371437197417031))).map Grid.toRows)
private def box27686_28_gram813_run0 : Option (Grid 12) := box27686_28_gram813_run0Rows.map Grid.ofRows
private theorem box27686_28_gram813_run0_eq : (box27686_28_gram805_right.bind (run row27686Orientation.signs 16 0x98408493847198108073403184a787a3914387a1a471a3716371437197417031)) = box27686_28_gram813_run0 := by decide +kernel

private theorem box27686_28_gram813_run : box27686_28_gram805_right.bind (run row27686Orientation.signs 16 0x98408493847198108073403184a787a3914387a1a471a3716371437197417031) = box27686_28_gram813_run0 :=
  box27686_28_gram813_run0_eq

private def box27686_28_gram813_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram813_run0 0 0 1 10 (151987267514819) false).map Grid.toRows)
private def box27686_28_gram813_left : Option (Grid 12) := box27686_28_gram813_leftRows.map Grid.ofRows
private theorem box27686_28_gram813_left_eq : splitChild? row27686Orientation.signs box27686_28_gram813_run0 0 0 1 10 (151987267514819) false = box27686_28_gram813_left := by decide +kernel

private def box27686_28_gram813_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram813_run0 0 0 1 10 (151987267514819) true).map Grid.toRows)
private def box27686_28_gram813_right : Option (Grid 12) := box27686_28_gram813_rightRows.map Grid.ofRows
private theorem box27686_28_gram813_right_eq : splitChild? row27686Orientation.signs box27686_28_gram813_run0 0 0 1 10 (151987267514819) true = box27686_28_gram813_right := by decide +kernel

private def box27686_28_gram814_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram813_left.bind (run row27686Orientation.signs 3 0xa98375a1a471))).map Grid.toRows)
private def box27686_28_gram814_run0 : Option (Grid 12) := box27686_28_gram814_run0Rows.map Grid.ofRows
private theorem box27686_28_gram814_run0_eq : (box27686_28_gram813_left.bind (run row27686Orientation.signs 3 0xa98375a1a471)) = box27686_28_gram814_run0 := by decide +kernel

private theorem box27686_28_gram814_run : box27686_28_gram813_left.bind (run row27686Orientation.signs 3 0xa98375a1a471) = box27686_28_gram814_run0 :=
  box27686_28_gram814_run0_eq

private def box27686_28_gram814_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram814_run0 0 0 3 7 (3312937759040) false).map Grid.toRows)
private def box27686_28_gram814_left : Option (Grid 12) := box27686_28_gram814_leftRows.map Grid.ofRows
private theorem box27686_28_gram814_left_eq : splitChild? row27686Orientation.signs box27686_28_gram814_run0 0 0 3 7 (3312937759040) false = box27686_28_gram814_left := by decide +kernel

private def box27686_28_gram814_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram814_run0 0 0 3 7 (3312937759040) true).map Grid.toRows)
private def box27686_28_gram814_right : Option (Grid 12) := box27686_28_gram814_rightRows.map Grid.ofRows
private theorem box27686_28_gram814_right_eq : splitChild? row27686Orientation.signs box27686_28_gram814_run0 0 0 3 7 (3312937759040) true = box27686_28_gram814_right := by decide +kernel

private def box27686_28_gram815_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram814_left.bind (run row27686Orientation.signs 16 0x8793974090a3a940632060525273a073a34150314031327087a3537143717031))).map Grid.toRows)
private def box27686_28_gram815_run0 : Option (Grid 12) := box27686_28_gram815_run0Rows.map Grid.ofRows
private theorem box27686_28_gram815_run0_eq : (box27686_28_gram814_left.bind (run row27686Orientation.signs 16 0x8793974090a3a940632060525273a073a34150314031327087a3537143717031)) = box27686_28_gram815_run0 := by decide +kernel

private theorem box27686_28_gram815_run : box27686_28_gram814_left.bind (run row27686Orientation.signs 16 0x8793974090a3a940632060525273a073a34150314031327087a3537143717031) = box27686_28_gram815_run0 :=
  box27686_28_gram815_run0_eq

private def box27686_28_gram815_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram815_run0 0 0 1 7 (-102052188505407) false).map Grid.toRows)
private def box27686_28_gram815_left : Option (Grid 12) := box27686_28_gram815_leftRows.map Grid.ofRows
private theorem box27686_28_gram815_left_eq : splitChild? row27686Orientation.signs box27686_28_gram815_run0 0 0 1 7 (-102052188505407) false = box27686_28_gram815_left := by decide +kernel

private def box27686_28_gram815_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram815_run0 0 0 1 7 (-102052188505407) true).map Grid.toRows)
private def box27686_28_gram815_right : Option (Grid 12) := box27686_28_gram815_rightRows.map Grid.ofRows
private theorem box27686_28_gram815_right_eq : splitChild? row27686Orientation.signs box27686_28_gram815_run0 0 0 1 7 (-102052188505407) true = box27686_28_gram815_right := by decide +kernel

private def box27686_28_gram816_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram815_left.bind (run row27686Orientation.signs 32 0x54939562965296b8529698739673957376926352547153718621632192a09670a940974061a587a375a392a390a3a9839873a2738273527381732173a073a65376536352605253718741a34140313270a94087a384935273817375a1a4718471a371537143717031))).map Grid.toRows)
private def box27686_28_gram816_run0 : Option (Grid 12) := box27686_28_gram816_run0Rows.map Grid.ofRows
private theorem box27686_28_gram816_run0_eq : (box27686_28_gram815_left.bind (run row27686Orientation.signs 32 0x54939562965296b8529698739673957376926352547153718621632192a09670a940974061a587a375a392a390a3a9839873a2738273527381732173a073a65376536352605253718741a34140313270a94087a384935273817375a1a4718471a371537143717031)) = box27686_28_gram816_run0 := by decide +kernel

private def box27686_28_gram816_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram816_run0.bind (run row27686Orientation.signs 20 0x54939562965296b8529698739673957376926352547153718621632192a09670a940974061a587a3))).map Grid.toRows)
private def box27686_28_gram816_run32 : Option (Grid 12) := box27686_28_gram816_run32Rows.map Grid.ofRows
private theorem box27686_28_gram816_run32_eq : (box27686_28_gram816_run0.bind (run row27686Orientation.signs 20 0x54939562965296b8529698739673957376926352547153718621632192a09670a940974061a587a3)) = box27686_28_gram816_run32 := by decide +kernel

private theorem box27686_28_gram816_run : box27686_28_gram815_left.bind (run row27686Orientation.signs 52 0x54939562965296b8529698739673957376926352547153718621632192a09670a940974061a587a375a392a390a3a9839873a2738273527381732173a073a65376536352605253718741a34140313270a94087a384935273817375a1a4718471a371537143717031) = box27686_28_gram816_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x54939562965296b8529698739673957376926352547153718621632192a09670a940974061a587a375a392a390a3a9839873a2738273527381732173a073a65376536352605253718741a34140313270a94087a384935273817375a1a4718471a371537143717031 box27686_28_gram816_run0_eq (box27686_28_gram816_run32_eq)

def box27686_28_gram816 : Tree 12 := .close 52 0x54939562965296b8529698739673957376926352547153718621632192a09670a940974061a587a375a392a390a3a9839873a2738273527381732173a073a65376536352605253718741a34140313270a94087a384935273817375a1a4718471a371537143717031
private theorem box27686_28_gram816_checked : box27686_28_gram816.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram815_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram816_run (by decide +kernel)

private def box27686_28_gram817_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram815_right.bind (run row27686Orientation.signs 32 0x73527532529692a3967395735273769263525371632192a09670a940974075a392a390a3a27352732173a07360525371a341503140313270a9405273a073765375a1a471a371537143717031))).map Grid.toRows)
private def box27686_28_gram817_run0 : Option (Grid 12) := box27686_28_gram817_run0Rows.map Grid.ofRows
private theorem box27686_28_gram817_run0_eq : (box27686_28_gram815_right.bind (run row27686Orientation.signs 32 0x73527532529692a3967395735273769263525371632192a09670a940974075a392a390a3a27352732173a07360525371a341503140313270a9405273a073765375a1a471a371537143717031)) = box27686_28_gram817_run0 := by decide +kernel

private def box27686_28_gram817_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram817_run0.bind (run row27686Orientation.signs 6 0x73527532529692a396739573))).map Grid.toRows)
private def box27686_28_gram817_run32 : Option (Grid 12) := box27686_28_gram817_run32Rows.map Grid.ofRows
private theorem box27686_28_gram817_run32_eq : (box27686_28_gram817_run0.bind (run row27686Orientation.signs 6 0x73527532529692a396739573)) = box27686_28_gram817_run32 := by decide +kernel

private theorem box27686_28_gram817_run : box27686_28_gram815_right.bind (run row27686Orientation.signs 38 0x73527532529692a3967395735273769263525371632192a09670a940974075a392a390a3a27352732173a07360525371a341503140313270a9405273a073765375a1a471a371537143717031) = box27686_28_gram817_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x73527532529692a3967395735273769263525371632192a09670a940974075a392a390a3a27352732173a07360525371a341503140313270a9405273a073765375a1a471a371537143717031 box27686_28_gram817_run0_eq (box27686_28_gram817_run32_eq)

def box27686_28_gram817 : Tree 12 := .close 38 0x73527532529692a3967395735273769263525371632192a09670a940974075a392a390a3a27352732173a07360525371a341503140313270a9405273a073765375a1a471a371537143717031
private theorem box27686_28_gram817_checked : box27686_28_gram817.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram815_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram817_run (by decide +kernel)

def box27686_28_gram815 : Tree 12 := .split 16 0x8793974090a3a940632060525273a073a34150314031327087a3537143717031 1 7 (-102052188505407) box27686_28_gram816 box27686_28_gram817
private theorem box27686_28_gram815_checked : box27686_28_gram815.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram814_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram815_run box27686_28_gram815_left_eq box27686_28_gram815_right_eq box27686_28_gram816_checked box27686_28_gram817_checked

private def box27686_28_gram818_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram814_right.bind (run row27686Orientation.signs 6 0x40313270a940a07343717031))).map Grid.toRows)
private def box27686_28_gram818_run0 : Option (Grid 12) := box27686_28_gram818_run0Rows.map Grid.ofRows
private theorem box27686_28_gram818_run0_eq : (box27686_28_gram814_right.bind (run row27686Orientation.signs 6 0x40313270a940a07343717031)) = box27686_28_gram818_run0 := by decide +kernel

private theorem box27686_28_gram818_run : box27686_28_gram814_right.bind (run row27686Orientation.signs 6 0x40313270a940a07343717031) = box27686_28_gram818_run0 :=
  box27686_28_gram818_run0_eq

private def box27686_28_gram818_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram818_run0 0 0 1 7 (-102052188505407) false).map Grid.toRows)
private def box27686_28_gram818_left : Option (Grid 12) := box27686_28_gram818_leftRows.map Grid.ofRows
private theorem box27686_28_gram818_left_eq : splitChild? row27686Orientation.signs box27686_28_gram818_run0 0 0 1 7 (-102052188505407) false = box27686_28_gram818_left := by decide +kernel

private def box27686_28_gram818_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram818_run0 0 0 1 7 (-102052188505407) true).map Grid.toRows)
private def box27686_28_gram818_right : Option (Grid 12) := box27686_28_gram818_rightRows.map Grid.ofRows
private theorem box27686_28_gram818_right_eq : splitChild? row27686Orientation.signs box27686_28_gram818_run0 0 0 1 7 (-102052188505407) true = box27686_28_gram818_right := by decide +kernel

private def box27686_28_gram819_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram818_left.bind (run row27686Orientation.signs 32 0xb58686b585b4b493b5738573b352b732b5327532b2618621b3a9b7a8b19884a7529661a5b265b18487938493b193ba8398739673b57395738273917381732173a653b792769263529670a9409740b39887a392a390a38793a9839873a273527376926372605254715371a3415031403192a03270a940974087a392a390a3a983a2735273a07375a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_28_gram819_run0 : Option (Grid 12) := box27686_28_gram819_run0Rows.map Grid.ofRows
private theorem box27686_28_gram819_run0_eq : (box27686_28_gram818_left.bind (run row27686Orientation.signs 32 0xb58686b585b4b493b5738573b352b732b5327532b2618621b3a9b7a8b19884a7529661a5b265b18487938493b193ba8398739673b57395738273917381732173a653b792769263529670a9409740b39887a392a390a38793a9839873a273527376926372605254715371a3415031403192a03270a940974087a392a390a3a983a2735273a07375a1a471a3716371537143717031)) = box27686_28_gram819_run0 := by decide +kernel

private def box27686_28_gram819_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram819_run0.bind (run row27686Orientation.signs 32 0xb58686b585b4b493b5738573b352b732b5327532b2618621b3a9b7a8b19884a7529661a5b265b18487938493b193ba8398739673b57395738273917381732173a653b792769263529670a9409740b39887a392a3))).map Grid.toRows)
private def box27686_28_gram819_run32 : Option (Grid 12) := box27686_28_gram819_run32Rows.map Grid.ofRows
private theorem box27686_28_gram819_run32_eq : (box27686_28_gram819_run0.bind (run row27686Orientation.signs 32 0xb58686b585b4b493b5738573b352b732b5327532b2618621b3a9b7a8b19884a7529661a5b265b18487938493b193ba8398739673b57395738273917381732173a653b792769263529670a9409740b39887a392a3)) = box27686_28_gram819_run32 := by decide +kernel

private def box27686_28_gram819_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram819_run32.bind (run row27686Orientation.signs 10 0xb58686b585b4b493b5738573b352b732b5327532))).map Grid.toRows)
private def box27686_28_gram819_run64 : Option (Grid 12) := box27686_28_gram819_run64Rows.map Grid.ofRows
private theorem box27686_28_gram819_run64_eq : (box27686_28_gram819_run32.bind (run row27686Orientation.signs 10 0xb58686b585b4b493b5738573b352b732b5327532)) = box27686_28_gram819_run64 := by decide +kernel

private theorem box27686_28_gram819_run : box27686_28_gram818_left.bind (run row27686Orientation.signs 74 0xb58686b585b4b493b5738573b352b732b5327532b2618621b3a9b7a8b19884a7529661a5b265b18487938493b193ba8398739673b57395738273917381732173a653b792769263529670a9409740b39887a392a390a38793a9839873a273527376926372605254715371a3415031403192a03270a940974087a392a390a3a983a2735273a07375a1a471a3716371537143717031) = box27686_28_gram819_run64 :=
  run_from_eq row27686Orientation.signs 32 42 0xb58686b585b4b493b5738573b352b732b5327532b2618621b3a9b7a8b19884a7529661a5b265b18487938493b193ba8398739673b57395738273917381732173a653b792769263529670a9409740b39887a392a390a38793a9839873a273527376926372605254715371a3415031403192a03270a940974087a392a390a3a983a2735273a07375a1a471a3716371537143717031 box27686_28_gram819_run0_eq (run_from_eq row27686Orientation.signs 32 10 0xb58686b585b4b493b5738573b352b732b5327532b2618621b3a9b7a8b19884a7529661a5b265b18487938493b193ba8398739673b57395738273917381732173a653b792769263529670a9409740b39887a392a3 box27686_28_gram819_run32_eq (box27686_28_gram819_run64_eq))

def box27686_28_gram819 : Tree 12 := .close 74 0xb58686b585b4b493b5738573b352b732b5327532b2618621b3a9b7a8b19884a7529661a5b265b18487938493b193ba8398739673b57395738273917381732173a653b792769263529670a9409740b39887a392a390a38793a9839873a273527376926372605254715371a3415031403192a03270a940974087a392a390a3a983a2735273a07375a1a471a3716371537143717031
private theorem box27686_28_gram819_checked : box27686_28_gram819.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram818_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram819_run (by decide +kernel)

private def box27686_28_gram820_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram818_right.bind (run row27686Orientation.signs 32 0x92659273527397539562965295715371529675a392a396739573917376926352632192a09670a940974092a390a3a27352732173a0737653637260525371a341503140313270a9405273a07375a1a471a371537143717031))).map Grid.toRows)
private def box27686_28_gram820_run0 : Option (Grid 12) := box27686_28_gram820_run0Rows.map Grid.ofRows
private theorem box27686_28_gram820_run0_eq : (box27686_28_gram818_right.bind (run row27686Orientation.signs 32 0x92659273527397539562965295715371529675a392a396739573917376926352632192a09670a940974092a390a3a27352732173a0737653637260525371a341503140313270a9405273a07375a1a471a371537143717031)) = box27686_28_gram820_run0 := by decide +kernel

private def box27686_28_gram820_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram820_run0.bind (run row27686Orientation.signs 12 0x92659273527397539562965295715371529675a392a39673))).map Grid.toRows)
private def box27686_28_gram820_run32 : Option (Grid 12) := box27686_28_gram820_run32Rows.map Grid.ofRows
private theorem box27686_28_gram820_run32_eq : (box27686_28_gram820_run0.bind (run row27686Orientation.signs 12 0x92659273527397539562965295715371529675a392a39673)) = box27686_28_gram820_run32 := by decide +kernel

private theorem box27686_28_gram820_run : box27686_28_gram818_right.bind (run row27686Orientation.signs 44 0x92659273527397539562965295715371529675a392a396739573917376926352632192a09670a940974092a390a3a27352732173a0737653637260525371a341503140313270a9405273a07375a1a471a371537143717031) = box27686_28_gram820_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x92659273527397539562965295715371529675a392a396739573917376926352632192a09670a940974092a390a3a27352732173a0737653637260525371a341503140313270a9405273a07375a1a471a371537143717031 box27686_28_gram820_run0_eq (box27686_28_gram820_run32_eq)

def box27686_28_gram820 : Tree 12 := .close 44 0x92659273527397539562965295715371529675a392a396739573917376926352632192a09670a940974092a390a3a27352732173a0737653637260525371a341503140313270a9405273a07375a1a471a371537143717031
private theorem box27686_28_gram820_checked : box27686_28_gram820.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram818_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram820_run (by decide +kernel)

def box27686_28_gram818 : Tree 12 := .split 6 0x40313270a940a07343717031 1 7 (-102052188505407) box27686_28_gram819 box27686_28_gram820
private theorem box27686_28_gram818_checked : box27686_28_gram818.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram814_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram818_run box27686_28_gram818_left_eq box27686_28_gram818_right_eq box27686_28_gram819_checked box27686_28_gram820_checked

def box27686_28_gram814 : Tree 12 := .split 3 0xa98375a1a471 3 7 (3312937759040) box27686_28_gram815 box27686_28_gram818
private theorem box27686_28_gram814_checked : box27686_28_gram814.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram813_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram814_run box27686_28_gram814_left_eq box27686_28_gram814_right_eq box27686_28_gram815_checked box27686_28_gram818_checked

private def box27686_28_gram821_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram813_right.bind (run row27686Orientation.signs 13 0xa0515031a94075a35371a341a031a073507387a175a1a471a341))).map Grid.toRows)
private def box27686_28_gram821_run0 : Option (Grid 12) := box27686_28_gram821_run0Rows.map Grid.ofRows
private theorem box27686_28_gram821_run0_eq : (box27686_28_gram813_right.bind (run row27686Orientation.signs 13 0xa0515031a94075a35371a341a031a073507387a175a1a471a341)) = box27686_28_gram821_run0 := by decide +kernel

private theorem box27686_28_gram821_run : box27686_28_gram813_right.bind (run row27686Orientation.signs 13 0xa0515031a94075a35371a341a031a073507387a175a1a471a341) = box27686_28_gram821_run0 :=
  box27686_28_gram821_run0_eq

private def box27686_28_gram821_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram821_run0 0 0 3 7 (3312937759040) false).map Grid.toRows)
private def box27686_28_gram821_left : Option (Grid 12) := box27686_28_gram821_leftRows.map Grid.ofRows
private theorem box27686_28_gram821_left_eq : splitChild? row27686Orientation.signs box27686_28_gram821_run0 0 0 3 7 (3312937759040) false = box27686_28_gram821_left := by decide +kernel

private def box27686_28_gram821_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram821_run0 0 0 3 7 (3312937759040) true).map Grid.toRows)
private def box27686_28_gram821_right : Option (Grid 12) := box27686_28_gram821_rightRows.map Grid.ofRows
private theorem box27686_28_gram821_right_eq : splitChild? row27686Orientation.signs box27686_28_gram821_run0 0 0 3 7 (3312937759040) true = box27686_28_gram821_right := by decide +kernel

private def box27686_28_gram822_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram821_left.bind (run row27686Orientation.signs 32 0x61a9a9b8a6b896b8ba9898b6ba9396739753765376328621632132a0a94086b963b996b895b661a5b3759673b573a2732173ba92b792769263529671a621862192a032a0974086b9b7a861a5b26592a390a3b573a2738273527381732173769287a1ba8196715371a62132a0a94097409140b7a8b39861a5a67575a392a390a3b193ba83b7839873a273917381732173a6537692635287a192a032a0a94097406320b3a8b39887a392a390a39873a27352738173a07360525371a341503140313270a940974087a375a390a35273a0735371437170313270))).map Grid.toRows)
private def box27686_28_gram822_run0 : Option (Grid 12) := box27686_28_gram822_run0Rows.map Grid.ofRows
private theorem box27686_28_gram822_run0_eq : (box27686_28_gram821_left.bind (run row27686Orientation.signs 32 0x61a9a9b8a6b896b8ba9898b6ba9396739753765376328621632132a0a94086b963b996b895b661a5b3759673b573a2732173ba92b792769263529671a621862192a032a0974086b9b7a861a5b26592a390a3b573a2738273527381732173769287a1ba8196715371a62132a0a94097409140b7a8b39861a5a67575a392a390a3b193ba83b7839873a273917381732173a6537692635287a192a032a0a94097406320b3a8b39887a392a390a39873a27352738173a07360525371a341503140313270a940974087a375a390a35273a0735371437170313270)) = box27686_28_gram822_run0 := by decide +kernel

private def box27686_28_gram822_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram822_run0.bind (run row27686Orientation.signs 32 0x61a9a9b8a6b896b8ba9898b6ba9396739753765376328621632132a0a94086b963b996b895b661a5b3759673b573a2732173ba92b792769263529671a621862192a032a0974086b9b7a861a5b26592a390a3b573a2738273527381732173769287a1ba8196715371a62132a0a94097409140b7a8b39861a5a67575a392a390a3b193ba83b7839873a273917381732173a6537692635287a1))).map Grid.toRows)
private def box27686_28_gram822_run32 : Option (Grid 12) := box27686_28_gram822_run32Rows.map Grid.ofRows
private theorem box27686_28_gram822_run32_eq : (box27686_28_gram822_run0.bind (run row27686Orientation.signs 32 0x61a9a9b8a6b896b8ba9898b6ba9396739753765376328621632132a0a94086b963b996b895b661a5b3759673b573a2732173ba92b792769263529671a621862192a032a0974086b9b7a861a5b26592a390a3b573a2738273527381732173769287a1ba8196715371a62132a0a94097409140b7a8b39861a5a67575a392a390a3b193ba83b7839873a273917381732173a6537692635287a1)) = box27686_28_gram822_run32 := by decide +kernel

private def box27686_28_gram822_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram822_run32.bind (run row27686Orientation.signs 32 0x61a9a9b8a6b896b8ba9898b6ba9396739753765376328621632132a0a94086b963b996b895b661a5b3759673b573a2732173ba92b792769263529671a621862192a032a0974086b9b7a861a5b26592a390a3b573a2738273))).map Grid.toRows)
private def box27686_28_gram822_run64 : Option (Grid 12) := box27686_28_gram822_run64Rows.map Grid.ofRows
private theorem box27686_28_gram822_run64_eq : (box27686_28_gram822_run32.bind (run row27686Orientation.signs 32 0x61a9a9b8a6b896b8ba9898b6ba9396739753765376328621632132a0a94086b963b996b895b661a5b3759673b573a2732173ba92b792769263529671a621862192a032a0974086b9b7a861a5b26592a390a3b573a2738273)) = box27686_28_gram822_run64 := by decide +kernel

private def box27686_28_gram822_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram822_run64.bind (run row27686Orientation.signs 12 0x61a9a9b8a6b896b8ba9898b6ba9396739753765376328621))).map Grid.toRows)
private def box27686_28_gram822_run96 : Option (Grid 12) := box27686_28_gram822_run96Rows.map Grid.ofRows
private theorem box27686_28_gram822_run96_eq : (box27686_28_gram822_run64.bind (run row27686Orientation.signs 12 0x61a9a9b8a6b896b8ba9898b6ba9396739753765376328621)) = box27686_28_gram822_run96 := by decide +kernel

private theorem box27686_28_gram822_run : box27686_28_gram821_left.bind (run row27686Orientation.signs 108 0x61a9a9b8a6b896b8ba9898b6ba9396739753765376328621632132a0a94086b963b996b895b661a5b3759673b573a2732173ba92b792769263529671a621862192a032a0974086b9b7a861a5b26592a390a3b573a2738273527381732173769287a1ba8196715371a62132a0a94097409140b7a8b39861a5a67575a392a390a3b193ba83b7839873a273917381732173a6537692635287a192a032a0a94097406320b3a8b39887a392a390a39873a27352738173a07360525371a341503140313270a940974087a375a390a35273a0735371437170313270) = box27686_28_gram822_run96 :=
  run_from_eq row27686Orientation.signs 32 76 0x61a9a9b8a6b896b8ba9898b6ba9396739753765376328621632132a0a94086b963b996b895b661a5b3759673b573a2732173ba92b792769263529671a621862192a032a0974086b9b7a861a5b26592a390a3b573a2738273527381732173769287a1ba8196715371a62132a0a94097409140b7a8b39861a5a67575a392a390a3b193ba83b7839873a273917381732173a6537692635287a192a032a0a94097406320b3a8b39887a392a390a39873a27352738173a07360525371a341503140313270a940974087a375a390a35273a0735371437170313270 box27686_28_gram822_run0_eq (run_from_eq row27686Orientation.signs 32 44 0x61a9a9b8a6b896b8ba9898b6ba9396739753765376328621632132a0a94086b963b996b895b661a5b3759673b573a2732173ba92b792769263529671a621862192a032a0974086b9b7a861a5b26592a390a3b573a2738273527381732173769287a1ba8196715371a62132a0a94097409140b7a8b39861a5a67575a392a390a3b193ba83b7839873a273917381732173a6537692635287a1 box27686_28_gram822_run32_eq (run_from_eq row27686Orientation.signs 32 12 0x61a9a9b8a6b896b8ba9898b6ba9396739753765376328621632132a0a94086b963b996b895b661a5b3759673b573a2732173ba92b792769263529671a621862192a032a0974086b9b7a861a5b26592a390a3b573a2738273 box27686_28_gram822_run64_eq (box27686_28_gram822_run96_eq)))

def box27686_28_gram822 : Tree 12 := .close 108 0x61a9a9b8a6b896b8ba9898b6ba9396739753765376328621632132a0a94086b963b996b895b661a5b3759673b573a2732173ba92b792769263529671a621862192a032a0974086b9b7a861a5b26592a390a3b573a2738273527381732173769287a1ba8196715371a62132a0a94097409140b7a8b39861a5a67575a392a390a3b193ba83b7839873a273917381732173a6537692635287a192a032a0a94097406320b3a8b39887a392a390a39873a27352738173a07360525371a341503140313270a940974087a375a390a35273a0735371437170313270
private theorem box27686_28_gram822_checked : box27686_28_gram822.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram821_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram822_run (by decide +kernel)

private def box27686_28_gram823_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram821_right.bind (run row27686Orientation.signs 32 0xa15252b6b573b562b732b7a8b2a8b375b265ba93b573b792a940b7a8b375b265b573ba92b7929740b7a8b265b573b792ba81b7a8b398b26592a390a38793b193ba839873b573527392a0a9409740b398b79490a3b78398738273917387a182a15371a9409740b3a8b39887a375a381a390a39873a2732173a0735371a34140313270a940974087a375a390a3a073537143717031))).map Grid.toRows)
private def box27686_28_gram823_run0 : Option (Grid 12) := box27686_28_gram823_run0Rows.map Grid.ofRows
private theorem box27686_28_gram823_run0_eq : (box27686_28_gram821_right.bind (run row27686Orientation.signs 32 0xa15252b6b573b562b732b7a8b2a8b375b265ba93b573b792a940b7a8b375b265b573ba92b7929740b7a8b265b573b792ba81b7a8b398b26592a390a38793b193ba839873b573527392a0a9409740b398b79490a3b78398738273917387a182a15371a9409740b3a8b39887a375a381a390a39873a2732173a0735371a34140313270a940974087a375a390a3a073537143717031)) = box27686_28_gram823_run0 := by decide +kernel

private def box27686_28_gram823_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram823_run0.bind (run row27686Orientation.signs 32 0xa15252b6b573b562b732b7a8b2a8b375b265ba93b573b792a940b7a8b375b265b573ba92b7929740b7a8b265b573b792ba81b7a8b398b26592a390a38793b193ba839873b573527392a0a9409740b398b79490a3))).map Grid.toRows)
private def box27686_28_gram823_run32 : Option (Grid 12) := box27686_28_gram823_run32Rows.map Grid.ofRows
private theorem box27686_28_gram823_run32_eq : (box27686_28_gram823_run0.bind (run row27686Orientation.signs 32 0xa15252b6b573b562b732b7a8b2a8b375b265ba93b573b792a940b7a8b375b265b573ba92b7929740b7a8b265b573b792ba81b7a8b398b26592a390a38793b193ba839873b573527392a0a9409740b398b79490a3)) = box27686_28_gram823_run32 := by decide +kernel

private def box27686_28_gram823_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram823_run32.bind (run row27686Orientation.signs 10 0xa15252b6b573b562b732b7a8b2a8b375b265ba93))).map Grid.toRows)
private def box27686_28_gram823_run64 : Option (Grid 12) := box27686_28_gram823_run64Rows.map Grid.ofRows
private theorem box27686_28_gram823_run64_eq : (box27686_28_gram823_run32.bind (run row27686Orientation.signs 10 0xa15252b6b573b562b732b7a8b2a8b375b265ba93)) = box27686_28_gram823_run64 := by decide +kernel

private theorem box27686_28_gram823_run : box27686_28_gram821_right.bind (run row27686Orientation.signs 74 0xa15252b6b573b562b732b7a8b2a8b375b265ba93b573b792a940b7a8b375b265b573ba92b7929740b7a8b265b573b792ba81b7a8b398b26592a390a38793b193ba839873b573527392a0a9409740b398b79490a3b78398738273917387a182a15371a9409740b3a8b39887a375a381a390a39873a2732173a0735371a34140313270a940974087a375a390a3a073537143717031) = box27686_28_gram823_run64 :=
  run_from_eq row27686Orientation.signs 32 42 0xa15252b6b573b562b732b7a8b2a8b375b265ba93b573b792a940b7a8b375b265b573ba92b7929740b7a8b265b573b792ba81b7a8b398b26592a390a38793b193ba839873b573527392a0a9409740b398b79490a3b78398738273917387a182a15371a9409740b3a8b39887a375a381a390a39873a2732173a0735371a34140313270a940974087a375a390a3a073537143717031 box27686_28_gram823_run0_eq (run_from_eq row27686Orientation.signs 32 10 0xa15252b6b573b562b732b7a8b2a8b375b265ba93b573b792a940b7a8b375b265b573ba92b7929740b7a8b265b573b792ba81b7a8b398b26592a390a38793b193ba839873b573527392a0a9409740b398b79490a3 box27686_28_gram823_run32_eq (box27686_28_gram823_run64_eq))

def box27686_28_gram823 : Tree 12 := .close 74 0xa15252b6b573b562b732b7a8b2a8b375b265ba93b573b792a940b7a8b375b265b573ba92b7929740b7a8b265b573b792ba81b7a8b398b26592a390a38793b193ba839873b573527392a0a9409740b398b79490a3b78398738273917387a182a15371a9409740b3a8b39887a375a381a390a39873a2732173a0735371a34140313270a940974087a375a390a3a073537143717031
private theorem box27686_28_gram823_checked : box27686_28_gram823.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram821_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram823_run (by decide +kernel)

def box27686_28_gram821 : Tree 12 := .split 13 0xa0515031a94075a35371a341a031a073507387a175a1a471a341 3 7 (3312937759040) box27686_28_gram822 box27686_28_gram823
private theorem box27686_28_gram821_checked : box27686_28_gram821.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram813_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram821_run box27686_28_gram821_left_eq box27686_28_gram821_right_eq box27686_28_gram822_checked box27686_28_gram823_checked

def box27686_28_gram813 : Tree 12 := .split 16 0x98408493847198108073403184a787a3914387a1a471a3716371437197417031 1 10 (151987267514819) box27686_28_gram814 box27686_28_gram821
private theorem box27686_28_gram813_checked : box27686_28_gram813.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram805_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram813_run box27686_28_gram813_left_eq box27686_28_gram813_right_eq box27686_28_gram814_checked box27686_28_gram821_checked

def box27686_28_gram805 : Tree 12 := .split 4 0x9230914343713270 1 7 (-107688636678230) box27686_28_gram806 box27686_28_gram813
theorem box27686_28_gram805_checked : box27686_28_gram805.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram804_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram805_run box27686_28_gram805_left_eq box27686_28_gram805_right_eq box27686_28_gram806_checked box27686_28_gram813_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
