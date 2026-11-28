module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

/-! # Gram checks for row 27686 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_18_gram419_run : box27686_18_gram418_left.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram418_left :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram418_left

private def box27686_18_gram419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram418_left 0 0 3 7 (4846927394696) false).map Grid.toRows)
private def box27686_18_gram419_left : Option (Grid 12) := box27686_18_gram419_leftRows.map Grid.ofRows
private theorem box27686_18_gram419_left_eq : splitChild? row27686Orientation.signs box27686_18_gram418_left 0 0 3 7 (4846927394696) false = box27686_18_gram419_left := by decide +kernel

private def box27686_18_gram419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram418_left 0 0 3 7 (4846927394696) true).map Grid.toRows)
private def box27686_18_gram419_right : Option (Grid 12) := box27686_18_gram419_rightRows.map Grid.ofRows
private theorem box27686_18_gram419_right_eq : splitChild? row27686Orientation.signs box27686_18_gram418_left 0 0 3 7 (4846927394696) true = box27686_18_gram419_right := by decide +kernel

private theorem box27686_18_gram420_run : box27686_18_gram419_left.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram419_left :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram419_left

private def box27686_18_gram420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram419_left 0 0 1 7 (-103808708221116) false).map Grid.toRows)
private def box27686_18_gram420_left : Option (Grid 12) := box27686_18_gram420_leftRows.map Grid.ofRows
private theorem box27686_18_gram420_left_eq : splitChild? row27686Orientation.signs box27686_18_gram419_left 0 0 1 7 (-103808708221116) false = box27686_18_gram420_left := by decide +kernel

private def box27686_18_gram420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram419_left 0 0 1 7 (-103808708221116) true).map Grid.toRows)
private def box27686_18_gram420_right : Option (Grid 12) := box27686_18_gram420_rightRows.map Grid.ofRows
private theorem box27686_18_gram420_right_eq : splitChild? row27686Orientation.signs box27686_18_gram419_left 0 0 1 7 (-103808708221116) true = box27686_18_gram420_right := by decide +kernel

private def box27686_18_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram420_left.bind (run row27686Orientation.signs 17 0x849398739810879391738073809198714031974087a39143a471a371437197417031))).map Grid.toRows)
private def box27686_18_gram421_run0 : Option (Grid 12) := box27686_18_gram421_run0Rows.map Grid.ofRows
private theorem box27686_18_gram421_run0_eq : (box27686_18_gram420_left.bind (run row27686Orientation.signs 17 0x849398739810879391738073809198714031974087a39143a471a371437197417031)) = box27686_18_gram421_run0 := by decide +kernel

private theorem box27686_18_gram421_run : box27686_18_gram420_left.bind (run row27686Orientation.signs 17 0x849398739810879391738073809198714031974087a39143a471a371437197417031) = box27686_18_gram421_run0 :=
  box27686_18_gram421_run0_eq

private def box27686_18_gram421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram421_run0 0 0 1 10 (126806222895172) false).map Grid.toRows)
private def box27686_18_gram421_left : Option (Grid 12) := box27686_18_gram421_leftRows.map Grid.ofRows
private theorem box27686_18_gram421_left_eq : splitChild? row27686Orientation.signs box27686_18_gram421_run0 0 0 1 10 (126806222895172) false = box27686_18_gram421_left := by decide +kernel

private def box27686_18_gram421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram421_run0 0 0 1 10 (126806222895172) true).map Grid.toRows)
private def box27686_18_gram421_right : Option (Grid 12) := box27686_18_gram421_rightRows.map Grid.ofRows
private theorem box27686_18_gram421_right_eq : splitChild? row27686Orientation.signs box27686_18_gram421_run0 0 0 1 10 (126806222895172) true = box27686_18_gram421_right := by decide +kernel

private def box27686_18_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram421_left.bind (run row27686Orientation.signs 5 0xa094a983a073a471a371))).map Grid.toRows)
private def box27686_18_gram422_run0 : Option (Grid 12) := box27686_18_gram422_run0Rows.map Grid.ofRows
private theorem box27686_18_gram422_run0_eq : (box27686_18_gram421_left.bind (run row27686Orientation.signs 5 0xa094a983a073a471a371)) = box27686_18_gram422_run0 := by decide +kernel

private theorem box27686_18_gram422_run : box27686_18_gram421_left.bind (run row27686Orientation.signs 5 0xa094a983a073a471a371) = box27686_18_gram422_run0 :=
  box27686_18_gram422_run0_eq

def box27686_18_gram422 : Tree 12 := .close 5 0xa094a983a073a471a371
private theorem box27686_18_gram422_checked : box27686_18_gram422.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram421_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram422_run (by decide +kernel)

private def box27686_18_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram421_right.bind (run row27686Orientation.signs 16 0x40a880a4a094a9838073a341a490a94090a4a09487a3a983a073a471a371a041))).map Grid.toRows)
private def box27686_18_gram423_run0 : Option (Grid 12) := box27686_18_gram423_run0Rows.map Grid.ofRows
private theorem box27686_18_gram423_run0_eq : (box27686_18_gram421_right.bind (run row27686Orientation.signs 16 0x40a880a4a094a9838073a341a490a94090a4a09487a3a983a073a471a371a041)) = box27686_18_gram423_run0 := by decide +kernel

private theorem box27686_18_gram423_run : box27686_18_gram421_right.bind (run row27686Orientation.signs 16 0x40a880a4a094a9838073a341a490a94090a4a09487a3a983a073a471a371a041) = box27686_18_gram423_run0 :=
  box27686_18_gram423_run0_eq

def box27686_18_gram423 : Tree 12 := .close 16 0x40a880a4a094a9838073a341a490a94090a4a09487a3a983a073a471a371a041
private theorem box27686_18_gram423_checked : box27686_18_gram423.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram421_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram423_run (by decide +kernel)

def box27686_18_gram421 : Tree 12 := .split 17 0x849398739810879391738073809198714031974087a39143a471a371437197417031 1 10 (126806222895172) box27686_18_gram422 box27686_18_gram423
private theorem box27686_18_gram421_checked : box27686_18_gram421.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram420_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram421_run box27686_18_gram421_left_eq box27686_18_gram421_right_eq box27686_18_gram422_checked box27686_18_gram423_checked

private def box27686_18_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram420_right.bind (run row27686Orientation.signs 23 0x879384939840847184a78793849380919871a94097402173807397314031327087a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_18_gram424_run0 : Option (Grid 12) := box27686_18_gram424_run0Rows.map Grid.ofRows
private theorem box27686_18_gram424_run0_eq : (box27686_18_gram420_right.bind (run row27686Orientation.signs 23 0x879384939840847184a78793849380919871a94097402173807397314031327087a3a0739143a471a37143717031)) = box27686_18_gram424_run0 := by decide +kernel

private theorem box27686_18_gram424_run : box27686_18_gram420_right.bind (run row27686Orientation.signs 23 0x879384939840847184a78793849380919871a94097402173807397314031327087a3a0739143a471a37143717031) = box27686_18_gram424_run0 :=
  box27686_18_gram424_run0_eq

private def box27686_18_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram424_run0 0 0 1 10 (126806222895172) false).map Grid.toRows)
private def box27686_18_gram424_left : Option (Grid 12) := box27686_18_gram424_leftRows.map Grid.ofRows
private theorem box27686_18_gram424_left_eq : splitChild? row27686Orientation.signs box27686_18_gram424_run0 0 0 1 10 (126806222895172) false = box27686_18_gram424_left := by decide +kernel

private def box27686_18_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram424_run0 0 0 1 10 (126806222895172) true).map Grid.toRows)
private def box27686_18_gram424_right : Option (Grid 12) := box27686_18_gram424_rightRows.map Grid.ofRows
private theorem box27686_18_gram424_right_eq : splitChild? row27686Orientation.signs box27686_18_gram424_run0 0 0 1 10 (126806222895172) true = box27686_18_gram424_right := by decide +kernel

private def box27686_18_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram424_left.bind (run row27686Orientation.signs 22 0xa084a0738073809184717051a341a49050a9a0949574917497a387a390a3a983507375a154a1a471a371a341))).map Grid.toRows)
private def box27686_18_gram425_run0 : Option (Grid 12) := box27686_18_gram425_run0Rows.map Grid.ofRows
private theorem box27686_18_gram425_run0_eq : (box27686_18_gram424_left.bind (run row27686Orientation.signs 22 0xa084a0738073809184717051a341a49050a9a0949574917497a387a390a3a983507375a154a1a471a371a341)) = box27686_18_gram425_run0 := by decide +kernel

private theorem box27686_18_gram425_run : box27686_18_gram424_left.bind (run row27686Orientation.signs 22 0xa084a0738073809184717051a341a49050a9a0949574917497a387a390a3a983507375a154a1a471a371a341) = box27686_18_gram425_run0 :=
  box27686_18_gram425_run0_eq

def box27686_18_gram425 : Tree 12 := .close 22 0xa084a0738073809184717051a341a49050a9a0949574917497a387a390a3a983507375a154a1a471a371a341
private theorem box27686_18_gram425_checked : box27686_18_gram425.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram424_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram425_run (by decide +kernel)

private def box27686_18_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram424_right.bind (run row27686Orientation.signs 32 0x735252b6b573b273b792b281b3a9b7a8b198b1a5b265b57382738173ba81b781874192a0a940b3a9b1989174b19397839873917381738471a05187415031a940b398b794917497a387a392a390a3a9839873a2735273817384715371a341a041a940974087a390a3a983507375a1a471a371))).map Grid.toRows)
private def box27686_18_gram426_run0 : Option (Grid 12) := box27686_18_gram426_run0Rows.map Grid.ofRows
private theorem box27686_18_gram426_run0_eq : (box27686_18_gram424_right.bind (run row27686Orientation.signs 32 0x735252b6b573b273b792b281b3a9b7a8b198b1a5b265b57382738173ba81b781874192a0a940b3a9b1989174b19397839873917381738471a05187415031a940b398b794917497a387a392a390a3a9839873a2735273817384715371a341a041a940974087a390a3a983507375a1a471a371)) = box27686_18_gram426_run0 := by decide +kernel

private def box27686_18_gram426_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram426_run0.bind (run row27686Orientation.signs 25 0x735252b6b573b273b792b281b3a9b7a8b198b1a5b265b57382738173ba81b781874192a0a940b3a9b1989174b19397839873))).map Grid.toRows)
private def box27686_18_gram426_run32 : Option (Grid 12) := box27686_18_gram426_run32Rows.map Grid.ofRows
private theorem box27686_18_gram426_run32_eq : (box27686_18_gram426_run0.bind (run row27686Orientation.signs 25 0x735252b6b573b273b792b281b3a9b7a8b198b1a5b265b57382738173ba81b781874192a0a940b3a9b1989174b19397839873)) = box27686_18_gram426_run32 := by decide +kernel

private theorem box27686_18_gram426_run : box27686_18_gram424_right.bind (run row27686Orientation.signs 57 0x735252b6b573b273b792b281b3a9b7a8b198b1a5b265b57382738173ba81b781874192a0a940b3a9b1989174b19397839873917381738471a05187415031a940b398b794917497a387a392a390a3a9839873a2735273817384715371a341a041a940974087a390a3a983507375a1a471a371) = box27686_18_gram426_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x735252b6b573b273b792b281b3a9b7a8b198b1a5b265b57382738173ba81b781874192a0a940b3a9b1989174b19397839873917381738471a05187415031a940b398b794917497a387a392a390a3a9839873a2735273817384715371a341a041a940974087a390a3a983507375a1a471a371 box27686_18_gram426_run0_eq (box27686_18_gram426_run32_eq)

def box27686_18_gram426 : Tree 12 := .close 57 0x735252b6b573b273b792b281b3a9b7a8b198b1a5b265b57382738173ba81b781874192a0a940b3a9b1989174b19397839873917381738471a05187415031a940b398b794917497a387a392a390a3a9839873a2735273817384715371a341a041a940974087a390a3a983507375a1a471a371
private theorem box27686_18_gram426_checked : box27686_18_gram426.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram424_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram426_run (by decide +kernel)

def box27686_18_gram424 : Tree 12 := .split 23 0x879384939840847184a78793849380919871a94097402173807397314031327087a3a0739143a471a37143717031 1 10 (126806222895172) box27686_18_gram425 box27686_18_gram426
private theorem box27686_18_gram424_checked : box27686_18_gram424.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram420_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram424_run box27686_18_gram424_left_eq box27686_18_gram424_right_eq box27686_18_gram425_checked box27686_18_gram426_checked

def box27686_18_gram420 : Tree 12 := .split 0 0x0 1 7 (-103808708221116) box27686_18_gram421 box27686_18_gram424
private theorem box27686_18_gram420_checked : box27686_18_gram420.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram419_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram420_run box27686_18_gram420_left_eq box27686_18_gram420_right_eq box27686_18_gram421_checked box27686_18_gram424_checked

private theorem box27686_18_gram427_run : box27686_18_gram419_right.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram419_right :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram419_right

private def box27686_18_gram427_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram419_right 0 0 1 7 (-103808708221116) false).map Grid.toRows)
private def box27686_18_gram427_left : Option (Grid 12) := box27686_18_gram427_leftRows.map Grid.ofRows
private theorem box27686_18_gram427_left_eq : splitChild? row27686Orientation.signs box27686_18_gram419_right 0 0 1 7 (-103808708221116) false = box27686_18_gram427_left := by decide +kernel

private def box27686_18_gram427_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram419_right 0 0 1 7 (-103808708221116) true).map Grid.toRows)
private def box27686_18_gram427_right : Option (Grid 12) := box27686_18_gram427_rightRows.map Grid.ofRows
private theorem box27686_18_gram427_right_eq : splitChild? row27686Orientation.signs box27686_18_gram419_right 0 0 1 7 (-103808708221116) true = box27686_18_gram427_right := by decide +kernel

private def box27686_18_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram427_left.bind (run row27686Orientation.signs 32 0x40a8a0948493a98390738073a371437173a8a38797a387a387939873a341a490a9409840974087938493a983a073907380739871a3414031974087a391739143a471a371437197417031))).map Grid.toRows)
private def box27686_18_gram428_run0 : Option (Grid 12) := box27686_18_gram428_run0Rows.map Grid.ofRows
private theorem box27686_18_gram428_run0_eq : (box27686_18_gram427_left.bind (run row27686Orientation.signs 32 0x40a8a0948493a98390738073a371437173a8a38797a387a387939873a341a490a9409840974087938493a983a073907380739871a3414031974087a391739143a471a371437197417031)) = box27686_18_gram428_run0 := by decide +kernel

private def box27686_18_gram428_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram428_run0.bind (run row27686Orientation.signs 5 0x40a8a0948493a9839073))).map Grid.toRows)
private def box27686_18_gram428_run32 : Option (Grid 12) := box27686_18_gram428_run32Rows.map Grid.ofRows
private theorem box27686_18_gram428_run32_eq : (box27686_18_gram428_run0.bind (run row27686Orientation.signs 5 0x40a8a0948493a9839073)) = box27686_18_gram428_run32 := by decide +kernel

private theorem box27686_18_gram428_run : box27686_18_gram427_left.bind (run row27686Orientation.signs 37 0x40a8a0948493a98390738073a371437173a8a38797a387a387939873a341a490a9409840974087938493a983a073907380739871a3414031974087a391739143a471a371437197417031) = box27686_18_gram428_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x40a8a0948493a98390738073a371437173a8a38797a387a387939873a341a490a9409840974087938493a983a073907380739871a3414031974087a391739143a471a371437197417031 box27686_18_gram428_run0_eq (box27686_18_gram428_run32_eq)

def box27686_18_gram428 : Tree 12 := .close 37 0x40a8a0948493a98390738073a371437173a8a38797a387a387939873a341a490a9409840974087938493a983a073907380739871a3414031974087a391739143a471a371437197417031
private theorem box27686_18_gram428_checked : box27686_18_gram428.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram427_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram428_run (by decide +kernel)

private def box27686_18_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram427_right.bind (run row27686Orientation.signs 19 0x81738471b39887939873849398719740914087a3a341403132709143a471a371437197317031))).map Grid.toRows)
private def box27686_18_gram429_run0 : Option (Grid 12) := box27686_18_gram429_run0Rows.map Grid.ofRows
private theorem box27686_18_gram429_run0_eq : (box27686_18_gram427_right.bind (run row27686Orientation.signs 19 0x81738471b39887939873849398719740914087a3a341403132709143a471a371437197317031)) = box27686_18_gram429_run0 := by decide +kernel

private theorem box27686_18_gram429_run : box27686_18_gram427_right.bind (run row27686Orientation.signs 19 0x81738471b39887939873849398719740914087a3a341403132709143a471a371437197317031) = box27686_18_gram429_run0 :=
  box27686_18_gram429_run0_eq

private def box27686_18_gram429_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram429_run0 0 0 1 10 (126806222895172) false).map Grid.toRows)
private def box27686_18_gram429_left : Option (Grid 12) := box27686_18_gram429_leftRows.map Grid.ofRows
private theorem box27686_18_gram429_left_eq : splitChild? row27686Orientation.signs box27686_18_gram429_run0 0 0 1 10 (126806222895172) false = box27686_18_gram429_left := by decide +kernel

private def box27686_18_gram429_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram429_run0 0 0 1 10 (126806222895172) true).map Grid.toRows)
private def box27686_18_gram429_right : Option (Grid 12) := box27686_18_gram429_rightRows.map Grid.ofRows
private theorem box27686_18_gram429_right_eq : splitChild? row27686Orientation.signs box27686_18_gram429_run0 0 0 1 10 (126806222895172) true = box27686_18_gram429_right := by decide +kernel

private def box27686_18_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram429_left.bind (run row27686Orientation.signs 9 0x80a4a094a983a073807387a1a471a371a341))).map Grid.toRows)
private def box27686_18_gram430_run0 : Option (Grid 12) := box27686_18_gram430_run0Rows.map Grid.ofRows
private theorem box27686_18_gram430_run0_eq : (box27686_18_gram429_left.bind (run row27686Orientation.signs 9 0x80a4a094a983a073807387a1a471a371a341)) = box27686_18_gram430_run0 := by decide +kernel

private theorem box27686_18_gram430_run : box27686_18_gram429_left.bind (run row27686Orientation.signs 9 0x80a4a094a983a073807387a1a471a371a341) = box27686_18_gram430_run0 :=
  box27686_18_gram430_run0_eq

def box27686_18_gram430 : Tree 12 := .close 9 0x80a4a094a983a073807387a1a471a371a341
private theorem box27686_18_gram430_checked : box27686_18_gram430.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram429_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram430_run (by decide +kernel)

private def box27686_18_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram429_right.bind (run row27686Orientation.signs 25 0x52b6b265b2a3b573a273ba81b781b398b198b794917498a3b193a983978398738173a341a94087a35273a07375a1a471a341))).map Grid.toRows)
private def box27686_18_gram431_run0 : Option (Grid 12) := box27686_18_gram431_run0Rows.map Grid.ofRows
private theorem box27686_18_gram431_run0_eq : (box27686_18_gram429_right.bind (run row27686Orientation.signs 25 0x52b6b265b2a3b573a273ba81b781b398b198b794917498a3b193a983978398738173a341a94087a35273a07375a1a471a341)) = box27686_18_gram431_run0 := by decide +kernel

private theorem box27686_18_gram431_run : box27686_18_gram429_right.bind (run row27686Orientation.signs 25 0x52b6b265b2a3b573a273ba81b781b398b198b794917498a3b193a983978398738173a341a94087a35273a07375a1a471a341) = box27686_18_gram431_run0 :=
  box27686_18_gram431_run0_eq

def box27686_18_gram431 : Tree 12 := .close 25 0x52b6b265b2a3b573a273ba81b781b398b198b794917498a3b193a983978398738173a341a94087a35273a07375a1a471a341
private theorem box27686_18_gram431_checked : box27686_18_gram431.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram429_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram431_run (by decide +kernel)

def box27686_18_gram429 : Tree 12 := .split 19 0x81738471b39887939873849398719740914087a3a341403132709143a471a371437197317031 1 10 (126806222895172) box27686_18_gram430 box27686_18_gram431
private theorem box27686_18_gram429_checked : box27686_18_gram429.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram427_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram429_run box27686_18_gram429_left_eq box27686_18_gram429_right_eq box27686_18_gram430_checked box27686_18_gram431_checked

def box27686_18_gram427 : Tree 12 := .split 0 0x0 1 7 (-103808708221116) box27686_18_gram428 box27686_18_gram429
private theorem box27686_18_gram427_checked : box27686_18_gram427.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram419_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram427_run box27686_18_gram427_left_eq box27686_18_gram427_right_eq box27686_18_gram428_checked box27686_18_gram429_checked

def box27686_18_gram419 : Tree 12 := .split 0 0x0 3 7 (4846927394696) box27686_18_gram420 box27686_18_gram427
theorem box27686_18_gram419_checked : box27686_18_gram419.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram418_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram419_run box27686_18_gram419_left_eq box27686_18_gram419_right_eq box27686_18_gram420_checked box27686_18_gram427_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
