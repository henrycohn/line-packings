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
private theorem box27686_18_gram448_run : box27686_18_gram432_right.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram432_right :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram432_right

private def box27686_18_gram448_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram432_right 0 0 1 10 (149803737569230) false).map Grid.toRows)
private def box27686_18_gram448_left : Option (Grid 12) := box27686_18_gram448_leftRows.map Grid.ofRows
private theorem box27686_18_gram448_left_eq : splitChild? row27686Orientation.signs box27686_18_gram432_right 0 0 1 10 (149803737569230) false = box27686_18_gram448_left := by decide +kernel

private def box27686_18_gram448_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram432_right 0 0 1 10 (149803737569230) true).map Grid.toRows)
private def box27686_18_gram448_right : Option (Grid 12) := box27686_18_gram448_rightRows.map Grid.ofRows
private theorem box27686_18_gram448_right_eq : splitChild? row27686Orientation.signs box27686_18_gram432_right 0 0 1 10 (149803737569230) true = box27686_18_gram448_right := by decide +kernel

private def box27686_18_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram448_left.bind (run row27686Orientation.signs 6 0x87a3a051a341507375a1a471))).map Grid.toRows)
private def box27686_18_gram449_run0 : Option (Grid 12) := box27686_18_gram449_run0Rows.map Grid.ofRows
private theorem box27686_18_gram449_run0_eq : (box27686_18_gram448_left.bind (run row27686Orientation.signs 6 0x87a3a051a341507375a1a471)) = box27686_18_gram449_run0 := by decide +kernel

private theorem box27686_18_gram449_run : box27686_18_gram448_left.bind (run row27686Orientation.signs 6 0x87a3a051a341507375a1a471) = box27686_18_gram449_run0 :=
  box27686_18_gram449_run0_eq

private def box27686_18_gram449_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram449_run0 0 0 1 7 (-103808708221116) false).map Grid.toRows)
private def box27686_18_gram449_left : Option (Grid 12) := box27686_18_gram449_leftRows.map Grid.ofRows
private theorem box27686_18_gram449_left_eq : splitChild? row27686Orientation.signs box27686_18_gram449_run0 0 0 1 7 (-103808708221116) false = box27686_18_gram449_left := by decide +kernel

private def box27686_18_gram449_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram449_run0 0 0 1 7 (-103808708221116) true).map Grid.toRows)
private def box27686_18_gram449_right : Option (Grid 12) := box27686_18_gram449_rightRows.map Grid.ofRows
private theorem box27686_18_gram449_right_eq : splitChild? row27686Orientation.signs box27686_18_gram449_run0 0 0 1 7 (-103808708221116) true = box27686_18_gram449_right := by decide +kernel

private def box27686_18_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram449_left.bind (run row27686Orientation.signs 32 0x5372753252b6b2a3ba83b573a273b781a341a490b3a9b398b794b194917497a390a387938193a98398739173a0515031a9409840974084a797a387a390a38493a9835371a051a341503140313270a9409810a0738073914375a1a471a371537143717031))).map Grid.toRows)
private def box27686_18_gram450_run0 : Option (Grid 12) := box27686_18_gram450_run0Rows.map Grid.ofRows
private theorem box27686_18_gram450_run0_eq : (box27686_18_gram449_left.bind (run row27686Orientation.signs 32 0x5372753252b6b2a3ba83b573a273b781a341a490b3a9b398b794b194917497a390a387938193a98398739173a0515031a9409840974084a797a387a390a38493a9835371a051a341503140313270a9409810a0738073914375a1a471a371537143717031)) = box27686_18_gram450_run0 := by decide +kernel

private def box27686_18_gram450_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram450_run0.bind (run row27686Orientation.signs 18 0x5372753252b6b2a3ba83b573a273b781a341a490b3a9b398b794b194917497a390a38793))).map Grid.toRows)
private def box27686_18_gram450_run32 : Option (Grid 12) := box27686_18_gram450_run32Rows.map Grid.ofRows
private theorem box27686_18_gram450_run32_eq : (box27686_18_gram450_run0.bind (run row27686Orientation.signs 18 0x5372753252b6b2a3ba83b573a273b781a341a490b3a9b398b794b194917497a390a38793)) = box27686_18_gram450_run32 := by decide +kernel

private theorem box27686_18_gram450_run : box27686_18_gram449_left.bind (run row27686Orientation.signs 50 0x5372753252b6b2a3ba83b573a273b781a341a490b3a9b398b794b194917497a390a387938193a98398739173a0515031a9409840974084a797a387a390a38493a9835371a051a341503140313270a9409810a0738073914375a1a471a371537143717031) = box27686_18_gram450_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x5372753252b6b2a3ba83b573a273b781a341a490b3a9b398b794b194917497a390a387938193a98398739173a0515031a9409840974084a797a387a390a38493a9835371a051a341503140313270a9409810a0738073914375a1a471a371537143717031 box27686_18_gram450_run0_eq (box27686_18_gram450_run32_eq)

def box27686_18_gram450 : Tree 12 := .close 50 0x5372753252b6b2a3ba83b573a273b781a341a490b3a9b398b794b194917497a390a387938193a98398739173a0515031a9409840974084a797a387a390a38493a9835371a051a341503140313270a9409810a0738073914375a1a471a371537143717031
private theorem box27686_18_gram450_checked : box27686_18_gram450.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram449_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram450_run (by decide +kernel)

private def box27686_18_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram449_right.bind (run row27686Orientation.signs 24 0xa9409840974097a387a390a38493a983a0738471a3414031a940981084a7a0738073914387a175a1a471637143717031))).map Grid.toRows)
private def box27686_18_gram451_run0 : Option (Grid 12) := box27686_18_gram451_run0Rows.map Grid.ofRows
private theorem box27686_18_gram451_run0_eq : (box27686_18_gram449_right.bind (run row27686Orientation.signs 24 0xa9409840974097a387a390a38493a983a0738471a3414031a940981084a7a0738073914387a175a1a471637143717031)) = box27686_18_gram451_run0 := by decide +kernel

private theorem box27686_18_gram451_run : box27686_18_gram449_right.bind (run row27686Orientation.signs 24 0xa9409840974097a387a390a38493a983a0738471a3414031a940981084a7a0738073914387a175a1a471637143717031) = box27686_18_gram451_run0 :=
  box27686_18_gram451_run0_eq

private def box27686_18_gram451_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram451_run0 0 0 3 7 (10801356714098) false).map Grid.toRows)
private def box27686_18_gram451_left : Option (Grid 12) := box27686_18_gram451_leftRows.map Grid.ofRows
private theorem box27686_18_gram451_left_eq : splitChild? row27686Orientation.signs box27686_18_gram451_run0 0 0 3 7 (10801356714098) false = box27686_18_gram451_left := by decide +kernel

private def box27686_18_gram451_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram451_run0 0 0 3 7 (10801356714098) true).map Grid.toRows)
private def box27686_18_gram451_right : Option (Grid 12) := box27686_18_gram451_rightRows.map Grid.ofRows
private theorem box27686_18_gram451_right_eq : splitChild? row27686Orientation.signs box27686_18_gram451_run0 0 0 3 7 (10801356714098) true = box27686_18_gram451_right := by decide +kernel

private def box27686_18_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram451_left.bind (run row27686Orientation.signs 32 0x71656173763263b996b8b3759673b792769296718621b39861a5b2659873b573827391738173a65376929672635292a0a9409740b398b79497a387a392a390a38793a983b7839873a27352732173a0736372a341403132709740b39887a387939873a371537143717031))).map Grid.toRows)
private def box27686_18_gram452_run0 : Option (Grid 12) := box27686_18_gram452_run0Rows.map Grid.ofRows
private theorem box27686_18_gram452_run0_eq : (box27686_18_gram451_left.bind (run row27686Orientation.signs 32 0x71656173763263b996b8b3759673b792769296718621b39861a5b2659873b573827391738173a65376929672635292a0a9409740b398b79497a387a392a390a38793a983b7839873a27352732173a0736372a341403132709740b39887a387939873a371537143717031)) = box27686_18_gram452_run0 := by decide +kernel

private def box27686_18_gram452_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram452_run0.bind (run row27686Orientation.signs 21 0x71656173763263b996b8b3759673b792769296718621b39861a5b2659873b573827391738173a6537692))).map Grid.toRows)
private def box27686_18_gram452_run32 : Option (Grid 12) := box27686_18_gram452_run32Rows.map Grid.ofRows
private theorem box27686_18_gram452_run32_eq : (box27686_18_gram452_run0.bind (run row27686Orientation.signs 21 0x71656173763263b996b8b3759673b792769296718621b39861a5b2659873b573827391738173a6537692)) = box27686_18_gram452_run32 := by decide +kernel

private theorem box27686_18_gram452_run : box27686_18_gram451_left.bind (run row27686Orientation.signs 53 0x71656173763263b996b8b3759673b792769296718621b39861a5b2659873b573827391738173a65376929672635292a0a9409740b398b79497a387a392a390a38793a983b7839873a27352732173a0736372a341403132709740b39887a387939873a371537143717031) = box27686_18_gram452_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x71656173763263b996b8b3759673b792769296718621b39861a5b2659873b573827391738173a65376929672635292a0a9409740b398b79497a387a392a390a38793a983b7839873a27352732173a0736372a341403132709740b39887a387939873a371537143717031 box27686_18_gram452_run0_eq (box27686_18_gram452_run32_eq)

def box27686_18_gram452 : Tree 12 := .close 53 0x71656173763263b996b8b3759673b792769296718621b39861a5b2659873b573827391738173a65376929672635292a0a9409740b398b79497a387a392a390a38793a983b7839873a27352732173a0736372a341403132709740b39887a387939873a371537143717031
private theorem box27686_18_gram452_checked : box27686_18_gram452.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram451_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram452_run (by decide +kernel)

private def box27686_18_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram451_right.bind (run row27686Orientation.signs 32 0xa15252b6b2a3ba83b573b79292a0a9409740b3a9b398b79497a392a390a3a9839873a27352732173a073a34140313270a940974087a390a3a9839873a073a371537143717031))).map Grid.toRows)
private def box27686_18_gram453_run0 : Option (Grid 12) := box27686_18_gram453_run0Rows.map Grid.ofRows
private theorem box27686_18_gram453_run0_eq : (box27686_18_gram451_right.bind (run row27686Orientation.signs 32 0xa15252b6b2a3ba83b573b79292a0a9409740b3a9b398b79497a392a390a3a9839873a27352732173a073a34140313270a940974087a390a3a9839873a073a371537143717031)) = box27686_18_gram453_run0 := by decide +kernel

private def box27686_18_gram453_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram453_run0.bind (run row27686Orientation.signs 3 0xa15252b6b2a3))).map Grid.toRows)
private def box27686_18_gram453_run32 : Option (Grid 12) := box27686_18_gram453_run32Rows.map Grid.ofRows
private theorem box27686_18_gram453_run32_eq : (box27686_18_gram453_run0.bind (run row27686Orientation.signs 3 0xa15252b6b2a3)) = box27686_18_gram453_run32 := by decide +kernel

private theorem box27686_18_gram453_run : box27686_18_gram451_right.bind (run row27686Orientation.signs 35 0xa15252b6b2a3ba83b573b79292a0a9409740b3a9b398b79497a392a390a3a9839873a27352732173a073a34140313270a940974087a390a3a9839873a073a371537143717031) = box27686_18_gram453_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0xa15252b6b2a3ba83b573b79292a0a9409740b3a9b398b79497a392a390a3a9839873a27352732173a073a34140313270a940974087a390a3a9839873a073a371537143717031 box27686_18_gram453_run0_eq (box27686_18_gram453_run32_eq)

def box27686_18_gram453 : Tree 12 := .close 35 0xa15252b6b2a3ba83b573b79292a0a9409740b3a9b398b79497a392a390a3a9839873a27352732173a073a34140313270a940974087a390a3a9839873a073a371537143717031
private theorem box27686_18_gram453_checked : box27686_18_gram453.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram451_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram453_run (by decide +kernel)

def box27686_18_gram451 : Tree 12 := .split 24 0xa9409840974097a387a390a38493a983a0738471a3414031a940981084a7a0738073914387a175a1a471637143717031 3 7 (10801356714098) box27686_18_gram452 box27686_18_gram453
private theorem box27686_18_gram451_checked : box27686_18_gram451.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram449_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram451_run box27686_18_gram451_left_eq box27686_18_gram451_right_eq box27686_18_gram452_checked box27686_18_gram453_checked

def box27686_18_gram449 : Tree 12 := .split 6 0x87a3a051a341507375a1a471 1 7 (-103808708221116) box27686_18_gram450 box27686_18_gram451
private theorem box27686_18_gram449_checked : box27686_18_gram449.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram448_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram449_run box27686_18_gram449_left_eq box27686_18_gram449_right_eq box27686_18_gram450_checked box27686_18_gram451_checked

private def box27686_18_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram448_right.bind (run row27686Orientation.signs 9 0x98a397a3a94084a787a3a051a341a471a041))).map Grid.toRows)
private def box27686_18_gram454_run0 : Option (Grid 12) := box27686_18_gram454_run0Rows.map Grid.ofRows
private theorem box27686_18_gram454_run0_eq : (box27686_18_gram448_right.bind (run row27686Orientation.signs 9 0x98a397a3a94084a787a3a051a341a471a041)) = box27686_18_gram454_run0 := by decide +kernel

private theorem box27686_18_gram454_run : box27686_18_gram448_right.bind (run row27686Orientation.signs 9 0x98a397a3a94084a787a3a051a341a471a041) = box27686_18_gram454_run0 :=
  box27686_18_gram454_run0_eq

private def box27686_18_gram454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram454_run0 0 0 1 7 (-103808708221116) false).map Grid.toRows)
private def box27686_18_gram454_left : Option (Grid 12) := box27686_18_gram454_leftRows.map Grid.ofRows
private theorem box27686_18_gram454_left_eq : splitChild? row27686Orientation.signs box27686_18_gram454_run0 0 0 1 7 (-103808708221116) false = box27686_18_gram454_left := by decide +kernel

private def box27686_18_gram454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram454_run0 0 0 1 7 (-103808708221116) true).map Grid.toRows)
private def box27686_18_gram454_right : Option (Grid 12) := box27686_18_gram454_rightRows.map Grid.ofRows
private theorem box27686_18_gram454_right_eq : splitChild? row27686Orientation.signs box27686_18_gram454_run0 0 0 1 7 (-103808708221116) true = box27686_18_gram454_right := by decide +kernel

private def box27686_18_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram454_left.bind (run row27686Orientation.signs 14 0x8793974087a35371a341403198408493807375a1a471847143717031))).map Grid.toRows)
private def box27686_18_gram455_run0 : Option (Grid 12) := box27686_18_gram455_run0Rows.map Grid.ofRows
private theorem box27686_18_gram455_run0_eq : (box27686_18_gram454_left.bind (run row27686Orientation.signs 14 0x8793974087a35371a341403198408493807375a1a471847143717031)) = box27686_18_gram455_run0 := by decide +kernel

private theorem box27686_18_gram455_run : box27686_18_gram454_left.bind (run row27686Orientation.signs 14 0x8793974087a35371a341403198408493807375a1a471847143717031) = box27686_18_gram455_run0 :=
  box27686_18_gram455_run0_eq

private def box27686_18_gram455_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram455_run0 0 0 3 7 (10801356714098) false).map Grid.toRows)
private def box27686_18_gram455_left : Option (Grid 12) := box27686_18_gram455_leftRows.map Grid.ofRows
private theorem box27686_18_gram455_left_eq : splitChild? row27686Orientation.signs box27686_18_gram455_run0 0 0 3 7 (10801356714098) false = box27686_18_gram455_left := by decide +kernel

private def box27686_18_gram455_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram455_run0 0 0 3 7 (10801356714098) true).map Grid.toRows)
private def box27686_18_gram455_right : Option (Grid 12) := box27686_18_gram455_rightRows.map Grid.ofRows
private theorem box27686_18_gram455_right_eq : splitChild? row27686Orientation.signs box27686_18_gram455_run0 0 0 3 7 (10801356714098) true = box27686_18_gram455_right := by decide +kernel

private def box27686_18_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram455_left.bind (run row27686Orientation.signs 27 0x735252b6b2a3b5735273ba81b781b398b198b7948793b19397839873a27391738173a34132709740b39887a387939873907343717031))).map Grid.toRows)
private def box27686_18_gram456_run0 : Option (Grid 12) := box27686_18_gram456_run0Rows.map Grid.ofRows
private theorem box27686_18_gram456_run0_eq : (box27686_18_gram455_left.bind (run row27686Orientation.signs 27 0x735252b6b2a3b5735273ba81b781b398b198b7948793b19397839873a27391738173a34132709740b39887a387939873907343717031)) = box27686_18_gram456_run0 := by decide +kernel

private theorem box27686_18_gram456_run : box27686_18_gram455_left.bind (run row27686Orientation.signs 27 0x735252b6b2a3b5735273ba81b781b398b198b7948793b19397839873a27391738173a34132709740b39887a387939873907343717031) = box27686_18_gram456_run0 :=
  box27686_18_gram456_run0_eq

def box27686_18_gram456 : Tree 12 := .close 27 0x735252b6b2a3b5735273ba81b781b398b198b7948793b19397839873a27391738173a34132709740b39887a387939873907343717031
private theorem box27686_18_gram456_checked : box27686_18_gram456.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram455_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram456_run (by decide +kernel)

private def box27686_18_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram455_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573ba32b732b781b398b198b2659873b57397409140b7a8b39887a38793b193ba83b7839873a273527391739073a341403132709740b398987343717031))).map Grid.toRows)
private def box27686_18_gram457_run0 : Option (Grid 12) := box27686_18_gram457_run0Rows.map Grid.ofRows
private theorem box27686_18_gram457_run0_eq : (box27686_18_gram455_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573ba32b732b781b398b198b2659873b57397409140b7a8b39887a38793b193ba83b7839873a273527391739073a341403132709740b398987343717031)) = box27686_18_gram457_run0 := by decide +kernel

private def box27686_18_gram457_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram457_run0.bind (run row27686Orientation.signs 1 0x52b6))).map Grid.toRows)
private def box27686_18_gram457_run32 : Option (Grid 12) := box27686_18_gram457_run32Rows.map Grid.ofRows
private theorem box27686_18_gram457_run32_eq : (box27686_18_gram457_run0.bind (run row27686Orientation.signs 1 0x52b6)) = box27686_18_gram457_run32 := by decide +kernel

private theorem box27686_18_gram457_run : box27686_18_gram455_right.bind (run row27686Orientation.signs 33 0x52b6b2a3b573ba32b732b781b398b198b2659873b57397409140b7a8b39887a38793b193ba83b7839873a273527391739073a341403132709740b398987343717031) = box27686_18_gram457_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x52b6b2a3b573ba32b732b781b398b198b2659873b57397409140b7a8b39887a38793b193ba83b7839873a273527391739073a341403132709740b398987343717031 box27686_18_gram457_run0_eq (box27686_18_gram457_run32_eq)

def box27686_18_gram457 : Tree 12 := .close 33 0x52b6b2a3b573ba32b732b781b398b198b2659873b57397409140b7a8b39887a38793b193ba83b7839873a273527391739073a341403132709740b398987343717031
private theorem box27686_18_gram457_checked : box27686_18_gram457.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram455_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram457_run (by decide +kernel)

def box27686_18_gram455 : Tree 12 := .split 14 0x8793974087a35371a341403198408493807375a1a471847143717031 3 7 (10801356714098) box27686_18_gram456 box27686_18_gram457
private theorem box27686_18_gram455_checked : box27686_18_gram455.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram454_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram455_run box27686_18_gram455_left_eq box27686_18_gram455_right_eq box27686_18_gram456_checked box27686_18_gram457_checked

private def box27686_18_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram454_right.bind (run row27686Orientation.signs 15 0xa9409840a051a341403197a384938073507375a1a4718471a37143717031))).map Grid.toRows)
private def box27686_18_gram458_run0 : Option (Grid 12) := box27686_18_gram458_run0Rows.map Grid.ofRows
private theorem box27686_18_gram458_run0_eq : (box27686_18_gram454_right.bind (run row27686Orientation.signs 15 0xa9409840a051a341403197a384938073507375a1a4718471a37143717031)) = box27686_18_gram458_run0 := by decide +kernel

private theorem box27686_18_gram458_run : box27686_18_gram454_right.bind (run row27686Orientation.signs 15 0xa9409840a051a341403197a384938073507375a1a4718471a37143717031) = box27686_18_gram458_run0 :=
  box27686_18_gram458_run0_eq

private def box27686_18_gram458_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram458_run0 0 0 3 7 (10801356714098) false).map Grid.toRows)
private def box27686_18_gram458_left : Option (Grid 12) := box27686_18_gram458_leftRows.map Grid.ofRows
private theorem box27686_18_gram458_left_eq : splitChild? row27686Orientation.signs box27686_18_gram458_run0 0 0 3 7 (10801356714098) false = box27686_18_gram458_left := by decide +kernel

private def box27686_18_gram458_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram458_run0 0 0 3 7 (10801356714098) true).map Grid.toRows)
private def box27686_18_gram458_right : Option (Grid 12) := box27686_18_gram458_rightRows.map Grid.ofRows
private theorem box27686_18_gram458_right_eq : splitChild? row27686Orientation.signs box27686_18_gram458_run0 0 0 3 7 (10801356714098) true = box27686_18_gram458_right := by decide +kernel

private def box27686_18_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram458_left.bind (run row27686Orientation.signs 32 0x7693967363729762769196717621632192a09740914096b861a592a376a2a6218621a94061a5a675827391738173a653635290a387939873a27352732173a07363725371a34140313270a940974087a375a390a3a073537143717031))).map Grid.toRows)
private def box27686_18_gram459_run0 : Option (Grid 12) := box27686_18_gram459_run0Rows.map Grid.ofRows
private theorem box27686_18_gram459_run0_eq : (box27686_18_gram458_left.bind (run row27686Orientation.signs 32 0x7693967363729762769196717621632192a09740914096b861a592a376a2a6218621a94061a5a675827391738173a653635290a387939873a27352732173a07363725371a34140313270a940974087a375a390a3a073537143717031)) = box27686_18_gram459_run0 := by decide +kernel

private def box27686_18_gram459_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram459_run0.bind (run row27686Orientation.signs 14 0x7693967363729762769196717621632192a09740914096b861a592a3))).map Grid.toRows)
private def box27686_18_gram459_run32 : Option (Grid 12) := box27686_18_gram459_run32Rows.map Grid.ofRows
private theorem box27686_18_gram459_run32_eq : (box27686_18_gram459_run0.bind (run row27686Orientation.signs 14 0x7693967363729762769196717621632192a09740914096b861a592a3)) = box27686_18_gram459_run32 := by decide +kernel

private theorem box27686_18_gram459_run : box27686_18_gram458_left.bind (run row27686Orientation.signs 46 0x7693967363729762769196717621632192a09740914096b861a592a376a2a6218621a94061a5a675827391738173a653635290a387939873a27352732173a07363725371a34140313270a940974087a375a390a3a073537143717031) = box27686_18_gram459_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x7693967363729762769196717621632192a09740914096b861a592a376a2a6218621a94061a5a675827391738173a653635290a387939873a27352732173a07363725371a34140313270a940974087a375a390a3a073537143717031 box27686_18_gram459_run0_eq (box27686_18_gram459_run32_eq)

def box27686_18_gram459 : Tree 12 := .close 46 0x7693967363729762769196717621632192a09740914096b861a592a376a2a6218621a94061a5a675827391738173a653635290a387939873a27352732173a07363725371a34140313270a940974087a375a390a3a073537143717031
private theorem box27686_18_gram459_checked : box27686_18_gram459.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram458_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram459_run (by decide +kernel)

private def box27686_18_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram458_right.bind (run row27686Orientation.signs 32 0x96b898b69671862176219740914096b861a590a3987382739173817376a2a6218621a940974061a590a3879398738273a6536352a9409740a67587a3a27352732173a0736372a3414031327075a3537143717031))).map Grid.toRows)
private def box27686_18_gram460_run0 : Option (Grid 12) := box27686_18_gram460_run0Rows.map Grid.ofRows
private theorem box27686_18_gram460_run0_eq : (box27686_18_gram458_right.bind (run row27686Orientation.signs 32 0x96b898b69671862176219740914096b861a590a3987382739173817376a2a6218621a940974061a590a3879398738273a6536352a9409740a67587a3a27352732173a0736372a3414031327075a3537143717031)) = box27686_18_gram460_run0 := by decide +kernel

private def box27686_18_gram460_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram460_run0.bind (run row27686Orientation.signs 10 0x96b898b69671862176219740914096b861a590a3))).map Grid.toRows)
private def box27686_18_gram460_run32 : Option (Grid 12) := box27686_18_gram460_run32Rows.map Grid.ofRows
private theorem box27686_18_gram460_run32_eq : (box27686_18_gram460_run0.bind (run row27686Orientation.signs 10 0x96b898b69671862176219740914096b861a590a3)) = box27686_18_gram460_run32 := by decide +kernel

private theorem box27686_18_gram460_run : box27686_18_gram458_right.bind (run row27686Orientation.signs 42 0x96b898b69671862176219740914096b861a590a3987382739173817376a2a6218621a940974061a590a3879398738273a6536352a9409740a67587a3a27352732173a0736372a3414031327075a3537143717031) = box27686_18_gram460_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x96b898b69671862176219740914096b861a590a3987382739173817376a2a6218621a940974061a590a3879398738273a6536352a9409740a67587a3a27352732173a0736372a3414031327075a3537143717031 box27686_18_gram460_run0_eq (box27686_18_gram460_run32_eq)

def box27686_18_gram460 : Tree 12 := .close 42 0x96b898b69671862176219740914096b861a590a3987382739173817376a2a6218621a940974061a590a3879398738273a6536352a9409740a67587a3a27352732173a0736372a3414031327075a3537143717031
private theorem box27686_18_gram460_checked : box27686_18_gram460.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram458_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram460_run (by decide +kernel)

def box27686_18_gram458 : Tree 12 := .split 15 0xa9409840a051a341403197a384938073507375a1a4718471a37143717031 3 7 (10801356714098) box27686_18_gram459 box27686_18_gram460
private theorem box27686_18_gram458_checked : box27686_18_gram458.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram454_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram458_run box27686_18_gram458_left_eq box27686_18_gram458_right_eq box27686_18_gram459_checked box27686_18_gram460_checked

def box27686_18_gram454 : Tree 12 := .split 9 0x98a397a3a94084a787a3a051a341a471a041 1 7 (-103808708221116) box27686_18_gram455 box27686_18_gram458
private theorem box27686_18_gram454_checked : box27686_18_gram454.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram448_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram454_run box27686_18_gram454_left_eq box27686_18_gram454_right_eq box27686_18_gram455_checked box27686_18_gram458_checked

def box27686_18_gram448 : Tree 12 := .split 0 0x0 1 10 (149803737569230) box27686_18_gram449 box27686_18_gram454
theorem box27686_18_gram448_checked : box27686_18_gram448.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram432_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram448_run box27686_18_gram448_left_eq box27686_18_gram448_right_eq box27686_18_gram449_checked box27686_18_gram454_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
