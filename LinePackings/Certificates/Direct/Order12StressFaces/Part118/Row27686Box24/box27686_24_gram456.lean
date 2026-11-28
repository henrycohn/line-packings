module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

/-! # Gram checks for row 27686 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_24_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram455_left.bind (run row27686Orientation.signs 6 0x4375957475a154a1a4719731))).map Grid.toRows)
private def box27686_24_gram456_run0 : Option (Grid 12) := box27686_24_gram456_run0Rows.map Grid.ofRows
private theorem box27686_24_gram456_run0_eq : (box27686_24_gram455_left.bind (run row27686Orientation.signs 6 0x4375957475a154a1a4719731)) = box27686_24_gram456_run0 := by decide +kernel

private theorem box27686_24_gram456_run : box27686_24_gram455_left.bind (run row27686Orientation.signs 6 0x4375957475a154a1a4719731) = box27686_24_gram456_run0 :=
  box27686_24_gram456_run0_eq

private def box27686_24_gram456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram456_run0 0 0 1 10 (138135870843436) false).map Grid.toRows)
private def box27686_24_gram456_left : Option (Grid 12) := box27686_24_gram456_leftRows.map Grid.ofRows
private theorem box27686_24_gram456_left_eq : splitChild? row27686Orientation.signs box27686_24_gram456_run0 0 0 1 10 (138135870843436) false = box27686_24_gram456_left := by decide +kernel

private def box27686_24_gram456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram456_run0 0 0 1 10 (138135870843436) true).map Grid.toRows)
private def box27686_24_gram456_right : Option (Grid 12) := box27686_24_gram456_rightRows.map Grid.ofRows
private theorem box27686_24_gram456_right_eq : splitChild? row27686Orientation.signs box27686_24_gram456_run0 0 0 1 10 (138135870843436) true = box27686_24_gram456_right := by decide +kernel

private theorem box27686_24_gram457_run : box27686_24_gram456_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram456_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram456_left

private def box27686_24_gram457_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram456_left 0 0 1 7 (-98075804620232) false).map Grid.toRows)
private def box27686_24_gram457_left : Option (Grid 12) := box27686_24_gram457_leftRows.map Grid.ofRows
private theorem box27686_24_gram457_left_eq : splitChild? row27686Orientation.signs box27686_24_gram456_left 0 0 1 7 (-98075804620232) false = box27686_24_gram457_left := by decide +kernel

private def box27686_24_gram457_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram456_left 0 0 1 7 (-98075804620232) true).map Grid.toRows)
private def box27686_24_gram457_right : Option (Grid 12) := box27686_24_gram457_rightRows.map Grid.ofRows
private theorem box27686_24_gram457_right_eq : splitChild? row27686Orientation.signs box27686_24_gram456_left 0 0 1 7 (-98075804620232) true = box27686_24_gram457_right := by decide +kernel

private def box27686_24_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram457_left.bind (run row27686Orientation.signs 6 0x983170314031914343717341))).map Grid.toRows)
private def box27686_24_gram458_run0 : Option (Grid 12) := box27686_24_gram458_run0Rows.map Grid.ofRows
private theorem box27686_24_gram458_run0_eq : (box27686_24_gram457_left.bind (run row27686Orientation.signs 6 0x983170314031914343717341)) = box27686_24_gram458_run0 := by decide +kernel

private theorem box27686_24_gram458_run : box27686_24_gram457_left.bind (run row27686Orientation.signs 6 0x983170314031914343717341) = box27686_24_gram458_run0 :=
  box27686_24_gram458_run0_eq

private def box27686_24_gram458_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram458_run0 0 0 1 10 (127816433786625) false).map Grid.toRows)
private def box27686_24_gram458_left : Option (Grid 12) := box27686_24_gram458_leftRows.map Grid.ofRows
private theorem box27686_24_gram458_left_eq : splitChild? row27686Orientation.signs box27686_24_gram458_run0 0 0 1 10 (127816433786625) false = box27686_24_gram458_left := by decide +kernel

private def box27686_24_gram458_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram458_run0 0 0 1 10 (127816433786625) true).map Grid.toRows)
private def box27686_24_gram458_right : Option (Grid 12) := box27686_24_gram458_rightRows.map Grid.ofRows
private theorem box27686_24_gram458_right_eq : splitChild? row27686Orientation.signs box27686_24_gram458_run0 0 0 1 10 (127816433786625) true = box27686_24_gram458_right := by decide +kernel

private def box27686_24_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram458_left.bind (run row27686Orientation.signs 32 0xb7a8b398b198987387a38173a091ba81a341a490b19887a390a3b193a983a341a490a940b3988793a9839083987391739840974087a380a3a07380918471a341a04187a3849375a1a471a3419731))).map Grid.toRows)
private def box27686_24_gram459_run0 : Option (Grid 12) := box27686_24_gram459_run0Rows.map Grid.ofRows
private theorem box27686_24_gram459_run0_eq : (box27686_24_gram458_left.bind (run row27686Orientation.signs 32 0xb7a8b398b198987387a38173a091ba81a341a490b19887a390a3b193a983a341a490a940b3988793a9839083987391739840974087a380a3a07380918471a341a04187a3849375a1a471a3419731)) = box27686_24_gram459_run0 := by decide +kernel

private def box27686_24_gram459_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram459_run0.bind (run row27686Orientation.signs 7 0xb7a8b398b198987387a38173a091))).map Grid.toRows)
private def box27686_24_gram459_run32 : Option (Grid 12) := box27686_24_gram459_run32Rows.map Grid.ofRows
private theorem box27686_24_gram459_run32_eq : (box27686_24_gram459_run0.bind (run row27686Orientation.signs 7 0xb7a8b398b198987387a38173a091)) = box27686_24_gram459_run32 := by decide +kernel

private theorem box27686_24_gram459_run : box27686_24_gram458_left.bind (run row27686Orientation.signs 39 0xb7a8b398b198987387a38173a091ba81a341a490b19887a390a3b193a983a341a490a940b3988793a9839083987391739840974087a380a3a07380918471a341a04187a3849375a1a471a3419731) = box27686_24_gram459_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0xb7a8b398b198987387a38173a091ba81a341a490b19887a390a3b193a983a341a490a940b3988793a9839083987391739840974087a380a3a07380918471a341a04187a3849375a1a471a3419731 box27686_24_gram459_run0_eq (box27686_24_gram459_run32_eq)

private def box27686_24_gram459_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram459_run32 0 0 1 7 (-107786400675024) false).map Grid.toRows)
private def box27686_24_gram459_left : Option (Grid 12) := box27686_24_gram459_leftRows.map Grid.ofRows
private theorem box27686_24_gram459_left_eq : splitChild? row27686Orientation.signs box27686_24_gram459_run32 0 0 1 7 (-107786400675024) false = box27686_24_gram459_left := by decide +kernel

private def box27686_24_gram459_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram459_run32 0 0 1 7 (-107786400675024) true).map Grid.toRows)
private def box27686_24_gram459_right : Option (Grid 12) := box27686_24_gram459_rightRows.map Grid.ofRows
private theorem box27686_24_gram459_right_eq : splitChild? row27686Orientation.signs box27686_24_gram459_run32 0 0 1 7 (-107786400675024) true = box27686_24_gram459_right := by decide +kernel

private def box27686_24_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram459_left.bind (run row27686Orientation.signs 6 0x817487a38493a37143717341))).map Grid.toRows)
private def box27686_24_gram460_run0 : Option (Grid 12) := box27686_24_gram460_run0Rows.map Grid.ofRows
private theorem box27686_24_gram460_run0_eq : (box27686_24_gram459_left.bind (run row27686Orientation.signs 6 0x817487a38493a37143717341)) = box27686_24_gram460_run0 := by decide +kernel

private theorem box27686_24_gram460_run : box27686_24_gram459_left.bind (run row27686Orientation.signs 6 0x817487a38493a37143717341) = box27686_24_gram460_run0 :=
  box27686_24_gram460_run0_eq

def box27686_24_gram460 : Tree 12 := .close 6 0x817487a38493a37143717341
private theorem box27686_24_gram460_checked : box27686_24_gram460.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram459_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram460_run (by decide +kernel)

private def box27686_24_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram459_right.bind (run row27686Orientation.signs 25 0x805180415041403185b995b885a7817498a387a387938493a983b5739573857375a154a1b781a471a371537143717341a940))).map Grid.toRows)
private def box27686_24_gram461_run0 : Option (Grid 12) := box27686_24_gram461_run0Rows.map Grid.ofRows
private theorem box27686_24_gram461_run0_eq : (box27686_24_gram459_right.bind (run row27686Orientation.signs 25 0x805180415041403185b995b885a7817498a387a387938493a983b5739573857375a154a1b781a471a371537143717341a940)) = box27686_24_gram461_run0 := by decide +kernel

private theorem box27686_24_gram461_run : box27686_24_gram459_right.bind (run row27686Orientation.signs 25 0x805180415041403185b995b885a7817498a387a387938493a983b5739573857375a154a1b781a471a371537143717341a940) = box27686_24_gram461_run0 :=
  box27686_24_gram461_run0_eq

def box27686_24_gram461 : Tree 12 := .close 25 0x805180415041403185b995b885a7817498a387a387938493a983b5739573857375a154a1b781a471a371537143717341a940
private theorem box27686_24_gram461_checked : box27686_24_gram461.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram459_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram461_run (by decide +kernel)

def box27686_24_gram459 : Tree 12 := .split 39 0xb7a8b398b198987387a38173a091ba81a341a490b19887a390a3b193a983a341a490a940b3988793a9839083987391739840974087a380a3a07380918471a341a04187a3849375a1a471a3419731 1 7 (-107786400675024) box27686_24_gram460 box27686_24_gram461
private theorem box27686_24_gram459_checked : box27686_24_gram459.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram458_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram459_run box27686_24_gram459_left_eq box27686_24_gram459_right_eq box27686_24_gram460_checked box27686_24_gram461_checked

private def box27686_24_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram458_right.bind (run row27686Orientation.signs 8 0x984080a38471a04187a38493a471a371))).map Grid.toRows)
private def box27686_24_gram462_run0 : Option (Grid 12) := box27686_24_gram462_run0Rows.map Grid.ofRows
private theorem box27686_24_gram462_run0_eq : (box27686_24_gram458_right.bind (run row27686Orientation.signs 8 0x984080a38471a04187a38493a471a371)) = box27686_24_gram462_run0 := by decide +kernel

private theorem box27686_24_gram462_run : box27686_24_gram458_right.bind (run row27686Orientation.signs 8 0x984080a38471a04187a38493a471a371) = box27686_24_gram462_run0 :=
  box27686_24_gram462_run0_eq

private def box27686_24_gram462_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram462_run0 0 0 1 7 (-107786400675024) false).map Grid.toRows)
private def box27686_24_gram462_left : Option (Grid 12) := box27686_24_gram462_leftRows.map Grid.ofRows
private theorem box27686_24_gram462_left_eq : splitChild? row27686Orientation.signs box27686_24_gram462_run0 0 0 1 7 (-107786400675024) false = box27686_24_gram462_left := by decide +kernel

private def box27686_24_gram462_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram462_run0 0 0 1 7 (-107786400675024) true).map Grid.toRows)
private def box27686_24_gram462_right : Option (Grid 12) := box27686_24_gram462_rightRows.map Grid.ofRows
private theorem box27686_24_gram462_right_eq : splitChild? row27686Orientation.signs box27686_24_gram462_run0 0 0 1 7 (-107786400675024) true = box27686_24_gram462_right := by decide +kernel

private def box27686_24_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram462_left.bind (run row27686Orientation.signs 18 0x41a884a781a7a487817487a3879384939873a341974087a3a471a3714371734197317031))).map Grid.toRows)
private def box27686_24_gram463_run0 : Option (Grid 12) := box27686_24_gram463_run0Rows.map Grid.ofRows
private theorem box27686_24_gram463_run0_eq : (box27686_24_gram462_left.bind (run row27686Orientation.signs 18 0x41a884a781a7a487817487a3879384939873a341974087a3a471a3714371734197317031)) = box27686_24_gram463_run0 := by decide +kernel

private theorem box27686_24_gram463_run : box27686_24_gram462_left.bind (run row27686Orientation.signs 18 0x41a884a781a7a487817487a3879384939873a341974087a3a471a3714371734197317031) = box27686_24_gram463_run0 :=
  box27686_24_gram463_run0_eq

def box27686_24_gram463 : Tree 12 := .close 18 0x41a884a781a7a487817487a3879384939873a341974087a3a471a3714371734197317031
private theorem box27686_24_gram463_checked : box27686_24_gram463.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram462_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram463_run (by decide +kernel)

private def box27686_24_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram462_right.bind (run row27686Orientation.signs 32 0x85b995b89873b57395738573b781857153719740b3a9b398b79487a375a38793b193a9839873a3417031a940974087a3a983a0739143904375a1a471a3714371734197317031))).map Grid.toRows)
private def box27686_24_gram464_run0 : Option (Grid 12) := box27686_24_gram464_run0Rows.map Grid.ofRows
private theorem box27686_24_gram464_run0_eq : (box27686_24_gram462_right.bind (run row27686Orientation.signs 32 0x85b995b89873b57395738573b781857153719740b3a9b398b79487a375a38793b193a9839873a3417031a940974087a3a983a0739143904375a1a471a3714371734197317031)) = box27686_24_gram464_run0 := by decide +kernel

private def box27686_24_gram464_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram464_run0.bind (run row27686Orientation.signs 3 0x85b995b89873))).map Grid.toRows)
private def box27686_24_gram464_run32 : Option (Grid 12) := box27686_24_gram464_run32Rows.map Grid.ofRows
private theorem box27686_24_gram464_run32_eq : (box27686_24_gram464_run0.bind (run row27686Orientation.signs 3 0x85b995b89873)) = box27686_24_gram464_run32 := by decide +kernel

private theorem box27686_24_gram464_run : box27686_24_gram462_right.bind (run row27686Orientation.signs 35 0x85b995b89873b57395738573b781857153719740b3a9b398b79487a375a38793b193a9839873a3417031a940974087a3a983a0739143904375a1a471a3714371734197317031) = box27686_24_gram464_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x85b995b89873b57395738573b781857153719740b3a9b398b79487a375a38793b193a9839873a3417031a940974087a3a983a0739143904375a1a471a3714371734197317031 box27686_24_gram464_run0_eq (box27686_24_gram464_run32_eq)

def box27686_24_gram464 : Tree 12 := .close 35 0x85b995b89873b57395738573b781857153719740b3a9b398b79487a375a38793b193a9839873a3417031a940974087a3a983a0739143904375a1a471a3714371734197317031
private theorem box27686_24_gram464_checked : box27686_24_gram464.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram462_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram464_run (by decide +kernel)

def box27686_24_gram462 : Tree 12 := .split 8 0x984080a38471a04187a38493a471a371 1 7 (-107786400675024) box27686_24_gram463 box27686_24_gram464
private theorem box27686_24_gram462_checked : box27686_24_gram462.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram458_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram462_run box27686_24_gram462_left_eq box27686_24_gram462_right_eq box27686_24_gram463_checked box27686_24_gram464_checked

def box27686_24_gram458 : Tree 12 := .split 6 0x983170314031914343717341 1 10 (127816433786625) box27686_24_gram459 box27686_24_gram462
private theorem box27686_24_gram458_checked : box27686_24_gram458.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram457_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram458_run box27686_24_gram458_left_eq box27686_24_gram458_right_eq box27686_24_gram459_checked box27686_24_gram462_checked

private def box27686_24_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram457_right.bind (run row27686Orientation.signs 9 0x503132709831703140319143537143717341))).map Grid.toRows)
private def box27686_24_gram465_run0 : Option (Grid 12) := box27686_24_gram465_run0Rows.map Grid.ofRows
private theorem box27686_24_gram465_run0_eq : (box27686_24_gram457_right.bind (run row27686Orientation.signs 9 0x503132709831703140319143537143717341)) = box27686_24_gram465_run0 := by decide +kernel

private theorem box27686_24_gram465_run : box27686_24_gram457_right.bind (run row27686Orientation.signs 9 0x503132709831703140319143537143717341) = box27686_24_gram465_run0 :=
  box27686_24_gram465_run0_eq

private def box27686_24_gram465_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram465_run0 0 0 1 10 (127816433786625) false).map Grid.toRows)
private def box27686_24_gram465_left : Option (Grid 12) := box27686_24_gram465_leftRows.map Grid.ofRows
private theorem box27686_24_gram465_left_eq : splitChild? row27686Orientation.signs box27686_24_gram465_run0 0 0 1 10 (127816433786625) false = box27686_24_gram465_left := by decide +kernel

private def box27686_24_gram465_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram465_run0 0 0 1 10 (127816433786625) true).map Grid.toRows)
private def box27686_24_gram465_right : Option (Grid 12) := box27686_24_gram465_rightRows.map Grid.ofRows
private theorem box27686_24_gram465_right_eq : splitChild? row27686Orientation.signs box27686_24_gram465_run0 0 0 1 10 (127816433786625) true = box27686_24_gram465_right := by decide +kernel

private def box27686_24_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram465_left.bind (run row27686Orientation.signs 2 0x21732130))).map Grid.toRows)
private def box27686_24_gram466_run0 : Option (Grid 12) := box27686_24_gram466_run0Rows.map Grid.ofRows
private theorem box27686_24_gram466_run0_eq : (box27686_24_gram465_left.bind (run row27686Orientation.signs 2 0x21732130)) = box27686_24_gram466_run0 := by decide +kernel

private theorem box27686_24_gram466_run : box27686_24_gram465_left.bind (run row27686Orientation.signs 2 0x21732130) = box27686_24_gram466_run0 :=
  box27686_24_gram466_run0_eq

private def box27686_24_gram466_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram466_run0 0 0 1 7 (-88365208565440) false).map Grid.toRows)
private def box27686_24_gram466_left : Option (Grid 12) := box27686_24_gram466_leftRows.map Grid.ofRows
private theorem box27686_24_gram466_left_eq : splitChild? row27686Orientation.signs box27686_24_gram466_run0 0 0 1 7 (-88365208565440) false = box27686_24_gram466_left := by decide +kernel

private def box27686_24_gram466_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram466_run0 0 0 1 7 (-88365208565440) true).map Grid.toRows)
private def box27686_24_gram466_right : Option (Grid 12) := box27686_24_gram466_rightRows.map Grid.ofRows
private theorem box27686_24_gram466_right_eq : splitChild? row27686Orientation.signs box27686_24_gram466_run0 0 0 1 7 (-88365208565440) true = box27686_24_gram466_right := by decide +kernel

private def box27686_24_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram466_left.bind (run row27686Orientation.signs 3 0x317443717341))).map Grid.toRows)
private def box27686_24_gram467_run0 : Option (Grid 12) := box27686_24_gram467_run0Rows.map Grid.ofRows
private theorem box27686_24_gram467_run0_eq : (box27686_24_gram466_left.bind (run row27686Orientation.signs 3 0x317443717341)) = box27686_24_gram467_run0 := by decide +kernel

private theorem box27686_24_gram467_run : box27686_24_gram466_left.bind (run row27686Orientation.signs 3 0x317443717341) = box27686_24_gram467_run0 :=
  box27686_24_gram467_run0_eq

def box27686_24_gram467 : Tree 12 := .close 3 0x317443717341
private theorem box27686_24_gram467_checked : box27686_24_gram467.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram466_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram467_run (by decide +kernel)

private def box27686_24_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram466_right.bind (run row27686Orientation.signs 32 0x926592a396735273a95397537653956296526352763275323210529692a39673a2735273217376926352763263219650213096109210321061a592a39573a273927352732173a6536352605295715371504197315031a9409740914021306320321075a3a983527321739043605254715371a0417031403121303210527321739143a07275a1a471a37143719741734121303210))).map Grid.toRows)
private def box27686_24_gram468_run0 : Option (Grid 12) := box27686_24_gram468_run0Rows.map Grid.ofRows
private theorem box27686_24_gram468_run0_eq : (box27686_24_gram466_right.bind (run row27686Orientation.signs 32 0x926592a396735273a95397537653956296526352763275323210529692a39673a2735273217376926352763263219650213096109210321061a592a39573a273927352732173a6536352605295715371504197315031a9409740914021306320321075a3a983527321739043605254715371a0417031403121303210527321739143a07275a1a471a37143719741734121303210)) = box27686_24_gram468_run0 := by decide +kernel

private def box27686_24_gram468_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram468_run0.bind (run row27686Orientation.signs 32 0x926592a396735273a95397537653956296526352763275323210529692a39673a2735273217376926352763263219650213096109210321061a592a39573a273927352732173a653635260529571537150419731))).map Grid.toRows)
private def box27686_24_gram468_run32 : Option (Grid 12) := box27686_24_gram468_run32Rows.map Grid.ofRows
private theorem box27686_24_gram468_run32_eq : (box27686_24_gram468_run0.bind (run row27686Orientation.signs 32 0x926592a396735273a95397537653956296526352763275323210529692a39673a2735273217376926352763263219650213096109210321061a592a39573a273927352732173a653635260529571537150419731)) = box27686_24_gram468_run32 := by decide +kernel

private def box27686_24_gram468_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram468_run32.bind (run row27686Orientation.signs 10 0x926592a396735273a95397537653956296526352))).map Grid.toRows)
private def box27686_24_gram468_run64 : Option (Grid 12) := box27686_24_gram468_run64Rows.map Grid.ofRows
private theorem box27686_24_gram468_run64_eq : (box27686_24_gram468_run32.bind (run row27686Orientation.signs 10 0x926592a396735273a95397537653956296526352)) = box27686_24_gram468_run64 := by decide +kernel

private theorem box27686_24_gram468_run : box27686_24_gram466_right.bind (run row27686Orientation.signs 74 0x926592a396735273a95397537653956296526352763275323210529692a39673a2735273217376926352763263219650213096109210321061a592a39573a273927352732173a6536352605295715371504197315031a9409740914021306320321075a3a983527321739043605254715371a0417031403121303210527321739143a07275a1a471a37143719741734121303210) = box27686_24_gram468_run64 :=
  run_from_eq row27686Orientation.signs 32 42 0x926592a396735273a95397537653956296526352763275323210529692a39673a2735273217376926352763263219650213096109210321061a592a39573a273927352732173a6536352605295715371504197315031a9409740914021306320321075a3a983527321739043605254715371a0417031403121303210527321739143a07275a1a471a37143719741734121303210 box27686_24_gram468_run0_eq (run_from_eq row27686Orientation.signs 32 10 0x926592a396735273a95397537653956296526352763275323210529692a39673a2735273217376926352763263219650213096109210321061a592a39573a273927352732173a653635260529571537150419731 box27686_24_gram468_run32_eq (box27686_24_gram468_run64_eq))

def box27686_24_gram468 : Tree 12 := .close 74 0x926592a396735273a95397537653956296526352763275323210529692a39673a2735273217376926352763263219650213096109210321061a592a39573a273927352732173a6536352605295715371504197315031a9409740914021306320321075a3a983527321739043605254715371a0417031403121303210527321739143a07275a1a471a37143719741734121303210
private theorem box27686_24_gram468_checked : box27686_24_gram468.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram466_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram468_run (by decide +kernel)

def box27686_24_gram466 : Tree 12 := .split 2 0x21732130 1 7 (-88365208565440) box27686_24_gram467 box27686_24_gram468
private theorem box27686_24_gram466_checked : box27686_24_gram466.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram465_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram466_run box27686_24_gram466_left_eq box27686_24_gram466_right_eq box27686_24_gram467_checked box27686_24_gram468_checked

private def box27686_24_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram465_right.bind (run row27686Orientation.signs 32 0x52732173213032102173213032102173213032102173213032102173213032102173213032102173213032102173213032102173a04121303210a983217375a1a471a3712130))).map Grid.toRows)
private def box27686_24_gram469_run0 : Option (Grid 12) := box27686_24_gram469_run0Rows.map Grid.ofRows
private theorem box27686_24_gram469_run0_eq : (box27686_24_gram465_right.bind (run row27686Orientation.signs 32 0x52732173213032102173213032102173213032102173213032102173213032102173213032102173213032102173213032102173a04121303210a983217375a1a471a3712130)) = box27686_24_gram469_run0 := by decide +kernel

private def box27686_24_gram469_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram469_run0.bind (run row27686Orientation.signs 3 0x527321732130))).map Grid.toRows)
private def box27686_24_gram469_run32 : Option (Grid 12) := box27686_24_gram469_run32Rows.map Grid.ofRows
private theorem box27686_24_gram469_run32_eq : (box27686_24_gram469_run0.bind (run row27686Orientation.signs 3 0x527321732130)) = box27686_24_gram469_run32 := by decide +kernel

private theorem box27686_24_gram469_run : box27686_24_gram465_right.bind (run row27686Orientation.signs 35 0x52732173213032102173213032102173213032102173213032102173213032102173213032102173213032102173213032102173a04121303210a983217375a1a471a3712130) = box27686_24_gram469_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x52732173213032102173213032102173213032102173213032102173213032102173213032102173213032102173213032102173a04121303210a983217375a1a471a3712130 box27686_24_gram469_run0_eq (box27686_24_gram469_run32_eq)

private def box27686_24_gram469_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram469_run32 0 0 1 7 (-88365208565440) false).map Grid.toRows)
private def box27686_24_gram469_left : Option (Grid 12) := box27686_24_gram469_leftRows.map Grid.ofRows
private theorem box27686_24_gram469_left_eq : splitChild? row27686Orientation.signs box27686_24_gram469_run32 0 0 1 7 (-88365208565440) false = box27686_24_gram469_left := by decide +kernel

private def box27686_24_gram469_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram469_run32 0 0 1 7 (-88365208565440) true).map Grid.toRows)
private def box27686_24_gram469_right : Option (Grid 12) := box27686_24_gram469_rightRows.map Grid.ofRows
private theorem box27686_24_gram469_right_eq : splitChild? row27686Orientation.signs box27686_24_gram469_run32 0 0 1 7 (-88365208565440) true = box27686_24_gram469_right := by decide +kernel

private def box27686_24_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram469_left.bind (run row27686Orientation.signs 3 0x317443717341))).map Grid.toRows)
private def box27686_24_gram470_run0 : Option (Grid 12) := box27686_24_gram470_run0Rows.map Grid.ofRows
private theorem box27686_24_gram470_run0_eq : (box27686_24_gram469_left.bind (run row27686Orientation.signs 3 0x317443717341)) = box27686_24_gram470_run0 := by decide +kernel

private theorem box27686_24_gram470_run : box27686_24_gram469_left.bind (run row27686Orientation.signs 3 0x317443717341) = box27686_24_gram470_run0 :=
  box27686_24_gram470_run0_eq

def box27686_24_gram470 : Tree 12 := .close 3 0x317443717341
private theorem box27686_24_gram470_checked : box27686_24_gram470.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram469_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram470_run (by decide +kernel)

private def box27686_24_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram469_right.bind (run row27686Orientation.signs 32 0x9265956296529621529661a592a39573a2735273a65363529571973196219650a94097409140213096109210321061a592a3a273927352732173a073a65395439043635260525471a0419731703150314031a940914021306320321052732173a073507391439043605275a1a471a37153714371734170313210))).map Grid.toRows)
private def box27686_24_gram471_run0 : Option (Grid 12) := box27686_24_gram471_run0Rows.map Grid.ofRows
private theorem box27686_24_gram471_run0_eq : (box27686_24_gram469_right.bind (run row27686Orientation.signs 32 0x9265956296529621529661a592a39573a2735273a65363529571973196219650a94097409140213096109210321061a592a3a273927352732173a073a65395439043635260525471a0419731703150314031a940914021306320321052732173a073507391439043605275a1a471a37153714371734170313210)) = box27686_24_gram471_run0 := by decide +kernel

private def box27686_24_gram471_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram471_run0.bind (run row27686Orientation.signs 29 0x9265956296529621529661a592a39573a2735273a65363529571973196219650a94097409140213096109210321061a592a3a273927352732173))).map Grid.toRows)
private def box27686_24_gram471_run32 : Option (Grid 12) := box27686_24_gram471_run32Rows.map Grid.ofRows
private theorem box27686_24_gram471_run32_eq : (box27686_24_gram471_run0.bind (run row27686Orientation.signs 29 0x9265956296529621529661a592a39573a2735273a65363529571973196219650a94097409140213096109210321061a592a3a273927352732173)) = box27686_24_gram471_run32 := by decide +kernel

private theorem box27686_24_gram471_run : box27686_24_gram469_right.bind (run row27686Orientation.signs 61 0x9265956296529621529661a592a39573a2735273a65363529571973196219650a94097409140213096109210321061a592a3a273927352732173a073a65395439043635260525471a0419731703150314031a940914021306320321052732173a073507391439043605275a1a471a37153714371734170313210) = box27686_24_gram471_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x9265956296529621529661a592a39573a2735273a65363529571973196219650a94097409140213096109210321061a592a3a273927352732173a073a65395439043635260525471a0419731703150314031a940914021306320321052732173a073507391439043605275a1a471a37153714371734170313210 box27686_24_gram471_run0_eq (box27686_24_gram471_run32_eq)

def box27686_24_gram471 : Tree 12 := .close 61 0x9265956296529621529661a592a39573a2735273a65363529571973196219650a94097409140213096109210321061a592a3a273927352732173a073a65395439043635260525471a0419731703150314031a940914021306320321052732173a073507391439043605275a1a471a37153714371734170313210
private theorem box27686_24_gram471_checked : box27686_24_gram471.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram469_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram471_run (by decide +kernel)

def box27686_24_gram469 : Tree 12 := .split 35 0x52732173213032102173213032102173213032102173213032102173213032102173213032102173213032102173213032102173a04121303210a983217375a1a471a3712130 1 7 (-88365208565440) box27686_24_gram470 box27686_24_gram471
private theorem box27686_24_gram469_checked : box27686_24_gram469.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram465_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram469_run box27686_24_gram469_left_eq box27686_24_gram469_right_eq box27686_24_gram470_checked box27686_24_gram471_checked

def box27686_24_gram465 : Tree 12 := .split 9 0x503132709831703140319143537143717341 1 10 (127816433786625) box27686_24_gram466 box27686_24_gram469
private theorem box27686_24_gram465_checked : box27686_24_gram465.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram457_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram465_run box27686_24_gram465_left_eq box27686_24_gram465_right_eq box27686_24_gram466_checked box27686_24_gram469_checked

def box27686_24_gram457 : Tree 12 := .split 0 0x0 1 7 (-98075804620232) box27686_24_gram458 box27686_24_gram465
private theorem box27686_24_gram457_checked : box27686_24_gram457.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram456_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram457_run box27686_24_gram457_left_eq box27686_24_gram457_right_eq box27686_24_gram458_checked box27686_24_gram465_checked

private theorem box27686_24_gram472_run : box27686_24_gram456_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram456_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram456_right

private def box27686_24_gram472_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram456_right 0 0 1 7 (-98075804620232) false).map Grid.toRows)
private def box27686_24_gram472_left : Option (Grid 12) := box27686_24_gram472_leftRows.map Grid.ofRows
private theorem box27686_24_gram472_left_eq : splitChild? row27686Orientation.signs box27686_24_gram456_right 0 0 1 7 (-98075804620232) false = box27686_24_gram472_left := by decide +kernel

private def box27686_24_gram472_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram456_right 0 0 1 7 (-98075804620232) true).map Grid.toRows)
private def box27686_24_gram472_right : Option (Grid 12) := box27686_24_gram472_rightRows.map Grid.ofRows
private theorem box27686_24_gram472_right_eq : splitChild? row27686Orientation.signs box27686_24_gram456_right 0 0 1 7 (-98075804620232) true = box27686_24_gram472_right := by decide +kernel

private def box27686_24_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram472_left.bind (run row27686Orientation.signs 19 0x8793917397409731984080a384938091847198318431a0317031403187a39143a37143717341))).map Grid.toRows)
private def box27686_24_gram473_run0 : Option (Grid 12) := box27686_24_gram473_run0Rows.map Grid.ofRows
private theorem box27686_24_gram473_run0_eq : (box27686_24_gram472_left.bind (run row27686Orientation.signs 19 0x8793917397409731984080a384938091847198318431a0317031403187a39143a37143717341)) = box27686_24_gram473_run0 := by decide +kernel

private theorem box27686_24_gram473_run : box27686_24_gram472_left.bind (run row27686Orientation.signs 19 0x8793917397409731984080a384938091847198318431a0317031403187a39143a37143717341) = box27686_24_gram473_run0 :=
  box27686_24_gram473_run0_eq

private def box27686_24_gram473_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram473_run0 0 0 1 10 (148455307900246) false).map Grid.toRows)
private def box27686_24_gram473_left : Option (Grid 12) := box27686_24_gram473_leftRows.map Grid.ofRows
private theorem box27686_24_gram473_left_eq : splitChild? row27686Orientation.signs box27686_24_gram473_run0 0 0 1 10 (148455307900246) false = box27686_24_gram473_left := by decide +kernel

private def box27686_24_gram473_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram473_run0 0 0 1 10 (148455307900246) true).map Grid.toRows)
private def box27686_24_gram473_right : Option (Grid 12) := box27686_24_gram473_rightRows.map Grid.ofRows
private theorem box27686_24_gram473_right_eq : splitChild? row27686Orientation.signs box27686_24_gram473_run0 0 0 1 10 (148455307900246) true = box27686_24_gram473_right := by decide +kernel

private theorem box27686_24_gram474_run : box27686_24_gram473_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram473_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram473_left

private def box27686_24_gram474_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram473_left 0 0 1 7 (-107786400675024) false).map Grid.toRows)
private def box27686_24_gram474_left : Option (Grid 12) := box27686_24_gram474_leftRows.map Grid.ofRows
private theorem box27686_24_gram474_left_eq : splitChild? row27686Orientation.signs box27686_24_gram473_left 0 0 1 7 (-107786400675024) false = box27686_24_gram474_left := by decide +kernel

private def box27686_24_gram474_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram473_left 0 0 1 7 (-107786400675024) true).map Grid.toRows)
private def box27686_24_gram474_right : Option (Grid 12) := box27686_24_gram474_rightRows.map Grid.ofRows
private theorem box27686_24_gram474_right_eq : splitChild? row27686Orientation.signs box27686_24_gram473_left 0 0 1 7 (-107786400675024) true = box27686_24_gram474_right := by decide +kernel

private def box27686_24_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram474_left.bind (run row27686Orientation.signs 32 0xb753b732b3a9a9b8b7a8b265b5735273ba81b7813270a940b398b198b794b1939873a0419731703140319740b39898739143904375a1a471a3715371437173417031))).map Grid.toRows)
private def box27686_24_gram475_run0 : Option (Grid 12) := box27686_24_gram475_run0Rows.map Grid.ofRows
private theorem box27686_24_gram475_run0_eq : (box27686_24_gram474_left.bind (run row27686Orientation.signs 32 0xb753b732b3a9a9b8b7a8b265b5735273ba81b7813270a940b398b198b794b1939873a0419731703140319740b39898739143904375a1a471a3715371437173417031)) = box27686_24_gram475_run0 := by decide +kernel

private def box27686_24_gram475_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram475_run0.bind (run row27686Orientation.signs 1 0xb753))).map Grid.toRows)
private def box27686_24_gram475_run32 : Option (Grid 12) := box27686_24_gram475_run32Rows.map Grid.ofRows
private theorem box27686_24_gram475_run32_eq : (box27686_24_gram475_run0.bind (run row27686Orientation.signs 1 0xb753)) = box27686_24_gram475_run32 := by decide +kernel

private theorem box27686_24_gram475_run : box27686_24_gram474_left.bind (run row27686Orientation.signs 33 0xb753b732b3a9a9b8b7a8b265b5735273ba81b7813270a940b398b198b794b1939873a0419731703140319740b39898739143904375a1a471a3715371437173417031) = box27686_24_gram475_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0xb753b732b3a9a9b8b7a8b265b5735273ba81b7813270a940b398b198b794b1939873a0419731703140319740b39898739143904375a1a471a3715371437173417031 box27686_24_gram475_run0_eq (box27686_24_gram475_run32_eq)

def box27686_24_gram475 : Tree 12 := .close 33 0xb753b732b3a9a9b8b7a8b265b5735273ba81b7813270a940b398b198b794b1939873a0419731703140319740b39898739143904375a1a471a3715371437173417031
private theorem box27686_24_gram475_checked : box27686_24_gram475.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram474_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram475_run (by decide +kernel)

private def box27686_24_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram474_right.bind (run row27686Orientation.signs 32 0xb253b562b352b532b3a9a9b8b2a8b265b573a27382735273ba81b7813270a940b398b198b7948793b1939873a0419731703140319740b39887a398739143904375a1a471a3715371437173417031))).map Grid.toRows)
private def box27686_24_gram476_run0 : Option (Grid 12) := box27686_24_gram476_run0Rows.map Grid.ofRows
private theorem box27686_24_gram476_run0_eq : (box27686_24_gram474_right.bind (run row27686Orientation.signs 32 0xb253b562b352b532b3a9a9b8b2a8b265b573a27382735273ba81b7813270a940b398b198b7948793b1939873a0419731703140319740b39887a398739143904375a1a471a3715371437173417031)) = box27686_24_gram476_run0 := by decide +kernel

private def box27686_24_gram476_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram476_run0.bind (run row27686Orientation.signs 7 0xb253b562b352b532b3a9a9b8b2a8))).map Grid.toRows)
private def box27686_24_gram476_run32 : Option (Grid 12) := box27686_24_gram476_run32Rows.map Grid.ofRows
private theorem box27686_24_gram476_run32_eq : (box27686_24_gram476_run0.bind (run row27686Orientation.signs 7 0xb253b562b352b532b3a9a9b8b2a8)) = box27686_24_gram476_run32 := by decide +kernel

private theorem box27686_24_gram476_run : box27686_24_gram474_right.bind (run row27686Orientation.signs 39 0xb253b562b352b532b3a9a9b8b2a8b265b573a27382735273ba81b7813270a940b398b198b7948793b1939873a0419731703140319740b39887a398739143904375a1a471a3715371437173417031) = box27686_24_gram476_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0xb253b562b352b532b3a9a9b8b2a8b265b573a27382735273ba81b7813270a940b398b198b7948793b1939873a0419731703140319740b39887a398739143904375a1a471a3715371437173417031 box27686_24_gram476_run0_eq (box27686_24_gram476_run32_eq)

def box27686_24_gram476 : Tree 12 := .close 39 0xb253b562b352b532b3a9a9b8b2a8b265b573a27382735273ba81b7813270a940b398b198b7948793b1939873a0419731703140319740b39887a398739143904375a1a471a3715371437173417031
private theorem box27686_24_gram476_checked : box27686_24_gram476.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram474_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram476_run (by decide +kernel)

def box27686_24_gram474 : Tree 12 := .split 0 0x0 1 7 (-107786400675024) box27686_24_gram475 box27686_24_gram476
private theorem box27686_24_gram474_checked : box27686_24_gram474.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram473_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram474_run box27686_24_gram474_left_eq box27686_24_gram474_right_eq box27686_24_gram475_checked box27686_24_gram476_checked

private def box27686_24_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram473_right.bind (run row27686Orientation.signs 13 0x914090838091b39880a384939873a0419731914087a3a471a371))).map Grid.toRows)
private def box27686_24_gram477_run0 : Option (Grid 12) := box27686_24_gram477_run0Rows.map Grid.ofRows
private theorem box27686_24_gram477_run0_eq : (box27686_24_gram473_right.bind (run row27686Orientation.signs 13 0x914090838091b39880a384939873a0419731914087a3a471a371)) = box27686_24_gram477_run0 := by decide +kernel

private theorem box27686_24_gram477_run : box27686_24_gram473_right.bind (run row27686Orientation.signs 13 0x914090838091b39880a384939873a0419731914087a3a471a371) = box27686_24_gram477_run0 :=
  box27686_24_gram477_run0_eq

private def box27686_24_gram477_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram477_run0 0 0 1 7 (-107786400675024) false).map Grid.toRows)
private def box27686_24_gram477_left : Option (Grid 12) := box27686_24_gram477_leftRows.map Grid.ofRows
private theorem box27686_24_gram477_left_eq : splitChild? row27686Orientation.signs box27686_24_gram477_run0 0 0 1 7 (-107786400675024) false = box27686_24_gram477_left := by decide +kernel

private def box27686_24_gram477_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram477_run0 0 0 1 7 (-107786400675024) true).map Grid.toRows)
private def box27686_24_gram477_right : Option (Grid 12) := box27686_24_gram477_rightRows.map Grid.ofRows
private theorem box27686_24_gram477_right_eq : splitChild? row27686Orientation.signs box27686_24_gram477_run0 0 0 1 7 (-107786400675024) true = box27686_24_gram477_right := by decide +kernel

private def box27686_24_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram477_left.bind (run row27686Orientation.signs 30 0x857387537581537185b995b875a39873b5739573857381738571537187419740b398b79487a38493b7839873817375a1a37143718741734197317031))).map Grid.toRows)
private def box27686_24_gram478_run0 : Option (Grid 12) := box27686_24_gram478_run0Rows.map Grid.ofRows
private theorem box27686_24_gram478_run0_eq : (box27686_24_gram477_left.bind (run row27686Orientation.signs 30 0x857387537581537185b995b875a39873b5739573857381738571537187419740b398b79487a38493b7839873817375a1a37143718741734197317031)) = box27686_24_gram478_run0 := by decide +kernel

private theorem box27686_24_gram478_run : box27686_24_gram477_left.bind (run row27686Orientation.signs 30 0x857387537581537185b995b875a39873b5739573857381738571537187419740b398b79487a38493b7839873817375a1a37143718741734197317031) = box27686_24_gram478_run0 :=
  box27686_24_gram478_run0_eq

def box27686_24_gram478 : Tree 12 := .close 30 0x857387537581537185b995b875a39873b5739573857381738571537187419740b398b79487a38493b7839873817375a1a37143718741734197317031
private theorem box27686_24_gram478_checked : box27686_24_gram478.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram477_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram478_run (by decide +kernel)

private def box27686_24_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram477_right.bind (run row27686Orientation.signs 20 0x85b995b89873b57395738573857153719740b398b79487a38793b783987375a1a371734197317031))).map Grid.toRows)
private def box27686_24_gram479_run0 : Option (Grid 12) := box27686_24_gram479_run0Rows.map Grid.ofRows
private theorem box27686_24_gram479_run0_eq : (box27686_24_gram477_right.bind (run row27686Orientation.signs 20 0x85b995b89873b57395738573857153719740b398b79487a38793b783987375a1a371734197317031)) = box27686_24_gram479_run0 := by decide +kernel

private theorem box27686_24_gram479_run : box27686_24_gram477_right.bind (run row27686Orientation.signs 20 0x85b995b89873b57395738573857153719740b398b79487a38793b783987375a1a371734197317031) = box27686_24_gram479_run0 :=
  box27686_24_gram479_run0_eq

def box27686_24_gram479 : Tree 12 := .close 20 0x85b995b89873b57395738573857153719740b398b79487a38793b783987375a1a371734197317031
private theorem box27686_24_gram479_checked : box27686_24_gram479.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram477_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram479_run (by decide +kernel)

def box27686_24_gram477 : Tree 12 := .split 13 0x914090838091b39880a384939873a0419731914087a3a471a371 1 7 (-107786400675024) box27686_24_gram478 box27686_24_gram479
private theorem box27686_24_gram477_checked : box27686_24_gram477.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram473_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram477_run box27686_24_gram477_left_eq box27686_24_gram477_right_eq box27686_24_gram478_checked box27686_24_gram479_checked

def box27686_24_gram473 : Tree 12 := .split 19 0x8793917397409731984080a384938091847198318431a0317031403187a39143a37143717341 1 10 (148455307900246) box27686_24_gram474 box27686_24_gram477
private theorem box27686_24_gram473_checked : box27686_24_gram473.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram472_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram473_run box27686_24_gram473_left_eq box27686_24_gram473_right_eq box27686_24_gram474_checked box27686_24_gram477_checked

private def box27686_24_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram472_right.bind (run row27686Orientation.signs 10 0x213021733270703150314031a371537143717341))).map Grid.toRows)
private def box27686_24_gram480_run0 : Option (Grid 12) := box27686_24_gram480_run0Rows.map Grid.ofRows
private theorem box27686_24_gram480_run0_eq : (box27686_24_gram472_right.bind (run row27686Orientation.signs 10 0x213021733270703150314031a371537143717341)) = box27686_24_gram480_run0 := by decide +kernel

private theorem box27686_24_gram480_run : box27686_24_gram472_right.bind (run row27686Orientation.signs 10 0x213021733270703150314031a371537143717341) = box27686_24_gram480_run0 :=
  box27686_24_gram480_run0_eq

private def box27686_24_gram480_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram480_run0 0 0 1 10 (148455307900246) false).map Grid.toRows)
private def box27686_24_gram480_left : Option (Grid 12) := box27686_24_gram480_leftRows.map Grid.ofRows
private theorem box27686_24_gram480_left_eq : splitChild? row27686Orientation.signs box27686_24_gram480_run0 0 0 1 10 (148455307900246) false = box27686_24_gram480_left := by decide +kernel

private def box27686_24_gram480_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram480_run0 0 0 1 10 (148455307900246) true).map Grid.toRows)
private def box27686_24_gram480_right : Option (Grid 12) := box27686_24_gram480_rightRows.map Grid.ofRows
private theorem box27686_24_gram480_right_eq : splitChild? row27686Orientation.signs box27686_24_gram480_run0 0 0 1 10 (148455307900246) true = box27686_24_gram480_right := by decide +kernel

private def box27686_24_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram480_left.bind (run row27686Orientation.signs 13 0x217321306320321021736052213032105273217375a1a0313210))).map Grid.toRows)
private def box27686_24_gram481_run0 : Option (Grid 12) := box27686_24_gram481_run0Rows.map Grid.ofRows
private theorem box27686_24_gram481_run0_eq : (box27686_24_gram480_left.bind (run row27686Orientation.signs 13 0x217321306320321021736052213032105273217375a1a0313210)) = box27686_24_gram481_run0 := by decide +kernel

private theorem box27686_24_gram481_run : box27686_24_gram480_left.bind (run row27686Orientation.signs 13 0x217321306320321021736052213032105273217375a1a0313210) = box27686_24_gram481_run0 :=
  box27686_24_gram481_run0_eq

private def box27686_24_gram481_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram481_run0 0 0 1 7 (-88365208565440) false).map Grid.toRows)
private def box27686_24_gram481_left : Option (Grid 12) := box27686_24_gram481_leftRows.map Grid.ofRows
private theorem box27686_24_gram481_left_eq : splitChild? row27686Orientation.signs box27686_24_gram481_run0 0 0 1 7 (-88365208565440) false = box27686_24_gram481_left := by decide +kernel

private def box27686_24_gram481_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram481_run0 0 0 1 7 (-88365208565440) true).map Grid.toRows)
private def box27686_24_gram481_right : Option (Grid 12) := box27686_24_gram481_rightRows.map Grid.ofRows
private theorem box27686_24_gram481_right_eq : splitChild? row27686Orientation.signs box27686_24_gram481_run0 0 0 1 7 (-88365208565440) true = box27686_24_gram481_right := by decide +kernel

private def box27686_24_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram481_left.bind (run row27686Orientation.signs 3 0x317443717341))).map Grid.toRows)
private def box27686_24_gram482_run0 : Option (Grid 12) := box27686_24_gram482_run0Rows.map Grid.ofRows
private theorem box27686_24_gram482_run0_eq : (box27686_24_gram481_left.bind (run row27686Orientation.signs 3 0x317443717341)) = box27686_24_gram482_run0 := by decide +kernel

private theorem box27686_24_gram482_run : box27686_24_gram481_left.bind (run row27686Orientation.signs 3 0x317443717341) = box27686_24_gram482_run0 :=
  box27686_24_gram482_run0_eq

def box27686_24_gram482 : Tree 12 := .close 3 0x317443717341
private theorem box27686_24_gram482_checked : box27686_24_gram482.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram481_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram482_run (by decide +kernel)

private def box27686_24_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram481_right.bind (run row27686Orientation.signs 32 0x92659574975395629652961061a5957492a390a3a27392735273a6536352605232a0a940a2735273a073507395439143904375a1a4715471a371537143717341973170313210))).map Grid.toRows)
private def box27686_24_gram483_run0 : Option (Grid 12) := box27686_24_gram483_run0Rows.map Grid.ofRows
private theorem box27686_24_gram483_run0_eq : (box27686_24_gram481_right.bind (run row27686Orientation.signs 32 0x92659574975395629652961061a5957492a390a3a27392735273a6536352605232a0a940a2735273a073507395439143904375a1a4715471a371537143717341973170313210)) = box27686_24_gram483_run0 := by decide +kernel

private def box27686_24_gram483_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram483_run0.bind (run row27686Orientation.signs 3 0x926595749753))).map Grid.toRows)
private def box27686_24_gram483_run32 : Option (Grid 12) := box27686_24_gram483_run32Rows.map Grid.ofRows
private theorem box27686_24_gram483_run32_eq : (box27686_24_gram483_run0.bind (run row27686Orientation.signs 3 0x926595749753)) = box27686_24_gram483_run32 := by decide +kernel

private theorem box27686_24_gram483_run : box27686_24_gram481_right.bind (run row27686Orientation.signs 35 0x92659574975395629652961061a5957492a390a3a27392735273a6536352605232a0a940a2735273a073507395439143904375a1a4715471a371537143717341973170313210) = box27686_24_gram483_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x92659574975395629652961061a5957492a390a3a27392735273a6536352605232a0a940a2735273a073507395439143904375a1a4715471a371537143717341973170313210 box27686_24_gram483_run0_eq (box27686_24_gram483_run32_eq)

def box27686_24_gram483 : Tree 12 := .close 35 0x92659574975395629652961061a5957492a390a3a27392735273a6536352605232a0a940a2735273a073507395439143904375a1a4715471a371537143717341973170313210
private theorem box27686_24_gram483_checked : box27686_24_gram483.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram481_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram483_run (by decide +kernel)

def box27686_24_gram481 : Tree 12 := .split 13 0x217321306320321021736052213032105273217375a1a0313210 1 7 (-88365208565440) box27686_24_gram482 box27686_24_gram483
private theorem box27686_24_gram481_checked : box27686_24_gram481.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram480_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram481_run box27686_24_gram481_left_eq box27686_24_gram481_right_eq box27686_24_gram482_checked box27686_24_gram483_checked

private def box27686_24_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram480_right.bind (run row27686Orientation.signs 3 0x3174437171a3))).map Grid.toRows)
private def box27686_24_gram484_run0 : Option (Grid 12) := box27686_24_gram484_run0Rows.map Grid.ofRows
private theorem box27686_24_gram484_run0_eq : (box27686_24_gram480_right.bind (run row27686Orientation.signs 3 0x3174437171a3)) = box27686_24_gram484_run0 := by decide +kernel

private theorem box27686_24_gram484_run : box27686_24_gram480_right.bind (run row27686Orientation.signs 3 0x3174437171a3) = box27686_24_gram484_run0 :=
  box27686_24_gram484_run0_eq

def box27686_24_gram484 : Tree 12 := .close 3 0x3174437171a3
private theorem box27686_24_gram484_checked : box27686_24_gram484.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram480_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram484_run (by decide +kernel)

def box27686_24_gram480 : Tree 12 := .split 10 0x213021733270703150314031a371537143717341 1 10 (148455307900246) box27686_24_gram481 box27686_24_gram484
private theorem box27686_24_gram480_checked : box27686_24_gram480.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram472_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram480_run box27686_24_gram480_left_eq box27686_24_gram480_right_eq box27686_24_gram481_checked box27686_24_gram484_checked

def box27686_24_gram472 : Tree 12 := .split 0 0x0 1 7 (-98075804620232) box27686_24_gram473 box27686_24_gram480
private theorem box27686_24_gram472_checked : box27686_24_gram472.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram456_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram472_run box27686_24_gram472_left_eq box27686_24_gram472_right_eq box27686_24_gram473_checked box27686_24_gram480_checked

def box27686_24_gram456 : Tree 12 := .split 6 0x4375957475a154a1a4719731 1 10 (138135870843436) box27686_24_gram457 box27686_24_gram472
theorem box27686_24_gram456_checked : box27686_24_gram456.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram455_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram456_run box27686_24_gram456_left_eq box27686_24_gram456_right_eq box27686_24_gram457_checked box27686_24_gram472_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
