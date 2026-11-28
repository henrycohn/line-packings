module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

/-! # Gram checks for row 27686 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_11_gram413_run : box27686_11_gram412_left.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram412_left :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram412_left

private def box27686_11_gram413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram412_left 0 0 3 7 (61910807446432) false).map Grid.toRows)
private def box27686_11_gram413_left : Option (Grid 12) := box27686_11_gram413_leftRows.map Grid.ofRows
private theorem box27686_11_gram413_left_eq : splitChild? row27686Orientation.signs box27686_11_gram412_left 0 0 3 7 (61910807446432) false = box27686_11_gram413_left := by decide +kernel

private def box27686_11_gram413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram412_left 0 0 3 7 (61910807446432) true).map Grid.toRows)
private def box27686_11_gram413_right : Option (Grid 12) := box27686_11_gram413_rightRows.map Grid.ofRows
private theorem box27686_11_gram413_right_eq : splitChild? row27686Orientation.signs box27686_11_gram412_left 0 0 3 7 (61910807446432) true = box27686_11_gram413_right := by decide +kernel

private def box27686_11_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram413_left.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_11_gram414_run0 : Option (Grid 12) := box27686_11_gram414_run0Rows.map Grid.ofRows
private theorem box27686_11_gram414_run0_eq : (box27686_11_gram413_left.bind (run row27686Orientation.signs 1 0x9173)) = box27686_11_gram414_run0 := by decide +kernel

private theorem box27686_11_gram414_run : box27686_11_gram413_left.bind (run row27686Orientation.signs 1 0x9173) = box27686_11_gram414_run0 :=
  box27686_11_gram414_run0_eq

private def box27686_11_gram414_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram414_run0 0 0 1 10 (66143816184664) false).map Grid.toRows)
private def box27686_11_gram414_left : Option (Grid 12) := box27686_11_gram414_leftRows.map Grid.ofRows
private theorem box27686_11_gram414_left_eq : splitChild? row27686Orientation.signs box27686_11_gram414_run0 0 0 1 10 (66143816184664) false = box27686_11_gram414_left := by decide +kernel

private def box27686_11_gram414_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram414_run0 0 0 1 10 (66143816184664) true).map Grid.toRows)
private def box27686_11_gram414_right : Option (Grid 12) := box27686_11_gram414_rightRows.map Grid.ofRows
private theorem box27686_11_gram414_right_eq : splitChild? row27686Orientation.signs box27686_11_gram414_run0 0 0 1 10 (66143816184664) true = box27686_11_gram414_right := by decide +kernel

private theorem box27686_11_gram415_run : box27686_11_gram414_left.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram414_left :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram414_left

private def box27686_11_gram415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram414_left 0 0 1 7 (-154973422175679) false).map Grid.toRows)
private def box27686_11_gram415_left : Option (Grid 12) := box27686_11_gram415_leftRows.map Grid.ofRows
private theorem box27686_11_gram415_left_eq : splitChild? row27686Orientation.signs box27686_11_gram414_left 0 0 1 7 (-154973422175679) false = box27686_11_gram415_left := by decide +kernel

private def box27686_11_gram415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram414_left 0 0 1 7 (-154973422175679) true).map Grid.toRows)
private def box27686_11_gram415_right : Option (Grid 12) := box27686_11_gram415_rightRows.map Grid.ofRows
private theorem box27686_11_gram415_right_eq : splitChild? row27686Orientation.signs box27686_11_gram414_left 0 0 1 7 (-154973422175679) true = box27686_11_gram415_right := by decide +kernel

private def box27686_11_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram415_left.bind (run row27686Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27686_11_gram416_run0 : Option (Grid 12) := box27686_11_gram416_run0Rows.map Grid.ofRows
private theorem box27686_11_gram416_run0_eq : (box27686_11_gram415_left.bind (run row27686Orientation.signs 2 0x31203271)) = box27686_11_gram416_run0 := by decide +kernel

private theorem box27686_11_gram416_run : box27686_11_gram415_left.bind (run row27686Orientation.signs 2 0x31203271) = box27686_11_gram416_run0 :=
  box27686_11_gram416_run0_eq

def box27686_11_gram416 : Tree 12 := .close 2 0x31203271
private theorem box27686_11_gram416_checked : box27686_11_gram416.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram415_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram416_run (by decide +kernel)

private def box27686_11_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram415_right.bind (run row27686Orientation.signs 1 0x9741))).map Grid.toRows)
private def box27686_11_gram417_run0 : Option (Grid 12) := box27686_11_gram417_run0Rows.map Grid.ofRows
private theorem box27686_11_gram417_run0_eq : (box27686_11_gram415_right.bind (run row27686Orientation.signs 1 0x9741)) = box27686_11_gram417_run0 := by decide +kernel

private theorem box27686_11_gram417_run : box27686_11_gram415_right.bind (run row27686Orientation.signs 1 0x9741) = box27686_11_gram417_run0 :=
  box27686_11_gram417_run0_eq

private def box27686_11_gram417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram417_run0 0 0 3 7 (37895192257486) false).map Grid.toRows)
private def box27686_11_gram417_left : Option (Grid 12) := box27686_11_gram417_leftRows.map Grid.ofRows
private theorem box27686_11_gram417_left_eq : splitChild? row27686Orientation.signs box27686_11_gram417_run0 0 0 3 7 (37895192257486) false = box27686_11_gram417_left := by decide +kernel

private def box27686_11_gram417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram417_run0 0 0 3 7 (37895192257486) true).map Grid.toRows)
private def box27686_11_gram417_right : Option (Grid 12) := box27686_11_gram417_rightRows.map Grid.ofRows
private theorem box27686_11_gram417_right_eq : splitChild? row27686Orientation.signs box27686_11_gram417_run0 0 0 3 7 (37895192257486) true = box27686_11_gram417_right := by decide +kernel

private theorem box27686_11_gram418_run : box27686_11_gram417_left.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram417_left :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram417_left

private def box27686_11_gram418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram417_left 0 0 1 10 (42833702452090) false).map Grid.toRows)
private def box27686_11_gram418_left : Option (Grid 12) := box27686_11_gram418_leftRows.map Grid.ofRows
private theorem box27686_11_gram418_left_eq : splitChild? row27686Orientation.signs box27686_11_gram417_left 0 0 1 10 (42833702452090) false = box27686_11_gram418_left := by decide +kernel

private def box27686_11_gram418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram417_left 0 0 1 10 (42833702452090) true).map Grid.toRows)
private def box27686_11_gram418_right : Option (Grid 12) := box27686_11_gram418_rightRows.map Grid.ofRows
private theorem box27686_11_gram418_right_eq : splitChild? row27686Orientation.signs box27686_11_gram417_left 0 0 1 10 (42833702452090) true = box27686_11_gram418_right := by decide +kernel

private def box27686_11_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram418_left.bind (run row27686Orientation.signs 2 0x85a154a1))).map Grid.toRows)
private def box27686_11_gram419_run0 : Option (Grid 12) := box27686_11_gram419_run0Rows.map Grid.ofRows
private theorem box27686_11_gram419_run0_eq : (box27686_11_gram418_left.bind (run row27686Orientation.signs 2 0x85a154a1)) = box27686_11_gram419_run0 := by decide +kernel

private theorem box27686_11_gram419_run : box27686_11_gram418_left.bind (run row27686Orientation.signs 2 0x85a154a1) = box27686_11_gram419_run0 :=
  box27686_11_gram419_run0_eq

private def box27686_11_gram419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram419_run0 0 0 1 7 (-133868732912746) false).map Grid.toRows)
private def box27686_11_gram419_left : Option (Grid 12) := box27686_11_gram419_leftRows.map Grid.ofRows
private theorem box27686_11_gram419_left_eq : splitChild? row27686Orientation.signs box27686_11_gram419_run0 0 0 1 7 (-133868732912746) false = box27686_11_gram419_left := by decide +kernel

private def box27686_11_gram419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram419_run0 0 0 1 7 (-133868732912746) true).map Grid.toRows)
private def box27686_11_gram419_right : Option (Grid 12) := box27686_11_gram419_rightRows.map Grid.ofRows
private theorem box27686_11_gram419_right_eq : splitChild? row27686Orientation.signs box27686_11_gram419_run0 0 0 1 7 (-133868732912746) true = box27686_11_gram419_right := by decide +kernel

private def box27686_11_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram419_left.bind (run row27686Orientation.signs 11 0x987387a198718741974084a184a59174a47154717031))).map Grid.toRows)
private def box27686_11_gram420_run0 : Option (Grid 12) := box27686_11_gram420_run0Rows.map Grid.ofRows
private theorem box27686_11_gram420_run0_eq : (box27686_11_gram419_left.bind (run row27686Orientation.signs 11 0x987387a198718741974084a184a59174a47154717031)) = box27686_11_gram420_run0 := by decide +kernel

private theorem box27686_11_gram420_run : box27686_11_gram419_left.bind (run row27686Orientation.signs 11 0x987387a198718741974084a184a59174a47154717031) = box27686_11_gram420_run0 :=
  box27686_11_gram420_run0_eq

def box27686_11_gram420 : Tree 12 := .close 11 0x987387a198718741974084a184a59174a47154717031
private theorem box27686_11_gram420_checked : box27686_11_gram420.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram419_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram420_run (by decide +kernel)

private def box27686_11_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram419_right.bind (run row27686Orientation.signs 11 0x987387a19871974087a3a341403143714370a4717031))).map Grid.toRows)
private def box27686_11_gram421_run0 : Option (Grid 12) := box27686_11_gram421_run0Rows.map Grid.ofRows
private theorem box27686_11_gram421_run0_eq : (box27686_11_gram419_right.bind (run row27686Orientation.signs 11 0x987387a19871974087a3a341403143714370a4717031)) = box27686_11_gram421_run0 := by decide +kernel

private theorem box27686_11_gram421_run : box27686_11_gram419_right.bind (run row27686Orientation.signs 11 0x987387a19871974087a3a341403143714370a4717031) = box27686_11_gram421_run0 :=
  box27686_11_gram421_run0_eq

def box27686_11_gram421 : Tree 12 := .close 11 0x987387a19871974087a3a341403143714370a4717031
private theorem box27686_11_gram421_checked : box27686_11_gram421.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram419_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram421_run (by decide +kernel)

def box27686_11_gram419 : Tree 12 := .split 2 0x85a154a1 1 7 (-133868732912746) box27686_11_gram420 box27686_11_gram421
private theorem box27686_11_gram419_checked : box27686_11_gram419.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram418_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram419_run box27686_11_gram419_left_eq box27686_11_gram419_right_eq box27686_11_gram420_checked box27686_11_gram421_checked

private theorem box27686_11_gram422_run : box27686_11_gram418_right.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram418_right :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram418_right

private def box27686_11_gram422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram418_right 0 0 1 7 (-133868732912746) false).map Grid.toRows)
private def box27686_11_gram422_left : Option (Grid 12) := box27686_11_gram422_leftRows.map Grid.ofRows
private theorem box27686_11_gram422_left_eq : splitChild? row27686Orientation.signs box27686_11_gram418_right 0 0 1 7 (-133868732912746) false = box27686_11_gram422_left := by decide +kernel

private def box27686_11_gram422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram418_right 0 0 1 7 (-133868732912746) true).map Grid.toRows)
private def box27686_11_gram422_right : Option (Grid 12) := box27686_11_gram422_rightRows.map Grid.ofRows
private theorem box27686_11_gram422_right_eq : splitChild? row27686Orientation.signs box27686_11_gram418_right 0 0 1 7 (-133868732912746) true = box27686_11_gram422_right := by decide +kernel

private def box27686_11_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram422_left.bind (run row27686Orientation.signs 10 0x90839873807387a1974087a3a3414370a4717031))).map Grid.toRows)
private def box27686_11_gram423_run0 : Option (Grid 12) := box27686_11_gram423_run0Rows.map Grid.ofRows
private theorem box27686_11_gram423_run0_eq : (box27686_11_gram422_left.bind (run row27686Orientation.signs 10 0x90839873807387a1974087a3a3414370a4717031)) = box27686_11_gram423_run0 := by decide +kernel

private theorem box27686_11_gram423_run : box27686_11_gram422_left.bind (run row27686Orientation.signs 10 0x90839873807387a1974087a3a3414370a4717031) = box27686_11_gram423_run0 :=
  box27686_11_gram423_run0_eq

def box27686_11_gram423 : Tree 12 := .close 10 0x90839873807387a1974087a3a3414370a4717031
private theorem box27686_11_gram423_checked : box27686_11_gram423.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram422_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram423_run (by decide +kernel)

private def box27686_11_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram422_right.bind (run row27686Orientation.signs 11 0x987387a19871974087a3a3414371435154a1a4717031))).map Grid.toRows)
private def box27686_11_gram424_run0 : Option (Grid 12) := box27686_11_gram424_run0Rows.map Grid.ofRows
private theorem box27686_11_gram424_run0_eq : (box27686_11_gram422_right.bind (run row27686Orientation.signs 11 0x987387a19871974087a3a3414371435154a1a4717031)) = box27686_11_gram424_run0 := by decide +kernel

private theorem box27686_11_gram424_run : box27686_11_gram422_right.bind (run row27686Orientation.signs 11 0x987387a19871974087a3a3414371435154a1a4717031) = box27686_11_gram424_run0 :=
  box27686_11_gram424_run0_eq

def box27686_11_gram424 : Tree 12 := .close 11 0x987387a19871974087a3a3414371435154a1a4717031
private theorem box27686_11_gram424_checked : box27686_11_gram424.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram422_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram424_run (by decide +kernel)

def box27686_11_gram422 : Tree 12 := .split 0 0x0 1 7 (-133868732912746) box27686_11_gram423 box27686_11_gram424
private theorem box27686_11_gram422_checked : box27686_11_gram422.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram418_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram422_run box27686_11_gram422_left_eq box27686_11_gram422_right_eq box27686_11_gram423_checked box27686_11_gram424_checked

def box27686_11_gram418 : Tree 12 := .split 0 0x0 1 10 (42833702452090) box27686_11_gram419 box27686_11_gram422
private theorem box27686_11_gram418_checked : box27686_11_gram418.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram417_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram418_run box27686_11_gram418_left_eq box27686_11_gram418_right_eq box27686_11_gram419_checked box27686_11_gram422_checked

private def box27686_11_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram417_right.bind (run row27686Orientation.signs 9 0x321082732130321021303210923021303271))).map Grid.toRows)
private def box27686_11_gram425_run0 : Option (Grid 12) := box27686_11_gram425_run0Rows.map Grid.ofRows
private theorem box27686_11_gram425_run0_eq : (box27686_11_gram417_right.bind (run row27686Orientation.signs 9 0x321082732130321021303210923021303271)) = box27686_11_gram425_run0 := by decide +kernel

private theorem box27686_11_gram425_run : box27686_11_gram417_right.bind (run row27686Orientation.signs 9 0x321082732130321021303210923021303271) = box27686_11_gram425_run0 :=
  box27686_11_gram425_run0_eq

private def box27686_11_gram425_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram425_run0 0 0 1 10 (42833702452090) false).map Grid.toRows)
private def box27686_11_gram425_left : Option (Grid 12) := box27686_11_gram425_leftRows.map Grid.ofRows
private theorem box27686_11_gram425_left_eq : splitChild? row27686Orientation.signs box27686_11_gram425_run0 0 0 1 10 (42833702452090) false = box27686_11_gram425_left := by decide +kernel

private def box27686_11_gram425_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram425_run0 0 0 1 10 (42833702452090) true).map Grid.toRows)
private def box27686_11_gram425_right : Option (Grid 12) := box27686_11_gram425_rightRows.map Grid.ofRows
private theorem box27686_11_gram425_right_eq : splitChild? row27686Orientation.signs box27686_11_gram425_run0 0 0 1 10 (42833702452090) true = box27686_11_gram425_right := by decide +kernel

private def box27686_11_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram425_left.bind (run row27686Orientation.signs 4 0xa32185a154a1a251))).map Grid.toRows)
private def box27686_11_gram426_run0 : Option (Grid 12) := box27686_11_gram426_run0Rows.map Grid.ofRows
private theorem box27686_11_gram426_run0_eq : (box27686_11_gram425_left.bind (run row27686Orientation.signs 4 0xa32185a154a1a251)) = box27686_11_gram426_run0 := by decide +kernel

private theorem box27686_11_gram426_run : box27686_11_gram425_left.bind (run row27686Orientation.signs 4 0xa32185a154a1a251) = box27686_11_gram426_run0 :=
  box27686_11_gram426_run0_eq

private def box27686_11_gram426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram426_run0 0 0 1 7 (-133868732912746) false).map Grid.toRows)
private def box27686_11_gram426_left : Option (Grid 12) := box27686_11_gram426_leftRows.map Grid.ofRows
private theorem box27686_11_gram426_left_eq : splitChild? row27686Orientation.signs box27686_11_gram426_run0 0 0 1 7 (-133868732912746) false = box27686_11_gram426_left := by decide +kernel

private def box27686_11_gram426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram426_run0 0 0 1 7 (-133868732912746) true).map Grid.toRows)
private def box27686_11_gram426_right : Option (Grid 12) := box27686_11_gram426_rightRows.map Grid.ofRows
private theorem box27686_11_gram426_right_eq : splitChild? row27686Orientation.signs box27686_11_gram426_run0 0 0 1 7 (-133868732912746) true = box27686_11_gram426_right := by decide +kernel

private def box27686_11_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram426_left.bind (run row27686Orientation.signs 6 0x21a882a7a28782a1a2718731))).map Grid.toRows)
private def box27686_11_gram427_run0 : Option (Grid 12) := box27686_11_gram427_run0Rows.map Grid.ofRows
private theorem box27686_11_gram427_run0_eq : (box27686_11_gram426_left.bind (run row27686Orientation.signs 6 0x21a882a7a28782a1a2718731)) = box27686_11_gram427_run0 := by decide +kernel

private theorem box27686_11_gram427_run : box27686_11_gram426_left.bind (run row27686Orientation.signs 6 0x21a882a7a28782a1a2718731) = box27686_11_gram427_run0 :=
  box27686_11_gram427_run0_eq

def box27686_11_gram427 : Tree 12 := .close 6 0x21a882a7a28782a1a2718731
private theorem box27686_11_gram427_checked : box27686_11_gram427.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram426_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram427_run (by decide +kernel)

private def box27686_11_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram426_right.bind (run row27686Orientation.signs 3 0xa4715471a271))).map Grid.toRows)
private def box27686_11_gram428_run0 : Option (Grid 12) := box27686_11_gram428_run0Rows.map Grid.ofRows
private theorem box27686_11_gram428_run0_eq : (box27686_11_gram426_right.bind (run row27686Orientation.signs 3 0xa4715471a271)) = box27686_11_gram428_run0 := by decide +kernel

private theorem box27686_11_gram428_run : box27686_11_gram426_right.bind (run row27686Orientation.signs 3 0xa4715471a271) = box27686_11_gram428_run0 :=
  box27686_11_gram428_run0_eq

private def box27686_11_gram428_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram428_run0 0 0 3 7 (49902999851959) false).map Grid.toRows)
private def box27686_11_gram428_left : Option (Grid 12) := box27686_11_gram428_leftRows.map Grid.ofRows
private theorem box27686_11_gram428_left_eq : splitChild? row27686Orientation.signs box27686_11_gram428_run0 0 0 3 7 (49902999851959) false = box27686_11_gram428_left := by decide +kernel

private def box27686_11_gram428_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram428_run0 0 0 3 7 (49902999851959) true).map Grid.toRows)
private def box27686_11_gram428_right : Option (Grid 12) := box27686_11_gram428_rightRows.map Grid.ofRows
private theorem box27686_11_gram428_right_eq : splitChild? row27686Orientation.signs box27686_11_gram428_run0 0 0 3 7 (49902999851959) true = box27686_11_gram428_right := by decide +kernel

private def box27686_11_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram428_left.bind (run row27686Orientation.signs 19 0x80a780a4a0948493a983a073a34140318790984084a58493807343714370974087a3a3717031))).map Grid.toRows)
private def box27686_11_gram429_run0 : Option (Grid 12) := box27686_11_gram429_run0Rows.map Grid.ofRows
private theorem box27686_11_gram429_run0_eq : (box27686_11_gram428_left.bind (run row27686Orientation.signs 19 0x80a780a4a0948493a983a073a34140318790984084a58493807343714370974087a3a3717031)) = box27686_11_gram429_run0 := by decide +kernel

private theorem box27686_11_gram429_run : box27686_11_gram428_left.bind (run row27686Orientation.signs 19 0x80a780a4a0948493a983a073a34140318790984084a58493807343714370974087a3a3717031) = box27686_11_gram429_run0 :=
  box27686_11_gram429_run0_eq

def box27686_11_gram429 : Tree 12 := .close 19 0x80a780a4a0948493a983a073a34140318790984084a58493807343714370974087a3a3717031
private theorem box27686_11_gram429_checked : box27686_11_gram429.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram428_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram429_run (by decide +kernel)

private def box27686_11_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram428_right.bind (run row27686Orientation.signs 17 0xa194a983985282a152a1a281a371a27195419231a321213082a78273917332718731))).map Grid.toRows)
private def box27686_11_gram430_run0 : Option (Grid 12) := box27686_11_gram430_run0Rows.map Grid.ofRows
private theorem box27686_11_gram430_run0_eq : (box27686_11_gram428_right.bind (run row27686Orientation.signs 17 0xa194a983985282a152a1a281a371a27195419231a321213082a78273917332718731)) = box27686_11_gram430_run0 := by decide +kernel

private theorem box27686_11_gram430_run : box27686_11_gram428_right.bind (run row27686Orientation.signs 17 0xa194a983985282a152a1a281a371a27195419231a321213082a78273917332718731) = box27686_11_gram430_run0 :=
  box27686_11_gram430_run0_eq

def box27686_11_gram430 : Tree 12 := .close 17 0xa194a983985282a152a1a281a371a27195419231a321213082a78273917332718731
private theorem box27686_11_gram430_checked : box27686_11_gram430.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram428_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram430_run (by decide +kernel)

def box27686_11_gram428 : Tree 12 := .split 3 0xa4715471a271 3 7 (49902999851959) box27686_11_gram429 box27686_11_gram430
private theorem box27686_11_gram428_checked : box27686_11_gram428.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram426_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram428_run box27686_11_gram428_left_eq box27686_11_gram428_right_eq box27686_11_gram429_checked box27686_11_gram430_checked

def box27686_11_gram426 : Tree 12 := .split 4 0xa32185a154a1a251 1 7 (-133868732912746) box27686_11_gram427 box27686_11_gram428
private theorem box27686_11_gram426_checked : box27686_11_gram426.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram425_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram426_run box27686_11_gram426_left_eq box27686_11_gram426_right_eq box27686_11_gram427_checked box27686_11_gram428_checked

private theorem box27686_11_gram431_run : box27686_11_gram425_right.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram425_right :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram425_right

private def box27686_11_gram431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram425_right 0 0 1 7 (-133868732912746) false).map Grid.toRows)
private def box27686_11_gram431_left : Option (Grid 12) := box27686_11_gram431_leftRows.map Grid.ofRows
private theorem box27686_11_gram431_left_eq : splitChild? row27686Orientation.signs box27686_11_gram425_right 0 0 1 7 (-133868732912746) false = box27686_11_gram431_left := by decide +kernel

private def box27686_11_gram431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram425_right 0 0 1 7 (-133868732912746) true).map Grid.toRows)
private def box27686_11_gram431_right : Option (Grid 12) := box27686_11_gram431_rightRows.map Grid.ofRows
private theorem box27686_11_gram431_right_eq : splitChild? row27686Orientation.signs box27686_11_gram425_right 0 0 1 7 (-133868732912746) true = box27686_11_gram431_right := by decide +kernel

private def box27686_11_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram431_left.bind (run row27686Orientation.signs 19 0x978398739872873282a1a281a2519231732197402130321082a782732173a271327187317031))).map Grid.toRows)
private def box27686_11_gram432_run0 : Option (Grid 12) := box27686_11_gram432_run0Rows.map Grid.ofRows
private theorem box27686_11_gram432_run0_eq : (box27686_11_gram431_left.bind (run row27686Orientation.signs 19 0x978398739872873282a1a281a2519231732197402130321082a782732173a271327187317031)) = box27686_11_gram432_run0 := by decide +kernel

private theorem box27686_11_gram432_run : box27686_11_gram431_left.bind (run row27686Orientation.signs 19 0x978398739872873282a1a281a2519231732197402130321082a782732173a271327187317031) = box27686_11_gram432_run0 :=
  box27686_11_gram432_run0_eq

def box27686_11_gram432 : Tree 12 := .close 19 0x978398739872873282a1a281a2519231732197402130321082a782732173a271327187317031
private theorem box27686_11_gram432_checked : box27686_11_gram432.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram431_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram432_run (by decide +kernel)

private def box27686_11_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram431_right.bind (run row27686Orientation.signs 4 0xa341435154a1a471))).map Grid.toRows)
private def box27686_11_gram433_run0 : Option (Grid 12) := box27686_11_gram433_run0Rows.map Grid.ofRows
private theorem box27686_11_gram433_run0_eq : (box27686_11_gram431_right.bind (run row27686Orientation.signs 4 0xa341435154a1a471)) = box27686_11_gram433_run0 := by decide +kernel

private theorem box27686_11_gram433_run : box27686_11_gram431_right.bind (run row27686Orientation.signs 4 0xa341435154a1a471) = box27686_11_gram433_run0 :=
  box27686_11_gram433_run0_eq

private def box27686_11_gram433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram433_run0 0 0 3 7 (49902999851959) false).map Grid.toRows)
private def box27686_11_gram433_left : Option (Grid 12) := box27686_11_gram433_leftRows.map Grid.ofRows
private theorem box27686_11_gram433_left_eq : splitChild? row27686Orientation.signs box27686_11_gram433_run0 0 0 3 7 (49902999851959) false = box27686_11_gram433_left := by decide +kernel

private def box27686_11_gram433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram433_run0 0 0 3 7 (49902999851959) true).map Grid.toRows)
private def box27686_11_gram433_right : Option (Grid 12) := box27686_11_gram433_rightRows.map Grid.ofRows
private theorem box27686_11_gram433_right_eq : splitChild? row27686Orientation.signs box27686_11_gram433_run0 0 0 3 7 (49902999851959) true = box27686_11_gram433_right := by decide +kernel

private def box27686_11_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram433_left.bind (run row27686Orientation.signs 8 0x90839873807387a1974087a3a3717031))).map Grid.toRows)
private def box27686_11_gram434_run0 : Option (Grid 12) := box27686_11_gram434_run0Rows.map Grid.ofRows
private theorem box27686_11_gram434_run0_eq : (box27686_11_gram433_left.bind (run row27686Orientation.signs 8 0x90839873807387a1974087a3a3717031)) = box27686_11_gram434_run0 := by decide +kernel

private theorem box27686_11_gram434_run : box27686_11_gram433_left.bind (run row27686Orientation.signs 8 0x90839873807387a1974087a3a3717031) = box27686_11_gram434_run0 :=
  box27686_11_gram434_run0_eq

def box27686_11_gram434 : Tree 12 := .close 8 0x90839873807387a1974087a3a3717031
private theorem box27686_11_gram434_checked : box27686_11_gram434.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram433_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram434_run (by decide +kernel)

private def box27686_11_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram433_right.bind (run row27686Orientation.signs 24 0x913090a8a983a083a07380739832873282a1a2719231a32121303210a271a94121303210a27382739173217332717031))).map Grid.toRows)
private def box27686_11_gram435_run0 : Option (Grid 12) := box27686_11_gram435_run0Rows.map Grid.ofRows
private theorem box27686_11_gram435_run0_eq : (box27686_11_gram433_right.bind (run row27686Orientation.signs 24 0x913090a8a983a083a07380739832873282a1a2719231a32121303210a271a94121303210a27382739173217332717031)) = box27686_11_gram435_run0 := by decide +kernel

private theorem box27686_11_gram435_run : box27686_11_gram433_right.bind (run row27686Orientation.signs 24 0x913090a8a983a083a07380739832873282a1a2719231a32121303210a271a94121303210a27382739173217332717031) = box27686_11_gram435_run0 :=
  box27686_11_gram435_run0_eq

def box27686_11_gram435 : Tree 12 := .close 24 0x913090a8a983a083a07380739832873282a1a2719231a32121303210a271a94121303210a27382739173217332717031
private theorem box27686_11_gram435_checked : box27686_11_gram435.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram433_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram435_run (by decide +kernel)

def box27686_11_gram433 : Tree 12 := .split 4 0xa341435154a1a471 3 7 (49902999851959) box27686_11_gram434 box27686_11_gram435
private theorem box27686_11_gram433_checked : box27686_11_gram433.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram431_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram433_run box27686_11_gram433_left_eq box27686_11_gram433_right_eq box27686_11_gram434_checked box27686_11_gram435_checked

def box27686_11_gram431 : Tree 12 := .split 0 0x0 1 7 (-133868732912746) box27686_11_gram432 box27686_11_gram433
private theorem box27686_11_gram431_checked : box27686_11_gram431.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram425_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram431_run box27686_11_gram431_left_eq box27686_11_gram431_right_eq box27686_11_gram432_checked box27686_11_gram433_checked

def box27686_11_gram425 : Tree 12 := .split 9 0x321082732130321021303210923021303271 1 10 (42833702452090) box27686_11_gram426 box27686_11_gram431
private theorem box27686_11_gram425_checked : box27686_11_gram425.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram417_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram425_run box27686_11_gram425_left_eq box27686_11_gram425_right_eq box27686_11_gram426_checked box27686_11_gram431_checked

def box27686_11_gram417 : Tree 12 := .split 1 0x9741 3 7 (37895192257486) box27686_11_gram418 box27686_11_gram425
private theorem box27686_11_gram417_checked : box27686_11_gram417.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram415_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram417_run box27686_11_gram417_left_eq box27686_11_gram417_right_eq box27686_11_gram418_checked box27686_11_gram425_checked

def box27686_11_gram415 : Tree 12 := .split 0 0x0 1 7 (-154973422175679) box27686_11_gram416 box27686_11_gram417
private theorem box27686_11_gram415_checked : box27686_11_gram415.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram414_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram415_run box27686_11_gram415_left_eq box27686_11_gram415_right_eq box27686_11_gram416_checked box27686_11_gram417_checked

private theorem box27686_11_gram436_run : box27686_11_gram414_right.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram414_right :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram414_right

private def box27686_11_gram436_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram414_right 0 0 1 7 (-154973422175679) false).map Grid.toRows)
private def box27686_11_gram436_left : Option (Grid 12) := box27686_11_gram436_leftRows.map Grid.ofRows
private theorem box27686_11_gram436_left_eq : splitChild? row27686Orientation.signs box27686_11_gram414_right 0 0 1 7 (-154973422175679) false = box27686_11_gram436_left := by decide +kernel

private def box27686_11_gram436_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram414_right 0 0 1 7 (-154973422175679) true).map Grid.toRows)
private def box27686_11_gram436_right : Option (Grid 12) := box27686_11_gram436_rightRows.map Grid.ofRows
private theorem box27686_11_gram436_right_eq : splitChild? row27686Orientation.signs box27686_11_gram414_right 0 0 1 7 (-154973422175679) true = box27686_11_gram436_right := by decide +kernel

private def box27686_11_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram436_left.bind (run row27686Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27686_11_gram437_run0 : Option (Grid 12) := box27686_11_gram437_run0Rows.map Grid.ofRows
private theorem box27686_11_gram437_run0_eq : (box27686_11_gram436_left.bind (run row27686Orientation.signs 2 0x31203271)) = box27686_11_gram437_run0 := by decide +kernel

private theorem box27686_11_gram437_run : box27686_11_gram436_left.bind (run row27686Orientation.signs 2 0x31203271) = box27686_11_gram437_run0 :=
  box27686_11_gram437_run0_eq

def box27686_11_gram437 : Tree 12 := .close 2 0x31203271
private theorem box27686_11_gram437_checked : box27686_11_gram437.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram436_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram437_run (by decide +kernel)

private def box27686_11_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram436_right.bind (run row27686Orientation.signs 2 0xa4719741))).map Grid.toRows)
private def box27686_11_gram438_run0 : Option (Grid 12) := box27686_11_gram438_run0Rows.map Grid.ofRows
private theorem box27686_11_gram438_run0_eq : (box27686_11_gram436_right.bind (run row27686Orientation.signs 2 0xa4719741)) = box27686_11_gram438_run0 := by decide +kernel

private theorem box27686_11_gram438_run : box27686_11_gram436_right.bind (run row27686Orientation.signs 2 0xa4719741) = box27686_11_gram438_run0 :=
  box27686_11_gram438_run0_eq

private def box27686_11_gram438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram438_run0 0 0 3 7 (37895192257486) false).map Grid.toRows)
private def box27686_11_gram438_left : Option (Grid 12) := box27686_11_gram438_leftRows.map Grid.ofRows
private theorem box27686_11_gram438_left_eq : splitChild? row27686Orientation.signs box27686_11_gram438_run0 0 0 3 7 (37895192257486) false = box27686_11_gram438_left := by decide +kernel

private def box27686_11_gram438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram438_run0 0 0 3 7 (37895192257486) true).map Grid.toRows)
private def box27686_11_gram438_right : Option (Grid 12) := box27686_11_gram438_rightRows.map Grid.ofRows
private theorem box27686_11_gram438_right_eq : splitChild? row27686Orientation.signs box27686_11_gram438_run0 0 0 3 7 (37895192257486) true = box27686_11_gram438_right := by decide +kernel

private theorem box27686_11_gram439_run : box27686_11_gram438_left.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram438_left :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram438_left

private def box27686_11_gram439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram438_left 0 0 1 10 (89453929917238) false).map Grid.toRows)
private def box27686_11_gram439_left : Option (Grid 12) := box27686_11_gram439_leftRows.map Grid.ofRows
private theorem box27686_11_gram439_left_eq : splitChild? row27686Orientation.signs box27686_11_gram438_left 0 0 1 10 (89453929917238) false = box27686_11_gram439_left := by decide +kernel

private def box27686_11_gram439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram438_left 0 0 1 10 (89453929917238) true).map Grid.toRows)
private def box27686_11_gram439_right : Option (Grid 12) := box27686_11_gram439_rightRows.map Grid.ofRows
private theorem box27686_11_gram439_right_eq : splitChild? row27686Orientation.signs box27686_11_gram438_left 0 0 1 10 (89453929917238) true = box27686_11_gram439_right := by decide +kernel

private def box27686_11_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram439_left.bind (run row27686Orientation.signs 2 0x435154a1))).map Grid.toRows)
private def box27686_11_gram440_run0 : Option (Grid 12) := box27686_11_gram440_run0Rows.map Grid.ofRows
private theorem box27686_11_gram440_run0_eq : (box27686_11_gram439_left.bind (run row27686Orientation.signs 2 0x435154a1)) = box27686_11_gram440_run0 := by decide +kernel

private theorem box27686_11_gram440_run : box27686_11_gram439_left.bind (run row27686Orientation.signs 2 0x435154a1) = box27686_11_gram440_run0 :=
  box27686_11_gram440_run0_eq

private def box27686_11_gram440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram440_run0 0 0 1 7 (-133868732912746) false).map Grid.toRows)
private def box27686_11_gram440_left : Option (Grid 12) := box27686_11_gram440_leftRows.map Grid.ofRows
private theorem box27686_11_gram440_left_eq : splitChild? row27686Orientation.signs box27686_11_gram440_run0 0 0 1 7 (-133868732912746) false = box27686_11_gram440_left := by decide +kernel

private def box27686_11_gram440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram440_run0 0 0 1 7 (-133868732912746) true).map Grid.toRows)
private def box27686_11_gram440_right : Option (Grid 12) := box27686_11_gram440_rightRows.map Grid.ofRows
private theorem box27686_11_gram440_right_eq : splitChild? row27686Orientation.signs box27686_11_gram440_run0 0 0 1 7 (-133868732912746) true = box27686_11_gram440_right := by decide +kernel

private def box27686_11_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram440_left.bind (run row27686Orientation.signs 11 0x987387a19870974087a3a341403143714370a4717031))).map Grid.toRows)
private def box27686_11_gram441_run0 : Option (Grid 12) := box27686_11_gram441_run0Rows.map Grid.ofRows
private theorem box27686_11_gram441_run0_eq : (box27686_11_gram440_left.bind (run row27686Orientation.signs 11 0x987387a19870974087a3a341403143714370a4717031)) = box27686_11_gram441_run0 := by decide +kernel

private theorem box27686_11_gram441_run : box27686_11_gram440_left.bind (run row27686Orientation.signs 11 0x987387a19870974087a3a341403143714370a4717031) = box27686_11_gram441_run0 :=
  box27686_11_gram441_run0_eq

def box27686_11_gram441 : Tree 12 := .close 11 0x987387a19870974087a3a341403143714370a4717031
private theorem box27686_11_gram441_checked : box27686_11_gram441.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram440_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram441_run (by decide +kernel)

private def box27686_11_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram440_right.bind (run row27686Orientation.signs 10 0x987387a19871974087a3a3414031a47143717031))).map Grid.toRows)
private def box27686_11_gram442_run0 : Option (Grid 12) := box27686_11_gram442_run0Rows.map Grid.ofRows
private theorem box27686_11_gram442_run0_eq : (box27686_11_gram440_right.bind (run row27686Orientation.signs 10 0x987387a19871974087a3a3414031a47143717031)) = box27686_11_gram442_run0 := by decide +kernel

private theorem box27686_11_gram442_run : box27686_11_gram440_right.bind (run row27686Orientation.signs 10 0x987387a19871974087a3a3414031a47143717031) = box27686_11_gram442_run0 :=
  box27686_11_gram442_run0_eq

def box27686_11_gram442 : Tree 12 := .close 10 0x987387a19871974087a3a3414031a47143717031
private theorem box27686_11_gram442_checked : box27686_11_gram442.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram440_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram442_run (by decide +kernel)

def box27686_11_gram440 : Tree 12 := .split 2 0x435154a1 1 7 (-133868732912746) box27686_11_gram441 box27686_11_gram442
private theorem box27686_11_gram440_checked : box27686_11_gram440.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram439_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram440_run box27686_11_gram440_left_eq box27686_11_gram440_right_eq box27686_11_gram441_checked box27686_11_gram442_checked

private def box27686_11_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram439_right.bind (run row27686Orientation.signs 3 0x435154a1a941))).map Grid.toRows)
private def box27686_11_gram443_run0 : Option (Grid 12) := box27686_11_gram443_run0Rows.map Grid.ofRows
private theorem box27686_11_gram443_run0_eq : (box27686_11_gram439_right.bind (run row27686Orientation.signs 3 0x435154a1a941)) = box27686_11_gram443_run0 := by decide +kernel

private theorem box27686_11_gram443_run : box27686_11_gram439_right.bind (run row27686Orientation.signs 3 0x435154a1a941) = box27686_11_gram443_run0 :=
  box27686_11_gram443_run0_eq

private def box27686_11_gram443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram443_run0 0 0 1 7 (-133868732912746) false).map Grid.toRows)
private def box27686_11_gram443_left : Option (Grid 12) := box27686_11_gram443_leftRows.map Grid.ofRows
private theorem box27686_11_gram443_left_eq : splitChild? row27686Orientation.signs box27686_11_gram443_run0 0 0 1 7 (-133868732912746) false = box27686_11_gram443_left := by decide +kernel

private def box27686_11_gram443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram443_run0 0 0 1 7 (-133868732912746) true).map Grid.toRows)
private def box27686_11_gram443_right : Option (Grid 12) := box27686_11_gram443_rightRows.map Grid.ofRows
private theorem box27686_11_gram443_right_eq : splitChild? row27686Orientation.signs box27686_11_gram443_run0 0 0 1 7 (-133868732912746) true = box27686_11_gram443_right := by decide +kernel

private def box27686_11_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram443_left.bind (run row27686Orientation.signs 27 0xa094a983a341a4909870a983907380739870974087a3a07390738073a3414031974087a34351a051a341507375a154a1a47143717031))).map Grid.toRows)
private def box27686_11_gram444_run0 : Option (Grid 12) := box27686_11_gram444_run0Rows.map Grid.ofRows
private theorem box27686_11_gram444_run0_eq : (box27686_11_gram443_left.bind (run row27686Orientation.signs 27 0xa094a983a341a4909870a983907380739870974087a3a07390738073a3414031974087a34351a051a341507375a154a1a47143717031)) = box27686_11_gram444_run0 := by decide +kernel

private theorem box27686_11_gram444_run : box27686_11_gram443_left.bind (run row27686Orientation.signs 27 0xa094a983a341a4909870a983907380739870974087a3a07390738073a3414031974087a34351a051a341507375a154a1a47143717031) = box27686_11_gram444_run0 :=
  box27686_11_gram444_run0_eq

def box27686_11_gram444 : Tree 12 := .close 27 0xa094a983a341a4909870a983907380739870974087a3a07390738073a3414031974087a34351a051a341507375a154a1a47143717031
private theorem box27686_11_gram444_checked : box27686_11_gram444.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram443_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram444_run (by decide +kernel)

private def box27686_11_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram443_right.bind (run row27686Orientation.signs 19 0xa087a09470948793a9839783807387a19871974087a3a051a341a04150414031a47143717031))).map Grid.toRows)
private def box27686_11_gram445_run0 : Option (Grid 12) := box27686_11_gram445_run0Rows.map Grid.ofRows
private theorem box27686_11_gram445_run0_eq : (box27686_11_gram443_right.bind (run row27686Orientation.signs 19 0xa087a09470948793a9839783807387a19871974087a3a051a341a04150414031a47143717031)) = box27686_11_gram445_run0 := by decide +kernel

private theorem box27686_11_gram445_run : box27686_11_gram443_right.bind (run row27686Orientation.signs 19 0xa087a09470948793a9839783807387a19871974087a3a051a341a04150414031a47143717031) = box27686_11_gram445_run0 :=
  box27686_11_gram445_run0_eq

def box27686_11_gram445 : Tree 12 := .close 19 0xa087a09470948793a9839783807387a19871974087a3a051a341a04150414031a47143717031
private theorem box27686_11_gram445_checked : box27686_11_gram445.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram443_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram445_run (by decide +kernel)

def box27686_11_gram443 : Tree 12 := .split 3 0x435154a1a941 1 7 (-133868732912746) box27686_11_gram444 box27686_11_gram445
private theorem box27686_11_gram443_checked : box27686_11_gram443.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram439_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram443_run box27686_11_gram443_left_eq box27686_11_gram443_right_eq box27686_11_gram444_checked box27686_11_gram445_checked

def box27686_11_gram439 : Tree 12 := .split 0 0x0 1 10 (89453929917238) box27686_11_gram440 box27686_11_gram443
private theorem box27686_11_gram439_checked : box27686_11_gram439.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram438_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram439_run box27686_11_gram439_left_eq box27686_11_gram439_right_eq box27686_11_gram440_checked box27686_11_gram443_checked

private def box27686_11_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram438_right.bind (run row27686Orientation.signs 4 0x3210917321737031))).map Grid.toRows)
private def box27686_11_gram446_run0 : Option (Grid 12) := box27686_11_gram446_run0Rows.map Grid.ofRows
private theorem box27686_11_gram446_run0_eq : (box27686_11_gram438_right.bind (run row27686Orientation.signs 4 0x3210917321737031)) = box27686_11_gram446_run0 := by decide +kernel

private theorem box27686_11_gram446_run : box27686_11_gram438_right.bind (run row27686Orientation.signs 4 0x3210917321737031) = box27686_11_gram446_run0 :=
  box27686_11_gram446_run0_eq

private def box27686_11_gram446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram446_run0 0 0 1 10 (89453929917238) false).map Grid.toRows)
private def box27686_11_gram446_left : Option (Grid 12) := box27686_11_gram446_leftRows.map Grid.ofRows
private theorem box27686_11_gram446_left_eq : splitChild? row27686Orientation.signs box27686_11_gram446_run0 0 0 1 10 (89453929917238) false = box27686_11_gram446_left := by decide +kernel

private def box27686_11_gram446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram446_run0 0 0 1 10 (89453929917238) true).map Grid.toRows)
private def box27686_11_gram446_right : Option (Grid 12) := box27686_11_gram446_rightRows.map Grid.ofRows
private theorem box27686_11_gram446_right_eq : splitChild? row27686Orientation.signs box27686_11_gram446_run0 0 0 1 10 (89453929917238) true = box27686_11_gram446_right := by decide +kernel

private def box27686_11_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram446_left.bind (run row27686Orientation.signs 4 0x4351a94154a1a471))).map Grid.toRows)
private def box27686_11_gram447_run0 : Option (Grid 12) := box27686_11_gram447_run0Rows.map Grid.ofRows
private theorem box27686_11_gram447_run0_eq : (box27686_11_gram446_left.bind (run row27686Orientation.signs 4 0x4351a94154a1a471)) = box27686_11_gram447_run0 := by decide +kernel

private theorem box27686_11_gram447_run : box27686_11_gram446_left.bind (run row27686Orientation.signs 4 0x4351a94154a1a471) = box27686_11_gram447_run0 :=
  box27686_11_gram447_run0_eq

private def box27686_11_gram447_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram447_run0 0 0 1 7 (-133868732912746) false).map Grid.toRows)
private def box27686_11_gram447_left : Option (Grid 12) := box27686_11_gram447_leftRows.map Grid.ofRows
private theorem box27686_11_gram447_left_eq : splitChild? row27686Orientation.signs box27686_11_gram447_run0 0 0 1 7 (-133868732912746) false = box27686_11_gram447_left := by decide +kernel

private def box27686_11_gram447_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram447_run0 0 0 1 7 (-133868732912746) true).map Grid.toRows)
private def box27686_11_gram447_right : Option (Grid 12) := box27686_11_gram447_rightRows.map Grid.ofRows
private theorem box27686_11_gram447_right_eq : splitChild? row27686Orientation.signs box27686_11_gram447_run0 0 0 1 7 (-133868732912746) true = box27686_11_gram447_right := by decide +kernel

private def box27686_11_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram447_left.bind (run row27686Orientation.signs 18 0xa094a983a073a372a271a051a3415021987097402130321021738073a471437132717031))).map Grid.toRows)
private def box27686_11_gram448_run0 : Option (Grid 12) := box27686_11_gram448_run0Rows.map Grid.ofRows
private theorem box27686_11_gram448_run0_eq : (box27686_11_gram447_left.bind (run row27686Orientation.signs 18 0xa094a983a073a372a271a051a3415021987097402130321021738073a471437132717031)) = box27686_11_gram448_run0 := by decide +kernel

private theorem box27686_11_gram448_run : box27686_11_gram447_left.bind (run row27686Orientation.signs 18 0xa094a983a073a372a271a051a3415021987097402130321021738073a471437132717031) = box27686_11_gram448_run0 :=
  box27686_11_gram448_run0_eq

def box27686_11_gram448 : Tree 12 := .close 18 0xa094a983a073a372a271a051a3415021987097402130321021738073a471437132717031
private theorem box27686_11_gram448_checked : box27686_11_gram448.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram447_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram448_run (by decide +kernel)

private def box27686_11_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram447_right.bind (run row27686Orientation.signs 20 0xa983a34198a0a4909870a98380739871a940974087a3a073a051a3414031507375a1a47143717031))).map Grid.toRows)
private def box27686_11_gram449_run0 : Option (Grid 12) := box27686_11_gram449_run0Rows.map Grid.ofRows
private theorem box27686_11_gram449_run0_eq : (box27686_11_gram447_right.bind (run row27686Orientation.signs 20 0xa983a34198a0a4909870a98380739871a940974087a3a073a051a3414031507375a1a47143717031)) = box27686_11_gram449_run0 := by decide +kernel

private theorem box27686_11_gram449_run : box27686_11_gram447_right.bind (run row27686Orientation.signs 20 0xa983a34198a0a4909870a98380739871a940974087a3a073a051a3414031507375a1a47143717031) = box27686_11_gram449_run0 :=
  box27686_11_gram449_run0_eq

def box27686_11_gram449 : Tree 12 := .close 20 0xa983a34198a0a4909870a98380739871a940974087a3a073a051a3414031507375a1a47143717031
private theorem box27686_11_gram449_checked : box27686_11_gram449.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram447_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram449_run (by decide +kernel)

def box27686_11_gram447 : Tree 12 := .split 4 0x4351a94154a1a471 1 7 (-133868732912746) box27686_11_gram448 box27686_11_gram449
private theorem box27686_11_gram447_checked : box27686_11_gram447.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram446_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram447_run box27686_11_gram447_left_eq box27686_11_gram447_right_eq box27686_11_gram448_checked box27686_11_gram449_checked

private def box27686_11_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram446_right.bind (run row27686Orientation.signs 5 0xa051507375a1a941a341))).map Grid.toRows)
private def box27686_11_gram450_run0 : Option (Grid 12) := box27686_11_gram450_run0Rows.map Grid.ofRows
private theorem box27686_11_gram450_run0_eq : (box27686_11_gram446_right.bind (run row27686Orientation.signs 5 0xa051507375a1a941a341)) = box27686_11_gram450_run0 := by decide +kernel

private theorem box27686_11_gram450_run : box27686_11_gram446_right.bind (run row27686Orientation.signs 5 0xa051507375a1a941a341) = box27686_11_gram450_run0 :=
  box27686_11_gram450_run0_eq

private def box27686_11_gram450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram450_run0 0 0 1 7 (-133868732912746) false).map Grid.toRows)
private def box27686_11_gram450_left : Option (Grid 12) := box27686_11_gram450_leftRows.map Grid.ofRows
private theorem box27686_11_gram450_left_eq : splitChild? row27686Orientation.signs box27686_11_gram450_run0 0 0 1 7 (-133868732912746) false = box27686_11_gram450_left := by decide +kernel

private def box27686_11_gram450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram450_run0 0 0 1 7 (-133868732912746) true).map Grid.toRows)
private def box27686_11_gram450_right : Option (Grid 12) := box27686_11_gram450_rightRows.map Grid.ofRows
private theorem box27686_11_gram450_right_eq : splitChild? row27686Orientation.signs box27686_11_gram450_run0 0 0 1 7 (-133868732912746) true = box27686_11_gram450_right := by decide +kernel

private def box27686_11_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram450_left.bind (run row27686Orientation.signs 13 0xa9839871a34187a0a370a940974091749173a0738073a4717031))).map Grid.toRows)
private def box27686_11_gram451_run0 : Option (Grid 12) := box27686_11_gram451_run0Rows.map Grid.ofRows
private theorem box27686_11_gram451_run0_eq : (box27686_11_gram450_left.bind (run row27686Orientation.signs 13 0xa9839871a34187a0a370a940974091749173a0738073a4717031)) = box27686_11_gram451_run0 := by decide +kernel

private theorem box27686_11_gram451_run : box27686_11_gram450_left.bind (run row27686Orientation.signs 13 0xa9839871a34187a0a370a940974091749173a0738073a4717031) = box27686_11_gram451_run0 :=
  box27686_11_gram451_run0_eq

def box27686_11_gram451 : Tree 12 := .close 13 0xa9839871a34187a0a370a940974091749173a0738073a4717031
private theorem box27686_11_gram451_checked : box27686_11_gram451.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram450_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram451_run (by decide +kernel)

private def box27686_11_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram450_right.bind (run row27686Orientation.signs 10 0x974087a3a34140314351547175a1a47143717031))).map Grid.toRows)
private def box27686_11_gram452_run0 : Option (Grid 12) := box27686_11_gram452_run0Rows.map Grid.ofRows
private theorem box27686_11_gram452_run0_eq : (box27686_11_gram450_right.bind (run row27686Orientation.signs 10 0x974087a3a34140314351547175a1a47143717031)) = box27686_11_gram452_run0 := by decide +kernel

private theorem box27686_11_gram452_run : box27686_11_gram450_right.bind (run row27686Orientation.signs 10 0x974087a3a34140314351547175a1a47143717031) = box27686_11_gram452_run0 :=
  box27686_11_gram452_run0_eq

private def box27686_11_gram452_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram452_run0 0 0 3 7 (49902999851959) false).map Grid.toRows)
private def box27686_11_gram452_left : Option (Grid 12) := box27686_11_gram452_leftRows.map Grid.ofRows
private theorem box27686_11_gram452_left_eq : splitChild? row27686Orientation.signs box27686_11_gram452_run0 0 0 3 7 (49902999851959) false = box27686_11_gram452_left := by decide +kernel

private def box27686_11_gram452_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram452_run0 0 0 3 7 (49902999851959) true).map Grid.toRows)
private def box27686_11_gram452_right : Option (Grid 12) := box27686_11_gram452_rightRows.map Grid.ofRows
private theorem box27686_11_gram452_right_eq : splitChild? row27686Orientation.signs box27686_11_gram452_run0 0 0 3 7 (49902999851959) true = box27686_11_gram452_right := by decide +kernel

private def box27686_11_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram452_left.bind (run row27686Orientation.signs 12 0xa983a3419870a940974087a380a3a0739073a37143717031))).map Grid.toRows)
private def box27686_11_gram453_run0 : Option (Grid 12) := box27686_11_gram453_run0Rows.map Grid.ofRows
private theorem box27686_11_gram453_run0_eq : (box27686_11_gram452_left.bind (run row27686Orientation.signs 12 0xa983a3419870a940974087a380a3a0739073a37143717031)) = box27686_11_gram453_run0 := by decide +kernel

private theorem box27686_11_gram453_run : box27686_11_gram452_left.bind (run row27686Orientation.signs 12 0xa983a3419870a940974087a380a3a0739073a37143717031) = box27686_11_gram453_run0 :=
  box27686_11_gram453_run0_eq

def box27686_11_gram453 : Tree 12 := .close 12 0xa983a3419870a940974087a380a3a0739073a37143717031
private theorem box27686_11_gram453_checked : box27686_11_gram453.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram452_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram453_run (by decide +kernel)

private def box27686_11_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram452_right.bind (run row27686Orientation.signs 15 0x987387a1984187a084a0987084a787a384939173a0738073437187317031))).map Grid.toRows)
private def box27686_11_gram454_run0 : Option (Grid 12) := box27686_11_gram454_run0Rows.map Grid.ofRows
private theorem box27686_11_gram454_run0_eq : (box27686_11_gram452_right.bind (run row27686Orientation.signs 15 0x987387a1984187a084a0987084a787a384939173a0738073437187317031)) = box27686_11_gram454_run0 := by decide +kernel

private theorem box27686_11_gram454_run : box27686_11_gram452_right.bind (run row27686Orientation.signs 15 0x987387a1984187a084a0987084a787a384939173a0738073437187317031) = box27686_11_gram454_run0 :=
  box27686_11_gram454_run0_eq

def box27686_11_gram454 : Tree 12 := .close 15 0x987387a1984187a084a0987084a787a384939173a0738073437187317031
private theorem box27686_11_gram454_checked : box27686_11_gram454.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram452_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram454_run (by decide +kernel)

def box27686_11_gram452 : Tree 12 := .split 10 0x974087a3a34140314351547175a1a47143717031 3 7 (49902999851959) box27686_11_gram453 box27686_11_gram454
private theorem box27686_11_gram452_checked : box27686_11_gram452.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram450_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram452_run box27686_11_gram452_left_eq box27686_11_gram452_right_eq box27686_11_gram453_checked box27686_11_gram454_checked

def box27686_11_gram450 : Tree 12 := .split 5 0xa051507375a1a941a341 1 7 (-133868732912746) box27686_11_gram451 box27686_11_gram452
private theorem box27686_11_gram450_checked : box27686_11_gram450.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram446_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram450_run box27686_11_gram450_left_eq box27686_11_gram450_right_eq box27686_11_gram451_checked box27686_11_gram452_checked

def box27686_11_gram446 : Tree 12 := .split 4 0x3210917321737031 1 10 (89453929917238) box27686_11_gram447 box27686_11_gram450
private theorem box27686_11_gram446_checked : box27686_11_gram446.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram438_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram446_run box27686_11_gram446_left_eq box27686_11_gram446_right_eq box27686_11_gram447_checked box27686_11_gram450_checked

def box27686_11_gram438 : Tree 12 := .split 2 0xa4719741 3 7 (37895192257486) box27686_11_gram439 box27686_11_gram446
private theorem box27686_11_gram438_checked : box27686_11_gram438.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram436_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram438_run box27686_11_gram438_left_eq box27686_11_gram438_right_eq box27686_11_gram439_checked box27686_11_gram446_checked

def box27686_11_gram436 : Tree 12 := .split 0 0x0 1 7 (-154973422175679) box27686_11_gram437 box27686_11_gram438
private theorem box27686_11_gram436_checked : box27686_11_gram436.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram414_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram436_run box27686_11_gram436_left_eq box27686_11_gram436_right_eq box27686_11_gram437_checked box27686_11_gram438_checked

def box27686_11_gram414 : Tree 12 := .split 1 0x9173 1 10 (66143816184664) box27686_11_gram415 box27686_11_gram436
private theorem box27686_11_gram414_checked : box27686_11_gram414.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram413_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram414_run box27686_11_gram414_left_eq box27686_11_gram414_right_eq box27686_11_gram415_checked box27686_11_gram436_checked

private def box27686_11_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram413_right.bind (run row27686Orientation.signs 32 0x73a88793a3217321987097402130321087938073a271974187317031403198708073437271327032437142719741873142317031732121303210a2737132437121303210917371322130321021733271))).map Grid.toRows)
private def box27686_11_gram455_run0 : Option (Grid 12) := box27686_11_gram455_run0Rows.map Grid.ofRows
private theorem box27686_11_gram455_run0_eq : (box27686_11_gram413_right.bind (run row27686Orientation.signs 32 0x73a88793a3217321987097402130321087938073a271974187317031403198708073437271327032437142719741873142317031732121303210a2737132437121303210917371322130321021733271)) = box27686_11_gram455_run0 := by decide +kernel

private def box27686_11_gram455_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram455_run0.bind (run row27686Orientation.signs 8 0x73a88793a32173219870974021303210))).map Grid.toRows)
private def box27686_11_gram455_run32 : Option (Grid 12) := box27686_11_gram455_run32Rows.map Grid.ofRows
private theorem box27686_11_gram455_run32_eq : (box27686_11_gram455_run0.bind (run row27686Orientation.signs 8 0x73a88793a32173219870974021303210)) = box27686_11_gram455_run32 := by decide +kernel

private theorem box27686_11_gram455_run : box27686_11_gram413_right.bind (run row27686Orientation.signs 40 0x73a88793a3217321987097402130321087938073a271974187317031403198708073437271327032437142719741873142317031732121303210a2737132437121303210917371322130321021733271) = box27686_11_gram455_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x73a88793a3217321987097402130321087938073a271974187317031403198708073437271327032437142719741873142317031732121303210a2737132437121303210917371322130321021733271 box27686_11_gram455_run0_eq (box27686_11_gram455_run32_eq)

def box27686_11_gram455 : Tree 12 := .close 40 0x73a88793a3217321987097402130321087938073a271974187317031403198708073437271327032437142719741873142317031732121303210a2737132437121303210917371322130321021733271
private theorem box27686_11_gram455_checked : box27686_11_gram455.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram413_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram455_run (by decide +kernel)

def box27686_11_gram413 : Tree 12 := .split 0 0x0 3 7 (61910807446432) box27686_11_gram414 box27686_11_gram455
theorem box27686_11_gram413_checked : box27686_11_gram413.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram412_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram413_run box27686_11_gram413_left_eq box27686_11_gram413_right_eq box27686_11_gram414_checked box27686_11_gram455_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
