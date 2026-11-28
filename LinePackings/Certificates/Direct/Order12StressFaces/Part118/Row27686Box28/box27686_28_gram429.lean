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
private theorem box27686_28_gram429_run : box27686_28_gram391_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram391_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram391_right

private def box27686_28_gram429_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram391_right 0 0 1 7 (-96415740332584) false).map Grid.toRows)
private def box27686_28_gram429_left : Option (Grid 12) := box27686_28_gram429_leftRows.map Grid.ofRows
private theorem box27686_28_gram429_left_eq : splitChild? row27686Orientation.signs box27686_28_gram391_right 0 0 1 7 (-96415740332584) false = box27686_28_gram429_left := by decide +kernel

private def box27686_28_gram429_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram391_right 0 0 1 7 (-96415740332584) true).map Grid.toRows)
private def box27686_28_gram429_right : Option (Grid 12) := box27686_28_gram429_rightRows.map Grid.ofRows
private theorem box27686_28_gram429_right_eq : splitChild? row27686Orientation.signs box27686_28_gram391_right 0 0 1 7 (-96415740332584) true = box27686_28_gram429_right := by decide +kernel

private def box27686_28_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram429_left.bind (run row27686Orientation.signs 2 0xa4717031))).map Grid.toRows)
private def box27686_28_gram430_run0 : Option (Grid 12) := box27686_28_gram430_run0Rows.map Grid.ofRows
private theorem box27686_28_gram430_run0_eq : (box27686_28_gram429_left.bind (run row27686Orientation.signs 2 0xa4717031)) = box27686_28_gram430_run0 := by decide +kernel

private theorem box27686_28_gram430_run : box27686_28_gram429_left.bind (run row27686Orientation.signs 2 0xa4717031) = box27686_28_gram430_run0 :=
  box27686_28_gram430_run0_eq

private def box27686_28_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram430_run0 0 0 1 10 (96415740332583) false).map Grid.toRows)
private def box27686_28_gram430_left : Option (Grid 12) := box27686_28_gram430_leftRows.map Grid.ofRows
private theorem box27686_28_gram430_left_eq : splitChild? row27686Orientation.signs box27686_28_gram430_run0 0 0 1 10 (96415740332583) false = box27686_28_gram430_left := by decide +kernel

private def box27686_28_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram430_run0 0 0 1 10 (96415740332583) true).map Grid.toRows)
private def box27686_28_gram430_right : Option (Grid 12) := box27686_28_gram430_rightRows.map Grid.ofRows
private theorem box27686_28_gram430_right_eq : splitChild? row27686Orientation.signs box27686_28_gram430_run0 0 0 1 10 (96415740332583) true = box27686_28_gram430_right := by decide +kernel

private def box27686_28_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram430_left.bind (run row27686Orientation.signs 22 0x7193978387a18190917497839810917497839840983084a7807387a187a3a34184934371437575a154a1a371))).map Grid.toRows)
private def box27686_28_gram431_run0 : Option (Grid 12) := box27686_28_gram431_run0Rows.map Grid.ofRows
private theorem box27686_28_gram431_run0_eq : (box27686_28_gram430_left.bind (run row27686Orientation.signs 22 0x7193978387a18190917497839810917497839840983084a7807387a187a3a34184934371437575a154a1a371)) = box27686_28_gram431_run0 := by decide +kernel

private theorem box27686_28_gram431_run : box27686_28_gram430_left.bind (run row27686Orientation.signs 22 0x7193978387a18190917497839810917497839840983084a7807387a187a3a34184934371437575a154a1a371) = box27686_28_gram431_run0 :=
  box27686_28_gram431_run0_eq

def box27686_28_gram431 : Tree 12 := .close 22 0x7193978387a18190917497839810917497839840983084a7807387a187a3a34184934371437575a154a1a371
private theorem box27686_28_gram431_checked : box27686_28_gram431.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram430_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram431_run (by decide +kernel)

private def box27686_28_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram430_right.bind (run row27686Orientation.signs 4 0x437575a154a1a941))).map Grid.toRows)
private def box27686_28_gram432_run0 : Option (Grid 12) := box27686_28_gram432_run0Rows.map Grid.ofRows
private theorem box27686_28_gram432_run0_eq : (box27686_28_gram430_right.bind (run row27686Orientation.signs 4 0x437575a154a1a941)) = box27686_28_gram432_run0 := by decide +kernel

private theorem box27686_28_gram432_run : box27686_28_gram430_right.bind (run row27686Orientation.signs 4 0x437575a154a1a941) = box27686_28_gram432_run0 :=
  box27686_28_gram432_run0_eq

private def box27686_28_gram432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram432_run0 0 0 3 7 (9193845359897) false).map Grid.toRows)
private def box27686_28_gram432_left : Option (Grid 12) := box27686_28_gram432_leftRows.map Grid.ofRows
private theorem box27686_28_gram432_left_eq : splitChild? row27686Orientation.signs box27686_28_gram432_run0 0 0 3 7 (9193845359897) false = box27686_28_gram432_left := by decide +kernel

private def box27686_28_gram432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram432_run0 0 0 3 7 (9193845359897) true).map Grid.toRows)
private def box27686_28_gram432_right : Option (Grid 12) := box27686_28_gram432_rightRows.map Grid.ofRows
private theorem box27686_28_gram432_right_eq : splitChild? row27686Orientation.signs box27686_28_gram432_run0 0 0 3 7 (9193845359897) true = box27686_28_gram432_right := by decide +kernel

private def box27686_28_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram432_left.bind (run row27686Orientation.signs 2 0x91434371))).map Grid.toRows)
private def box27686_28_gram433_run0 : Option (Grid 12) := box27686_28_gram433_run0Rows.map Grid.ofRows
private theorem box27686_28_gram433_run0_eq : (box27686_28_gram432_left.bind (run row27686Orientation.signs 2 0x91434371)) = box27686_28_gram433_run0 := by decide +kernel

private theorem box27686_28_gram433_run : box27686_28_gram432_left.bind (run row27686Orientation.signs 2 0x91434371) = box27686_28_gram433_run0 :=
  box27686_28_gram433_run0_eq

private def box27686_28_gram433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram433_run0 0 0 1 7 (-107688636678230) false).map Grid.toRows)
private def box27686_28_gram433_left : Option (Grid 12) := box27686_28_gram433_leftRows.map Grid.ofRows
private theorem box27686_28_gram433_left_eq : splitChild? row27686Orientation.signs box27686_28_gram433_run0 0 0 1 7 (-107688636678230) false = box27686_28_gram433_left := by decide +kernel

private def box27686_28_gram433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram433_run0 0 0 1 7 (-107688636678230) true).map Grid.toRows)
private def box27686_28_gram433_right : Option (Grid 12) := box27686_28_gram433_rightRows.map Grid.ofRows
private theorem box27686_28_gram433_right_eq : splitChild? row27686Orientation.signs box27686_28_gram433_run0 0 0 1 7 (-107688636678230) true = box27686_28_gram433_right := by decide +kernel

private def box27686_28_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram433_left.bind (run row27686Orientation.signs 19 0x40a880a7a09487938493a9839873a073807398714031974087a39143a471a371437197317031))).map Grid.toRows)
private def box27686_28_gram434_run0 : Option (Grid 12) := box27686_28_gram434_run0Rows.map Grid.ofRows
private theorem box27686_28_gram434_run0_eq : (box27686_28_gram433_left.bind (run row27686Orientation.signs 19 0x40a880a7a09487938493a9839873a073807398714031974087a39143a471a371437197317031)) = box27686_28_gram434_run0 := by decide +kernel

private theorem box27686_28_gram434_run : box27686_28_gram433_left.bind (run row27686Orientation.signs 19 0x40a880a7a09487938493a9839873a073807398714031974087a39143a471a371437197317031) = box27686_28_gram434_run0 :=
  box27686_28_gram434_run0_eq

def box27686_28_gram434 : Tree 12 := .close 19 0x40a880a7a09487938493a9839873a073807398714031974087a39143a471a371437197317031
private theorem box27686_28_gram434_checked : box27686_28_gram434.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram433_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram434_run (by decide +kernel)

private def box27686_28_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram433_right.bind (run row27686Orientation.signs 30 0x40a884a7a0878793a0838091973191749783807387a191738173a0738793849397839740981087a38073a3419731403187a39143a471a37143717031))).map Grid.toRows)
private def box27686_28_gram435_run0 : Option (Grid 12) := box27686_28_gram435_run0Rows.map Grid.ofRows
private theorem box27686_28_gram435_run0_eq : (box27686_28_gram433_right.bind (run row27686Orientation.signs 30 0x40a884a7a0878793a0838091973191749783807387a191738173a0738793849397839740981087a38073a3419731403187a39143a471a37143717031)) = box27686_28_gram435_run0 := by decide +kernel

private theorem box27686_28_gram435_run : box27686_28_gram433_right.bind (run row27686Orientation.signs 30 0x40a884a7a0878793a0838091973191749783807387a191738173a0738793849397839740981087a38073a3419731403187a39143a471a37143717031) = box27686_28_gram435_run0 :=
  box27686_28_gram435_run0_eq

def box27686_28_gram435 : Tree 12 := .close 30 0x40a884a7a0878793a0838091973191749783807387a191738173a0738793849397839740981087a38073a3419731403187a39143a471a37143717031
private theorem box27686_28_gram435_checked : box27686_28_gram435.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram433_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram435_run (by decide +kernel)

def box27686_28_gram433 : Tree 12 := .split 2 0x91434371 1 7 (-107688636678230) box27686_28_gram434 box27686_28_gram435
private theorem box27686_28_gram433_checked : box27686_28_gram433.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram432_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram433_run box27686_28_gram433_left_eq box27686_28_gram433_right_eq box27686_28_gram434_checked box27686_28_gram435_checked

private def box27686_28_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram432_right.bind (run row27686Orientation.signs 4 0x4031917391434371))).map Grid.toRows)
private def box27686_28_gram436_run0 : Option (Grid 12) := box27686_28_gram436_run0Rows.map Grid.ofRows
private theorem box27686_28_gram436_run0_eq : (box27686_28_gram432_right.bind (run row27686Orientation.signs 4 0x4031917391434371)) = box27686_28_gram436_run0 := by decide +kernel

private theorem box27686_28_gram436_run : box27686_28_gram432_right.bind (run row27686Orientation.signs 4 0x4031917391434371) = box27686_28_gram436_run0 :=
  box27686_28_gram436_run0_eq

private def box27686_28_gram436_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram436_run0 0 0 1 7 (-107688636678230) false).map Grid.toRows)
private def box27686_28_gram436_left : Option (Grid 12) := box27686_28_gram436_leftRows.map Grid.ofRows
private theorem box27686_28_gram436_left_eq : splitChild? row27686Orientation.signs box27686_28_gram436_run0 0 0 1 7 (-107688636678230) false = box27686_28_gram436_left := by decide +kernel

private def box27686_28_gram436_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram436_run0 0 0 1 7 (-107688636678230) true).map Grid.toRows)
private def box27686_28_gram436_right : Option (Grid 12) := box27686_28_gram436_rightRows.map Grid.ofRows
private theorem box27686_28_gram436_right_eq : splitChild? row27686Orientation.signs box27686_28_gram436_run0 0 0 1 7 (-107688636678230) true = box27686_28_gram436_right := by decide +kernel

private def box27686_28_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram436_left.bind (run row27686Orientation.signs 14 0xa094a983a0739871a3414031974087a39143a471a371437197417031))).map Grid.toRows)
private def box27686_28_gram437_run0 : Option (Grid 12) := box27686_28_gram437_run0Rows.map Grid.ofRows
private theorem box27686_28_gram437_run0_eq : (box27686_28_gram436_left.bind (run row27686Orientation.signs 14 0xa094a983a0739871a3414031974087a39143a471a371437197417031)) = box27686_28_gram437_run0 := by decide +kernel

private theorem box27686_28_gram437_run : box27686_28_gram436_left.bind (run row27686Orientation.signs 14 0xa094a983a0739871a3414031974087a39143a471a371437197417031) = box27686_28_gram437_run0 :=
  box27686_28_gram437_run0_eq

def box27686_28_gram437 : Tree 12 := .close 14 0xa094a983a0739871a3414031974087a39143a471a371437197417031
private theorem box27686_28_gram437_checked : box27686_28_gram437.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram436_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram437_run (by decide +kernel)

private def box27686_28_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram436_right.bind (run row27686Orientation.signs 29 0xa094a084a983a07380738091a341a49084a791a4a09487a387938493a98398739871a3414031a940974087a3a0739143a471a371437197417031))).map Grid.toRows)
private def box27686_28_gram438_run0 : Option (Grid 12) := box27686_28_gram438_run0Rows.map Grid.ofRows
private theorem box27686_28_gram438_run0_eq : (box27686_28_gram436_right.bind (run row27686Orientation.signs 29 0xa094a084a983a07380738091a341a49084a791a4a09487a387938493a98398739871a3414031a940974087a3a0739143a471a371437197417031)) = box27686_28_gram438_run0 := by decide +kernel

private theorem box27686_28_gram438_run : box27686_28_gram436_right.bind (run row27686Orientation.signs 29 0xa094a084a983a07380738091a341a49084a791a4a09487a387938493a98398739871a3414031a940974087a3a0739143a471a371437197417031) = box27686_28_gram438_run0 :=
  box27686_28_gram438_run0_eq

def box27686_28_gram438 : Tree 12 := .close 29 0xa094a084a983a07380738091a341a49084a791a4a09487a387938493a98398739871a3414031a940974087a3a0739143a471a371437197417031
private theorem box27686_28_gram438_checked : box27686_28_gram438.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram436_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram438_run (by decide +kernel)

def box27686_28_gram436 : Tree 12 := .split 4 0x4031917391434371 1 7 (-107688636678230) box27686_28_gram437 box27686_28_gram438
private theorem box27686_28_gram436_checked : box27686_28_gram436.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram432_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram436_run box27686_28_gram436_left_eq box27686_28_gram436_right_eq box27686_28_gram437_checked box27686_28_gram438_checked

def box27686_28_gram432 : Tree 12 := .split 4 0x437575a154a1a941 3 7 (9193845359897) box27686_28_gram433 box27686_28_gram436
private theorem box27686_28_gram432_checked : box27686_28_gram432.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram430_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram432_run box27686_28_gram432_left_eq box27686_28_gram432_right_eq box27686_28_gram433_checked box27686_28_gram436_checked

def box27686_28_gram430 : Tree 12 := .split 2 0xa4717031 1 10 (96415740332583) box27686_28_gram431 box27686_28_gram432
private theorem box27686_28_gram430_checked : box27686_28_gram430.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram429_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram430_run box27686_28_gram430_left_eq box27686_28_gram430_right_eq box27686_28_gram431_checked box27686_28_gram432_checked

private def box27686_28_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram429_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_28_gram439_run0 : Option (Grid 12) := box27686_28_gram439_run0Rows.map Grid.ofRows
private theorem box27686_28_gram439_run0_eq : (box27686_28_gram429_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_28_gram439_run0 := by decide +kernel

private theorem box27686_28_gram439_run : box27686_28_gram429_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_28_gram439_run0 :=
  box27686_28_gram439_run0_eq

private def box27686_28_gram439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram439_run0 0 0 1 10 (96415740332583) false).map Grid.toRows)
private def box27686_28_gram439_left : Option (Grid 12) := box27686_28_gram439_leftRows.map Grid.ofRows
private theorem box27686_28_gram439_left_eq : splitChild? row27686Orientation.signs box27686_28_gram439_run0 0 0 1 10 (96415740332583) false = box27686_28_gram439_left := by decide +kernel

private def box27686_28_gram439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram439_run0 0 0 1 10 (96415740332583) true).map Grid.toRows)
private def box27686_28_gram439_right : Option (Grid 12) := box27686_28_gram439_rightRows.map Grid.ofRows
private theorem box27686_28_gram439_right_eq : splitChild? row27686Orientation.signs box27686_28_gram439_run0 0 0 1 10 (96415740332583) true = box27686_28_gram439_right := by decide +kernel

private def box27686_28_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram439_left.bind (run row27686Orientation.signs 19 0x91749783817387a198408173807387a18471983084a78173807387a1817387a187a3a471a371))).map Grid.toRows)
private def box27686_28_gram440_run0 : Option (Grid 12) := box27686_28_gram440_run0Rows.map Grid.ofRows
private theorem box27686_28_gram440_run0_eq : (box27686_28_gram439_left.bind (run row27686Orientation.signs 19 0x91749783817387a198408173807387a18471983084a78173807387a1817387a187a3a471a371)) = box27686_28_gram440_run0 := by decide +kernel

private theorem box27686_28_gram440_run : box27686_28_gram439_left.bind (run row27686Orientation.signs 19 0x91749783817387a198408173807387a18471983084a78173807387a1817387a187a3a471a371) = box27686_28_gram440_run0 :=
  box27686_28_gram440_run0_eq

private def box27686_28_gram440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram440_run0 0 0 3 7 (9193845359897) false).map Grid.toRows)
private def box27686_28_gram440_left : Option (Grid 12) := box27686_28_gram440_leftRows.map Grid.ofRows
private theorem box27686_28_gram440_left_eq : splitChild? row27686Orientation.signs box27686_28_gram440_run0 0 0 3 7 (9193845359897) false = box27686_28_gram440_left := by decide +kernel

private def box27686_28_gram440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram440_run0 0 0 3 7 (9193845359897) true).map Grid.toRows)
private def box27686_28_gram440_right : Option (Grid 12) := box27686_28_gram440_rightRows.map Grid.ofRows
private theorem box27686_28_gram440_right_eq : splitChild? row27686Orientation.signs box27686_28_gram440_run0 0 0 3 7 (9193845359897) true = box27686_28_gram440_right := by decide +kernel

private def box27686_28_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram440_left.bind (run row27686Orientation.signs 19 0x93a8a398987387a1a981a971a371973171949174819397839873917387a19731917497838173))).map Grid.toRows)
private def box27686_28_gram441_run0 : Option (Grid 12) := box27686_28_gram441_run0Rows.map Grid.ofRows
private theorem box27686_28_gram441_run0_eq : (box27686_28_gram440_left.bind (run row27686Orientation.signs 19 0x93a8a398987387a1a981a971a371973171949174819397839873917387a19731917497838173)) = box27686_28_gram441_run0 := by decide +kernel

private theorem box27686_28_gram441_run : box27686_28_gram440_left.bind (run row27686Orientation.signs 19 0x93a8a398987387a1a981a971a371973171949174819397839873917387a19731917497838173) = box27686_28_gram441_run0 :=
  box27686_28_gram441_run0_eq

def box27686_28_gram441 : Tree 12 := .close 19 0x93a8a398987387a1a981a971a371973171949174819397839873917387a19731917497838173
private theorem box27686_28_gram441_checked : box27686_28_gram441.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram440_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram441_run (by decide +kernel)

private def box27686_28_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram440_right.bind (run row27686Orientation.signs 17 0x81a771948793819397839873917387a1973171949174819397839873917387a19731))).map Grid.toRows)
private def box27686_28_gram442_run0 : Option (Grid 12) := box27686_28_gram442_run0Rows.map Grid.ofRows
private theorem box27686_28_gram442_run0_eq : (box27686_28_gram440_right.bind (run row27686Orientation.signs 17 0x81a771948793819397839873917387a1973171949174819397839873917387a19731)) = box27686_28_gram442_run0 := by decide +kernel

private theorem box27686_28_gram442_run : box27686_28_gram440_right.bind (run row27686Orientation.signs 17 0x81a771948793819397839873917387a1973171949174819397839873917387a19731) = box27686_28_gram442_run0 :=
  box27686_28_gram442_run0_eq

def box27686_28_gram442 : Tree 12 := .close 17 0x81a771948793819397839873917387a1973171949174819397839873917387a19731
private theorem box27686_28_gram442_checked : box27686_28_gram442.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram440_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram442_run (by decide +kernel)

def box27686_28_gram440 : Tree 12 := .split 19 0x91749783817387a198408173807387a18471983084a78173807387a1817387a187a3a471a371 3 7 (9193845359897) box27686_28_gram441 box27686_28_gram442
private theorem box27686_28_gram440_checked : box27686_28_gram440.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram439_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram440_run box27686_28_gram440_left_eq box27686_28_gram440_right_eq box27686_28_gram441_checked box27686_28_gram442_checked

private def box27686_28_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram439_right.bind (run row27686Orientation.signs 3 0x43a7a471a371))).map Grid.toRows)
private def box27686_28_gram443_run0 : Option (Grid 12) := box27686_28_gram443_run0Rows.map Grid.ofRows
private theorem box27686_28_gram443_run0_eq : (box27686_28_gram439_right.bind (run row27686Orientation.signs 3 0x43a7a471a371)) = box27686_28_gram443_run0 := by decide +kernel

private theorem box27686_28_gram443_run : box27686_28_gram439_right.bind (run row27686Orientation.signs 3 0x43a7a471a371) = box27686_28_gram443_run0 :=
  box27686_28_gram443_run0_eq

private def box27686_28_gram443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram443_run0 0 0 3 7 (9193845359897) false).map Grid.toRows)
private def box27686_28_gram443_left : Option (Grid 12) := box27686_28_gram443_leftRows.map Grid.ofRows
private theorem box27686_28_gram443_left_eq : splitChild? row27686Orientation.signs box27686_28_gram443_run0 0 0 3 7 (9193845359897) false = box27686_28_gram443_left := by decide +kernel

private def box27686_28_gram443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram443_run0 0 0 3 7 (9193845359897) true).map Grid.toRows)
private def box27686_28_gram443_right : Option (Grid 12) := box27686_28_gram443_rightRows.map Grid.ofRows
private theorem box27686_28_gram443_right_eq : splitChild? row27686Orientation.signs box27686_28_gram443_run0 0 0 3 7 (9193845359897) true = box27686_28_gram443_right := by decide +kernel

private def box27686_28_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram443_left.bind (run row27686Orientation.signs 2 0x92303270))).map Grid.toRows)
private def box27686_28_gram444_run0 : Option (Grid 12) := box27686_28_gram444_run0Rows.map Grid.ofRows
private theorem box27686_28_gram444_run0_eq : (box27686_28_gram443_left.bind (run row27686Orientation.signs 2 0x92303270)) = box27686_28_gram444_run0 := by decide +kernel

private theorem box27686_28_gram444_run : box27686_28_gram443_left.bind (run row27686Orientation.signs 2 0x92303270) = box27686_28_gram444_run0 :=
  box27686_28_gram444_run0_eq

private def box27686_28_gram444_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram444_run0 0 0 1 7 (-85142843986939) false).map Grid.toRows)
private def box27686_28_gram444_left : Option (Grid 12) := box27686_28_gram444_leftRows.map Grid.ofRows
private theorem box27686_28_gram444_left_eq : splitChild? row27686Orientation.signs box27686_28_gram444_run0 0 0 1 7 (-85142843986939) false = box27686_28_gram444_left := by decide +kernel

private def box27686_28_gram444_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram444_run0 0 0 1 7 (-85142843986939) true).map Grid.toRows)
private def box27686_28_gram444_right : Option (Grid 12) := box27686_28_gram444_rightRows.map Grid.ofRows
private theorem box27686_28_gram444_right_eq : splitChild? row27686Orientation.signs box27686_28_gram444_run0 0 0 1 7 (-85142843986939) true = box27686_28_gram444_right := by decide +kernel

private def box27686_28_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram444_left.bind (run row27686Orientation.signs 32 0x21b6b175b573b273b7536152b732b398b19852b6b265b184917497839873b573b27387a1b78187419731b398b198b7949174b19397839873817387a187419731b398917497839873817387a1847187419731817387a18471874191749783817387a184718741849381738741984084938471981087a3847352738173217380735371a341327087a3914375a1a471a37143717031))).map Grid.toRows)
private def box27686_28_gram445_run0 : Option (Grid 12) := box27686_28_gram445_run0Rows.map Grid.ofRows
private theorem box27686_28_gram445_run0_eq : (box27686_28_gram444_left.bind (run row27686Orientation.signs 32 0x21b6b175b573b273b7536152b732b398b19852b6b265b184917497839873b573b27387a1b78187419731b398b198b7949174b19397839873817387a187419731b398917497839873817387a1847187419731817387a18471874191749783817387a184718741849381738741984084938471981087a3847352738173217380735371a341327087a3914375a1a471a37143717031)) = box27686_28_gram445_run0 := by decide +kernel

private def box27686_28_gram445_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram445_run0.bind (run row27686Orientation.signs 32 0x21b6b175b573b273b7536152b732b398b19852b6b265b184917497839873b573b27387a1b78187419731b398b198b7949174b19397839873817387a187419731b398917497839873817387a18471874197318173))).map Grid.toRows)
private def box27686_28_gram445_run32 : Option (Grid 12) := box27686_28_gram445_run32Rows.map Grid.ofRows
private theorem box27686_28_gram445_run32_eq : (box27686_28_gram445_run0.bind (run row27686Orientation.signs 32 0x21b6b175b573b273b7536152b732b398b19852b6b265b184917497839873b573b27387a1b78187419731b398b198b7949174b19397839873817387a187419731b398917497839873817387a18471874197318173)) = box27686_28_gram445_run32 := by decide +kernel

private def box27686_28_gram445_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram445_run32.bind (run row27686Orientation.signs 10 0x21b6b175b573b273b7536152b732b398b19852b6))).map Grid.toRows)
private def box27686_28_gram445_run64 : Option (Grid 12) := box27686_28_gram445_run64Rows.map Grid.ofRows
private theorem box27686_28_gram445_run64_eq : (box27686_28_gram445_run32.bind (run row27686Orientation.signs 10 0x21b6b175b573b273b7536152b732b398b19852b6)) = box27686_28_gram445_run64 := by decide +kernel

private theorem box27686_28_gram445_run : box27686_28_gram444_left.bind (run row27686Orientation.signs 74 0x21b6b175b573b273b7536152b732b398b19852b6b265b184917497839873b573b27387a1b78187419731b398b198b7949174b19397839873817387a187419731b398917497839873817387a1847187419731817387a18471874191749783817387a184718741849381738741984084938471981087a3847352738173217380735371a341327087a3914375a1a471a37143717031) = box27686_28_gram445_run64 :=
  run_from_eq row27686Orientation.signs 32 42 0x21b6b175b573b273b7536152b732b398b19852b6b265b184917497839873b573b27387a1b78187419731b398b198b7949174b19397839873817387a187419731b398917497839873817387a1847187419731817387a18471874191749783817387a184718741849381738741984084938471981087a3847352738173217380735371a341327087a3914375a1a471a37143717031 box27686_28_gram445_run0_eq (run_from_eq row27686Orientation.signs 32 10 0x21b6b175b573b273b7536152b732b398b19852b6b265b184917497839873b573b27387a1b78187419731b398b198b7949174b19397839873817387a187419731b398917497839873817387a18471874197318173 box27686_28_gram445_run32_eq (box27686_28_gram445_run64_eq))

def box27686_28_gram445 : Tree 12 := .close 74 0x21b6b175b573b273b7536152b732b398b19852b6b265b184917497839873b573b27387a1b78187419731b398b198b7949174b19397839873817387a187419731b398917497839873817387a1847187419731817387a18471874191749783817387a184718741849381738741984084938471981087a3847352738173217380735371a341327087a3914375a1a471a37143717031
private theorem box27686_28_gram445_checked : box27686_28_gram445.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram444_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram445_run (by decide +kernel)

private def box27686_28_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram444_right.bind (run row27686Orientation.signs 25 0x87418173874181738741849398408493847198408473817321738073637253714031327087a375a18471a371637143717031))).map Grid.toRows)
private def box27686_28_gram446_run0 : Option (Grid 12) := box27686_28_gram446_run0Rows.map Grid.ofRows
private theorem box27686_28_gram446_run0_eq : (box27686_28_gram444_right.bind (run row27686Orientation.signs 25 0x87418173874181738741849398408493847198408473817321738073637253714031327087a375a18471a371637143717031)) = box27686_28_gram446_run0 := by decide +kernel

private theorem box27686_28_gram446_run : box27686_28_gram444_right.bind (run row27686Orientation.signs 25 0x87418173874181738741849398408493847198408473817321738073637253714031327087a375a18471a371637143717031) = box27686_28_gram446_run0 :=
  box27686_28_gram446_run0_eq

private def box27686_28_gram446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram446_run0 0 0 1 10 (107688636678228) false).map Grid.toRows)
private def box27686_28_gram446_left : Option (Grid 12) := box27686_28_gram446_leftRows.map Grid.ofRows
private theorem box27686_28_gram446_left_eq : splitChild? row27686Orientation.signs box27686_28_gram446_run0 0 0 1 10 (107688636678228) false = box27686_28_gram446_left := by decide +kernel

private def box27686_28_gram446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram446_run0 0 0 1 10 (107688636678228) true).map Grid.toRows)
private def box27686_28_gram446_right : Option (Grid 12) := box27686_28_gram446_rightRows.map Grid.ofRows
private theorem box27686_28_gram446_right_eq : splitChild? row27686Orientation.signs box27686_28_gram446_run0 0 0 1 10 (107688636678228) true = box27686_28_gram446_right := by decide +kernel

private def box27686_28_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram446_left.bind (run row27686Orientation.signs 32 0xa691a9819681a9719671a65197318621981086b961a996b861a5a685a97491749783987385738273917381738073a653635287a18091a4819671857187419731862163209174a983978382735273817376536152605287a153718741984052738173507387a175a184a1a471a371))).map Grid.toRows)
private def box27686_28_gram447_run0 : Option (Grid 12) := box27686_28_gram447_run0Rows.map Grid.ofRows
private theorem box27686_28_gram447_run0_eq : (box27686_28_gram446_left.bind (run row27686Orientation.signs 32 0xa691a9819681a9719671a65197318621981086b961a996b861a5a685a97491749783987385738273917381738073a653635287a18091a4819671857187419731862163209174a983978382735273817376536152605287a153718741984052738173507387a175a184a1a471a371)) = box27686_28_gram447_run0 := by decide +kernel

private def box27686_28_gram447_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram447_run0.bind (run row27686Orientation.signs 23 0xa691a9819681a9719671a65197318621981086b961a996b861a5a685a97491749783987385738273917381738073))).map Grid.toRows)
private def box27686_28_gram447_run32 : Option (Grid 12) := box27686_28_gram447_run32Rows.map Grid.ofRows
private theorem box27686_28_gram447_run32_eq : (box27686_28_gram447_run0.bind (run row27686Orientation.signs 23 0xa691a9819681a9719671a65197318621981086b961a996b861a5a685a97491749783987385738273917381738073)) = box27686_28_gram447_run32 := by decide +kernel

private theorem box27686_28_gram447_run : box27686_28_gram446_left.bind (run row27686Orientation.signs 55 0xa691a9819681a9719671a65197318621981086b961a996b861a5a685a97491749783987385738273917381738073a653635287a18091a4819671857187419731862163209174a983978382735273817376536152605287a153718741984052738173507387a175a184a1a471a371) = box27686_28_gram447_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0xa691a9819681a9719671a65197318621981086b961a996b861a5a685a97491749783987385738273917381738073a653635287a18091a4819671857187419731862163209174a983978382735273817376536152605287a153718741984052738173507387a175a184a1a471a371 box27686_28_gram447_run0_eq (box27686_28_gram447_run32_eq)

def box27686_28_gram447 : Tree 12 := .close 55 0xa691a9819681a9719671a65197318621981086b961a996b861a5a685a97491749783987385738273917381738073a653635287a18091a4819671857187419731862163209174a983978382735273817376536152605287a153718741984052738173507387a175a184a1a471a371
private theorem box27686_28_gram447_checked : box27686_28_gram447.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram446_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram447_run (by decide +kernel)

private def box27686_28_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram446_right.bind (run row27686Orientation.signs 32 0x98b696a586a5a6859574a69397838573956287a18741984086b996b88173807387a1809196718471874197318621984086b996b89174978382738173807387a1809196718471874197318621984086b996b891749783827391738173807387a1809196718471874197318621984091749783827391738173807387a1809184718741a940917492a390a397839173817387a1847187419783817387a184718741817387a184a18741a94061a590a38173a6537653635287a184a18741a9406320a983a27352738173a0736052547153718741a34187a352738173507387a175a1a471a371))).map Grid.toRows)
private def box27686_28_gram448_run0 : Option (Grid 12) := box27686_28_gram448_run0Rows.map Grid.ofRows
private theorem box27686_28_gram448_run0_eq : (box27686_28_gram446_right.bind (run row27686Orientation.signs 32 0x98b696a586a5a6859574a69397838573956287a18741984086b996b88173807387a1809196718471874197318621984086b996b89174978382738173807387a1809196718471874197318621984086b996b891749783827391738173807387a1809196718471874197318621984091749783827391738173807387a1809184718741a940917492a390a397839173817387a1847187419783817387a184718741817387a184a18741a94061a590a38173a6537653635287a184a18741a9406320a983a27352738173a0736052547153718741a34187a352738173507387a175a1a471a371)) = box27686_28_gram448_run0 := by decide +kernel

private def box27686_28_gram448_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram448_run0.bind (run row27686Orientation.signs 32 0x98b696a586a5a6859574a69397838573956287a18741984086b996b88173807387a1809196718471874197318621984086b996b89174978382738173807387a1809196718471874197318621984086b996b891749783827391738173807387a1809196718471874197318621984091749783827391738173807387a1809184718741a940917492a390a397839173817387a1847187419783817387a184718741817387a1))).map Grid.toRows)
private def box27686_28_gram448_run32 : Option (Grid 12) := box27686_28_gram448_run32Rows.map Grid.ofRows
private theorem box27686_28_gram448_run32_eq : (box27686_28_gram448_run0.bind (run row27686Orientation.signs 32 0x98b696a586a5a6859574a69397838573956287a18741984086b996b88173807387a1809196718471874197318621984086b996b89174978382738173807387a1809196718471874197318621984086b996b891749783827391738173807387a1809196718471874197318621984091749783827391738173807387a1809184718741a940917492a390a397839173817387a1847187419783817387a184718741817387a1)) = box27686_28_gram448_run32 := by decide +kernel

private def box27686_28_gram448_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram448_run32.bind (run row27686Orientation.signs 32 0x98b696a586a5a6859574a69397838573956287a18741984086b996b88173807387a1809196718471874197318621984086b996b89174978382738173807387a1809196718471874197318621984086b996b891749783827391738173807387a180919671))).map Grid.toRows)
private def box27686_28_gram448_run64 : Option (Grid 12) := box27686_28_gram448_run64Rows.map Grid.ofRows
private theorem box27686_28_gram448_run64_eq : (box27686_28_gram448_run32.bind (run row27686Orientation.signs 32 0x98b696a586a5a6859574a69397838573956287a18741984086b996b88173807387a1809196718471874197318621984086b996b89174978382738173807387a1809196718471874197318621984086b996b891749783827391738173807387a180919671)) = box27686_28_gram448_run64 := by decide +kernel

private def box27686_28_gram448_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram448_run64.bind (run row27686Orientation.signs 18 0x98b696a586a5a6859574a69397838573956287a18741984086b996b88173807387a18091))).map Grid.toRows)
private def box27686_28_gram448_run96 : Option (Grid 12) := box27686_28_gram448_run96Rows.map Grid.ofRows
private theorem box27686_28_gram448_run96_eq : (box27686_28_gram448_run64.bind (run row27686Orientation.signs 18 0x98b696a586a5a6859574a69397838573956287a18741984086b996b88173807387a18091)) = box27686_28_gram448_run96 := by decide +kernel

private theorem box27686_28_gram448_run : box27686_28_gram446_right.bind (run row27686Orientation.signs 114 0x98b696a586a5a6859574a69397838573956287a18741984086b996b88173807387a1809196718471874197318621984086b996b89174978382738173807387a1809196718471874197318621984086b996b891749783827391738173807387a1809196718471874197318621984091749783827391738173807387a1809184718741a940917492a390a397839173817387a1847187419783817387a184718741817387a184a18741a94061a590a38173a6537653635287a184a18741a9406320a983a27352738173a0736052547153718741a34187a352738173507387a175a1a471a371) = box27686_28_gram448_run96 :=
  run_from_eq row27686Orientation.signs 32 82 0x98b696a586a5a6859574a69397838573956287a18741984086b996b88173807387a1809196718471874197318621984086b996b89174978382738173807387a1809196718471874197318621984086b996b891749783827391738173807387a1809196718471874197318621984091749783827391738173807387a1809184718741a940917492a390a397839173817387a1847187419783817387a184718741817387a184a18741a94061a590a38173a6537653635287a184a18741a9406320a983a27352738173a0736052547153718741a34187a352738173507387a175a1a471a371 box27686_28_gram448_run0_eq (run_from_eq row27686Orientation.signs 32 50 0x98b696a586a5a6859574a69397838573956287a18741984086b996b88173807387a1809196718471874197318621984086b996b89174978382738173807387a1809196718471874197318621984086b996b891749783827391738173807387a1809196718471874197318621984091749783827391738173807387a1809184718741a940917492a390a397839173817387a1847187419783817387a184718741817387a1 box27686_28_gram448_run32_eq (run_from_eq row27686Orientation.signs 32 18 0x98b696a586a5a6859574a69397838573956287a18741984086b996b88173807387a1809196718471874197318621984086b996b89174978382738173807387a1809196718471874197318621984086b996b891749783827391738173807387a180919671 box27686_28_gram448_run64_eq (box27686_28_gram448_run96_eq)))

def box27686_28_gram448 : Tree 12 := .close 114 0x98b696a586a5a6859574a69397838573956287a18741984086b996b88173807387a1809196718471874197318621984086b996b89174978382738173807387a1809196718471874197318621984086b996b891749783827391738173807387a1809196718471874197318621984091749783827391738173807387a1809184718741a940917492a390a397839173817387a1847187419783817387a184718741817387a184a18741a94061a590a38173a6537653635287a184a18741a9406320a983a27352738173a0736052547153718741a34187a352738173507387a175a1a471a371
private theorem box27686_28_gram448_checked : box27686_28_gram448.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram446_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram448_run (by decide +kernel)

def box27686_28_gram446 : Tree 12 := .split 25 0x87418173874181738741849398408493847198408473817321738073637253714031327087a375a18471a371637143717031 1 10 (107688636678228) box27686_28_gram447 box27686_28_gram448
private theorem box27686_28_gram446_checked : box27686_28_gram446.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram444_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram446_run box27686_28_gram446_left_eq box27686_28_gram446_right_eq box27686_28_gram447_checked box27686_28_gram448_checked

def box27686_28_gram444 : Tree 12 := .split 2 0x92303270 1 7 (-85142843986939) box27686_28_gram445 box27686_28_gram446
private theorem box27686_28_gram444_checked : box27686_28_gram444.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram443_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram444_run box27686_28_gram444_left_eq box27686_28_gram444_right_eq box27686_28_gram445_checked box27686_28_gram446_checked

private def box27686_28_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram443_right.bind (run row27686Orientation.signs 2 0x92303270))).map Grid.toRows)
private def box27686_28_gram449_run0 : Option (Grid 12) := box27686_28_gram449_run0Rows.map Grid.ofRows
private theorem box27686_28_gram449_run0_eq : (box27686_28_gram443_right.bind (run row27686Orientation.signs 2 0x92303270)) = box27686_28_gram449_run0 := by decide +kernel

private theorem box27686_28_gram449_run : box27686_28_gram443_right.bind (run row27686Orientation.signs 2 0x92303270) = box27686_28_gram449_run0 :=
  box27686_28_gram449_run0_eq

private def box27686_28_gram449_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram449_run0 0 0 1 7 (-85142843986939) false).map Grid.toRows)
private def box27686_28_gram449_left : Option (Grid 12) := box27686_28_gram449_leftRows.map Grid.ofRows
private theorem box27686_28_gram449_left_eq : splitChild? row27686Orientation.signs box27686_28_gram449_run0 0 0 1 7 (-85142843986939) false = box27686_28_gram449_left := by decide +kernel

private def box27686_28_gram449_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram449_run0 0 0 1 7 (-85142843986939) true).map Grid.toRows)
private def box27686_28_gram449_right : Option (Grid 12) := box27686_28_gram449_rightRows.map Grid.ofRows
private theorem box27686_28_gram449_right_eq : splitChild? row27686Orientation.signs box27686_28_gram449_run0 0 0 1 7 (-85142843986939) true = box27686_28_gram449_right := by decide +kernel

private def box27686_28_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram449_left.bind (run row27686Orientation.signs 32 0x93a8a3878793a983987387a1a9719731a387917497839173817387a19783817387a1874181738741849381939873847197409140981087a384738073a3419731403187a39143a471a37143717031))).map Grid.toRows)
private def box27686_28_gram450_run0 : Option (Grid 12) := box27686_28_gram450_run0Rows.map Grid.ofRows
private theorem box27686_28_gram450_run0_eq : (box27686_28_gram449_left.bind (run row27686Orientation.signs 32 0x93a8a3878793a983987387a1a9719731a387917497839173817387a19783817387a1874181738741849381939873847197409140981087a384738073a3419731403187a39143a471a37143717031)) = box27686_28_gram450_run0 := by decide +kernel

private def box27686_28_gram450_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram450_run0.bind (run row27686Orientation.signs 7 0x93a8a3878793a983987387a1a971))).map Grid.toRows)
private def box27686_28_gram450_run32 : Option (Grid 12) := box27686_28_gram450_run32Rows.map Grid.ofRows
private theorem box27686_28_gram450_run32_eq : (box27686_28_gram450_run0.bind (run row27686Orientation.signs 7 0x93a8a3878793a983987387a1a971)) = box27686_28_gram450_run32 := by decide +kernel

private theorem box27686_28_gram450_run : box27686_28_gram449_left.bind (run row27686Orientation.signs 39 0x93a8a3878793a983987387a1a9719731a387917497839173817387a19783817387a1874181738741849381939873847197409140981087a384738073a3419731403187a39143a471a37143717031) = box27686_28_gram450_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x93a8a3878793a983987387a1a9719731a387917497839173817387a19783817387a1874181738741849381939873847197409140981087a384738073a3419731403187a39143a471a37143717031 box27686_28_gram450_run0_eq (box27686_28_gram450_run32_eq)

def box27686_28_gram450 : Tree 12 := .close 39 0x93a8a3878793a983987387a1a9719731a387917497839173817387a19783817387a1874181738741849381939873847197409140981087a384738073a3419731403187a39143a471a37143717031
private theorem box27686_28_gram450_checked : box27686_28_gram450.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram449_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram450_run (by decide +kernel)

private def box27686_28_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram449_right.bind (run row27686Orientation.signs 32 0x9174b193978391738173807387a18091847187419031b398917497839173817387a184718741984097838173807387a184718741817387a184718741817387a18741817387a18741817387a18741817387a187418493817387419840849381738471981087a38473217380735371a3414031327087a3914375a1a471a37143717031))).map Grid.toRows)
private def box27686_28_gram451_run0 : Option (Grid 12) := box27686_28_gram451_run0Rows.map Grid.ofRows
private theorem box27686_28_gram451_run0_eq : (box27686_28_gram449_right.bind (run row27686Orientation.signs 32 0x9174b193978391738173807387a18091847187419031b398917497839173817387a184718741984097838173807387a184718741817387a184718741817387a18741817387a18741817387a18741817387a187418493817387419840849381738471981087a38473217380735371a3414031327087a3914375a1a471a37143717031)) = box27686_28_gram451_run0 := by decide +kernel

private def box27686_28_gram451_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram451_run0.bind (run row27686Orientation.signs 32 0x9174b193978391738173807387a18091847187419031b398917497839173817387a184718741984097838173807387a184718741817387a184718741817387a18741))).map Grid.toRows)
private def box27686_28_gram451_run32 : Option (Grid 12) := box27686_28_gram451_run32Rows.map Grid.ofRows
private theorem box27686_28_gram451_run32_eq : (box27686_28_gram451_run0.bind (run row27686Orientation.signs 32 0x9174b193978391738173807387a18091847187419031b398917497839173817387a184718741984097838173807387a184718741817387a184718741817387a18741)) = box27686_28_gram451_run32 := by decide +kernel

private def box27686_28_gram451_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram451_run32.bind (run row27686Orientation.signs 1 0x9174))).map Grid.toRows)
private def box27686_28_gram451_run64 : Option (Grid 12) := box27686_28_gram451_run64Rows.map Grid.ofRows
private theorem box27686_28_gram451_run64_eq : (box27686_28_gram451_run32.bind (run row27686Orientation.signs 1 0x9174)) = box27686_28_gram451_run64 := by decide +kernel

private theorem box27686_28_gram451_run : box27686_28_gram449_right.bind (run row27686Orientation.signs 65 0x9174b193978391738173807387a18091847187419031b398917497839173817387a184718741984097838173807387a184718741817387a184718741817387a18741817387a18741817387a18741817387a187418493817387419840849381738471981087a38473217380735371a3414031327087a3914375a1a471a37143717031) = box27686_28_gram451_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x9174b193978391738173807387a18091847187419031b398917497839173817387a184718741984097838173807387a184718741817387a184718741817387a18741817387a18741817387a18741817387a187418493817387419840849381738471981087a38473217380735371a3414031327087a3914375a1a471a37143717031 box27686_28_gram451_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x9174b193978391738173807387a18091847187419031b398917497839173817387a184718741984097838173807387a184718741817387a184718741817387a18741 box27686_28_gram451_run32_eq (box27686_28_gram451_run64_eq))

private def box27686_28_gram451_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram451_run64 0 0 1 10 (107688636678228) false).map Grid.toRows)
private def box27686_28_gram451_left : Option (Grid 12) := box27686_28_gram451_leftRows.map Grid.ofRows
private theorem box27686_28_gram451_left_eq : splitChild? row27686Orientation.signs box27686_28_gram451_run64 0 0 1 10 (107688636678228) false = box27686_28_gram451_left := by decide +kernel

private def box27686_28_gram451_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram451_run64 0 0 1 10 (107688636678228) true).map Grid.toRows)
private def box27686_28_gram451_right : Option (Grid 12) := box27686_28_gram451_rightRows.map Grid.ofRows
private theorem box27686_28_gram451_right_eq : splitChild? row27686Orientation.signs box27686_28_gram451_run64 0 0 1 10 (107688636678228) true = box27686_28_gram451_right := by decide +kernel

private def box27686_28_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram451_left.bind (run row27686Orientation.signs 32 0x52b6b2848493b573b2738273527387a187914391b781b48142818471874197318190918032709810b398b1987094b1849174b7939783987382738173807387a19731))).map Grid.toRows)
private def box27686_28_gram452_run0 : Option (Grid 12) := box27686_28_gram452_run0Rows.map Grid.ofRows
private theorem box27686_28_gram452_run0_eq : (box27686_28_gram451_left.bind (run row27686Orientation.signs 32 0x52b6b2848493b573b2738273527387a187914391b781b48142818471874197318190918032709810b398b1987094b1849174b7939783987382738173807387a19731)) = box27686_28_gram452_run0 := by decide +kernel

private def box27686_28_gram452_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram452_run0.bind (run row27686Orientation.signs 1 0x52b6))).map Grid.toRows)
private def box27686_28_gram452_run32 : Option (Grid 12) := box27686_28_gram452_run32Rows.map Grid.ofRows
private theorem box27686_28_gram452_run32_eq : (box27686_28_gram452_run0.bind (run row27686Orientation.signs 1 0x52b6)) = box27686_28_gram452_run32 := by decide +kernel

private theorem box27686_28_gram452_run : box27686_28_gram451_left.bind (run row27686Orientation.signs 33 0x52b6b2848493b573b2738273527387a187914391b781b48142818471874197318190918032709810b398b1987094b1849174b7939783987382738173807387a19731) = box27686_28_gram452_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x52b6b2848493b573b2738273527387a187914391b781b48142818471874197318190918032709810b398b1987094b1849174b7939783987382738173807387a19731 box27686_28_gram452_run0_eq (box27686_28_gram452_run32_eq)

def box27686_28_gram452 : Tree 12 := .close 33 0x52b6b2848493b573b2738273527387a187914391b781b48142818471874197318190918032709810b398b1987094b1849174b7939783987382738173807387a19731
private theorem box27686_28_gram452_checked : box27686_28_gram452.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram451_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram452_run (by decide +kernel)

private def box27686_28_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram451_right.bind (run row27686Orientation.signs 32 0x21b661a5a695a67576b3b273b753a653b792b182b562b162b352635261529571973192a096b8b598b39852b6b265917492a3978395738573b2738273917387a1a091b78187418621a94098406320b598b398b198b78595749174a9839783b57395738573a2738273527391738173a07380736152605287a18091b78185718471547153718741a34190319840b398b198b794917497835273917381738073507387a175a18091a4718471874190319840))).map Grid.toRows)
private def box27686_28_gram453_run0 : Option (Grid 12) := box27686_28_gram453_run0Rows.map Grid.ofRows
private theorem box27686_28_gram453_run0_eq : (box27686_28_gram451_right.bind (run row27686Orientation.signs 32 0x21b661a5a695a67576b3b273b753a653b792b182b562b162b352635261529571973192a096b8b598b39852b6b265917492a3978395738573b2738273917387a1a091b78187418621a94098406320b598b398b198b78595749174a9839783b57395738573a2738273527391738173a07380736152605287a18091b78185718471547153718741a34190319840b398b198b794917497835273917381738073507387a175a18091a4718471874190319840)) = box27686_28_gram453_run0 := by decide +kernel

private def box27686_28_gram453_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram453_run0.bind (run row27686Orientation.signs 32 0x21b661a5a695a67576b3b273b753a653b792b182b562b162b352635261529571973192a096b8b598b39852b6b265917492a3978395738573b2738273917387a1a091b78187418621a94098406320b598b398b198b78595749174a9839783b57395738573a2738273527391738173a073))).map Grid.toRows)
private def box27686_28_gram453_run32 : Option (Grid 12) := box27686_28_gram453_run32Rows.map Grid.ofRows
private theorem box27686_28_gram453_run32_eq : (box27686_28_gram453_run0.bind (run row27686Orientation.signs 32 0x21b661a5a695a67576b3b273b753a653b792b182b562b162b352635261529571973192a096b8b598b39852b6b265917492a3978395738573b2738273917387a1a091b78187418621a94098406320b598b398b198b78595749174a9839783b57395738573a2738273527391738173a073)) = box27686_28_gram453_run32 := by decide +kernel

private def box27686_28_gram453_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram453_run32.bind (run row27686Orientation.signs 24 0x21b661a5a695a67576b3b273b753a653b792b182b562b162b352635261529571973192a096b8b598b39852b6b2659174))).map Grid.toRows)
private def box27686_28_gram453_run64 : Option (Grid 12) := box27686_28_gram453_run64Rows.map Grid.ofRows
private theorem box27686_28_gram453_run64_eq : (box27686_28_gram453_run32.bind (run row27686Orientation.signs 24 0x21b661a5a695a67576b3b273b753a653b792b182b562b162b352635261529571973192a096b8b598b39852b6b2659174)) = box27686_28_gram453_run64 := by decide +kernel

private theorem box27686_28_gram453_run : box27686_28_gram451_right.bind (run row27686Orientation.signs 88 0x21b661a5a695a67576b3b273b753a653b792b182b562b162b352635261529571973192a096b8b598b39852b6b265917492a3978395738573b2738273917387a1a091b78187418621a94098406320b598b398b198b78595749174a9839783b57395738573a2738273527391738173a07380736152605287a18091b78185718471547153718741a34190319840b398b198b794917497835273917381738073507387a175a18091a4718471874190319840) = box27686_28_gram453_run64 :=
  run_from_eq row27686Orientation.signs 32 56 0x21b661a5a695a67576b3b273b753a653b792b182b562b162b352635261529571973192a096b8b598b39852b6b265917492a3978395738573b2738273917387a1a091b78187418621a94098406320b598b398b198b78595749174a9839783b57395738573a2738273527391738173a07380736152605287a18091b78185718471547153718741a34190319840b398b198b794917497835273917381738073507387a175a18091a4718471874190319840 box27686_28_gram453_run0_eq (run_from_eq row27686Orientation.signs 32 24 0x21b661a5a695a67576b3b273b753a653b792b182b562b162b352635261529571973192a096b8b598b39852b6b265917492a3978395738573b2738273917387a1a091b78187418621a94098406320b598b398b198b78595749174a9839783b57395738573a2738273527391738173a073 box27686_28_gram453_run32_eq (box27686_28_gram453_run64_eq))

def box27686_28_gram453 : Tree 12 := .close 88 0x21b661a5a695a67576b3b273b753a653b792b182b562b162b352635261529571973192a096b8b598b39852b6b265917492a3978395738573b2738273917387a1a091b78187418621a94098406320b598b398b198b78595749174a9839783b57395738573a2738273527391738173a07380736152605287a18091b78185718471547153718741a34190319840b398b198b794917497835273917381738073507387a175a18091a4718471874190319840
private theorem box27686_28_gram453_checked : box27686_28_gram453.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram451_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram453_run (by decide +kernel)

def box27686_28_gram451 : Tree 12 := .split 65 0x9174b193978391738173807387a18091847187419031b398917497839173817387a184718741984097838173807387a184718741817387a184718741817387a18741817387a18741817387a18741817387a187418493817387419840849381738471981087a38473217380735371a3414031327087a3914375a1a471a37143717031 1 10 (107688636678228) box27686_28_gram452 box27686_28_gram453
private theorem box27686_28_gram451_checked : box27686_28_gram451.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram449_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram451_run box27686_28_gram451_left_eq box27686_28_gram451_right_eq box27686_28_gram452_checked box27686_28_gram453_checked

def box27686_28_gram449 : Tree 12 := .split 2 0x92303270 1 7 (-85142843986939) box27686_28_gram450 box27686_28_gram451
private theorem box27686_28_gram449_checked : box27686_28_gram449.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram443_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram449_run box27686_28_gram449_left_eq box27686_28_gram449_right_eq box27686_28_gram450_checked box27686_28_gram451_checked

def box27686_28_gram443 : Tree 12 := .split 3 0x43a7a471a371 3 7 (9193845359897) box27686_28_gram444 box27686_28_gram449
private theorem box27686_28_gram443_checked : box27686_28_gram443.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram439_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram443_run box27686_28_gram443_left_eq box27686_28_gram443_right_eq box27686_28_gram444_checked box27686_28_gram449_checked

def box27686_28_gram439 : Tree 12 := .split 1 0x7031 1 10 (96415740332583) box27686_28_gram440 box27686_28_gram443
private theorem box27686_28_gram439_checked : box27686_28_gram439.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram429_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram439_run box27686_28_gram439_left_eq box27686_28_gram439_right_eq box27686_28_gram440_checked box27686_28_gram443_checked

def box27686_28_gram429 : Tree 12 := .split 0 0x0 1 7 (-96415740332584) box27686_28_gram430 box27686_28_gram439
theorem box27686_28_gram429_checked : box27686_28_gram429.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram391_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram429_run box27686_28_gram429_left_eq box27686_28_gram429_right_eq box27686_28_gram430_checked box27686_28_gram439_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
