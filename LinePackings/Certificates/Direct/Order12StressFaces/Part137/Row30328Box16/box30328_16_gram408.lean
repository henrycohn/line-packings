module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box16.Bounds

/-! # Gram checks for row 30328 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_16_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram338_right.bind (run row30328Orientation.signs 5 0x72a6a6b7ba7575a665a7))).map Grid.toRows)
private def box30328_16_gram408_run0 : Option (Grid 12) := box30328_16_gram408_run0Rows.map Grid.ofRows
private theorem box30328_16_gram408_run0_eq : (box30328_16_gram338_right.bind (run row30328Orientation.signs 5 0x72a6a6b7ba7575a665a7)) = box30328_16_gram408_run0 := by decide +kernel

private theorem box30328_16_gram408_run : box30328_16_gram338_right.bind (run row30328Orientation.signs 5 0x72a6a6b7ba7575a665a7) = box30328_16_gram408_run0 :=
  box30328_16_gram408_run0_eq

private def box30328_16_gram408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram408_run0 0 0 0 5 (160753824860104) false).map Grid.toRows)
private def box30328_16_gram408_left : Option (Grid 12) := box30328_16_gram408_leftRows.map Grid.ofRows
private theorem box30328_16_gram408_left_eq : splitChild? row30328Orientation.signs box30328_16_gram408_run0 0 0 0 5 (160753824860104) false = box30328_16_gram408_left := by decide +kernel

private def box30328_16_gram408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram408_run0 0 0 0 5 (160753824860104) true).map Grid.toRows)
private def box30328_16_gram408_right : Option (Grid 12) := box30328_16_gram408_rightRows.map Grid.ofRows
private theorem box30328_16_gram408_right_eq : splitChild? row30328Orientation.signs box30328_16_gram408_run0 0 0 0 5 (160753824860104) true = box30328_16_gram408_right := by decide +kernel

private theorem box30328_16_gram409_run : box30328_16_gram408_left.bind (run row30328Orientation.signs 0 0x0) = box30328_16_gram408_left :=
  run_from_zero row30328Orientation.signs 0 box30328_16_gram408_left

private def box30328_16_gram409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram408_left 0 0 0 7 (160753824860104) false).map Grid.toRows)
private def box30328_16_gram409_left : Option (Grid 12) := box30328_16_gram409_leftRows.map Grid.ofRows
private theorem box30328_16_gram409_left_eq : splitChild? row30328Orientation.signs box30328_16_gram408_left 0 0 0 7 (160753824860104) false = box30328_16_gram409_left := by decide +kernel

private def box30328_16_gram409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram408_left 0 0 0 7 (160753824860104) true).map Grid.toRows)
private def box30328_16_gram409_right : Option (Grid 12) := box30328_16_gram409_rightRows.map Grid.ofRows
private theorem box30328_16_gram409_right_eq : splitChild? row30328Orientation.signs box30328_16_gram408_left 0 0 0 7 (160753824860104) true = box30328_16_gram409_right := by decide +kernel

private theorem box30328_16_gram410_run : box30328_16_gram409_left.bind (run row30328Orientation.signs 0 0x0) = box30328_16_gram409_left :=
  run_from_zero row30328Orientation.signs 0 box30328_16_gram409_left

private def box30328_16_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram409_left 0 0 5 7 (-80961316902564) false).map Grid.toRows)
private def box30328_16_gram410_left : Option (Grid 12) := box30328_16_gram410_leftRows.map Grid.ofRows
private theorem box30328_16_gram410_left_eq : splitChild? row30328Orientation.signs box30328_16_gram409_left 0 0 5 7 (-80961316902564) false = box30328_16_gram410_left := by decide +kernel

private def box30328_16_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram409_left 0 0 5 7 (-80961316902564) true).map Grid.toRows)
private def box30328_16_gram410_right : Option (Grid 12) := box30328_16_gram410_rightRows.map Grid.ofRows
private theorem box30328_16_gram410_right_eq : splitChild? row30328Orientation.signs box30328_16_gram409_left 0 0 5 7 (-80961316902564) true = box30328_16_gram410_right := by decide +kernel

private def box30328_16_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram410_left.bind (run row30328Orientation.signs 8 0xb2a680736052a6b765b7b3a787b5ba75))).map Grid.toRows)
private def box30328_16_gram411_run0 : Option (Grid 12) := box30328_16_gram411_run0Rows.map Grid.ofRows
private theorem box30328_16_gram411_run0_eq : (box30328_16_gram410_left.bind (run row30328Orientation.signs 8 0xb2a680736052a6b765b7b3a787b5ba75)) = box30328_16_gram411_run0 := by decide +kernel

private theorem box30328_16_gram411_run : box30328_16_gram410_left.bind (run row30328Orientation.signs 8 0xb2a680736052a6b765b7b3a787b5ba75) = box30328_16_gram411_run0 :=
  box30328_16_gram411_run0_eq

private def box30328_16_gram411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram411_run0 0 0 0 5 (137666693116435) false).map Grid.toRows)
private def box30328_16_gram411_left : Option (Grid 12) := box30328_16_gram411_leftRows.map Grid.ofRows
private theorem box30328_16_gram411_left_eq : splitChild? row30328Orientation.signs box30328_16_gram411_run0 0 0 0 5 (137666693116435) false = box30328_16_gram411_left := by decide +kernel

private def box30328_16_gram411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram411_run0 0 0 0 5 (137666693116435) true).map Grid.toRows)
private def box30328_16_gram411_right : Option (Grid 12) := box30328_16_gram411_rightRows.map Grid.ofRows
private theorem box30328_16_gram411_right_eq : splitChild? row30328Orientation.signs box30328_16_gram411_run0 0 0 0 5 (137666693116435) true = box30328_16_gram411_right := by decide +kernel

private def box30328_16_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram411_left.bind (run row30328Orientation.signs 3 0x82b6b0528650))).map Grid.toRows)
private def box30328_16_gram412_run0 : Option (Grid 12) := box30328_16_gram412_run0Rows.map Grid.ofRows
private theorem box30328_16_gram412_run0_eq : (box30328_16_gram411_left.bind (run row30328Orientation.signs 3 0x82b6b0528650)) = box30328_16_gram412_run0 := by decide +kernel

private theorem box30328_16_gram412_run : box30328_16_gram411_left.bind (run row30328Orientation.signs 3 0x82b6b0528650) = box30328_16_gram412_run0 :=
  box30328_16_gram412_run0_eq

private def box30328_16_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram412_run0 0 0 0 7 (137666693116435) false).map Grid.toRows)
private def box30328_16_gram412_left : Option (Grid 12) := box30328_16_gram412_leftRows.map Grid.ofRows
private theorem box30328_16_gram412_left_eq : splitChild? row30328Orientation.signs box30328_16_gram412_run0 0 0 0 7 (137666693116435) false = box30328_16_gram412_left := by decide +kernel

private def box30328_16_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram412_run0 0 0 0 7 (137666693116435) true).map Grid.toRows)
private def box30328_16_gram412_right : Option (Grid 12) := box30328_16_gram412_rightRows.map Grid.ofRows
private theorem box30328_16_gram412_right_eq : splitChild? row30328Orientation.signs box30328_16_gram412_run0 0 0 0 7 (137666693116435) true = box30328_16_gram412_right := by decide +kernel

private def box30328_16_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram412_left.bind (run row30328Orientation.signs 7 0xb873875087308052825082303270))).map Grid.toRows)
private def box30328_16_gram413_run0 : Option (Grid 12) := box30328_16_gram413_run0Rows.map Grid.ofRows
private theorem box30328_16_gram413_run0_eq : (box30328_16_gram412_left.bind (run row30328Orientation.signs 7 0xb873875087308052825082303270)) = box30328_16_gram413_run0 := by decide +kernel

private theorem box30328_16_gram413_run : box30328_16_gram412_left.bind (run row30328Orientation.signs 7 0xb873875087308052825082303270) = box30328_16_gram413_run0 :=
  box30328_16_gram413_run0_eq

def box30328_16_gram413 : Tree 12 := .close 7 0xb873875087308052825082303270
private theorem box30328_16_gram413_checked : box30328_16_gram413.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram412_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram413_run (by decide +kernel)

private def box30328_16_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram412_right.bind (run row30328Orientation.signs 19 0x65808520652060b882b6b2a6a672805286b072a0865082508230b0a7a0738073a07232707230))).map Grid.toRows)
private def box30328_16_gram414_run0 : Option (Grid 12) := box30328_16_gram414_run0Rows.map Grid.ofRows
private theorem box30328_16_gram414_run0_eq : (box30328_16_gram412_right.bind (run row30328Orientation.signs 19 0x65808520652060b882b6b2a6a672805286b072a0865082508230b0a7a0738073a07232707230)) = box30328_16_gram414_run0 := by decide +kernel

private theorem box30328_16_gram414_run : box30328_16_gram412_right.bind (run row30328Orientation.signs 19 0x65808520652060b882b6b2a6a672805286b072a0865082508230b0a7a0738073a07232707230) = box30328_16_gram414_run0 :=
  box30328_16_gram414_run0_eq

def box30328_16_gram414 : Tree 12 := .close 19 0x65808520652060b882b6b2a6a672805286b072a0865082508230b0a7a0738073a07232707230
private theorem box30328_16_gram414_checked : box30328_16_gram414.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram412_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram414_run (by decide +kernel)

def box30328_16_gram412 : Tree 12 := .split 3 0x82b6b0528650 0 7 (137666693116435) box30328_16_gram413 box30328_16_gram414
private theorem box30328_16_gram412_checked : box30328_16_gram412.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram411_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram412_run box30328_16_gram412_left_eq box30328_16_gram412_right_eq box30328_16_gram413_checked box30328_16_gram414_checked

private def box30328_16_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram411_right.bind (run row30328Orientation.signs 24 0x652060b86587b087b08380528730b38782b686757083805282508730821080528210805282b686508210605281502150))).map Grid.toRows)
private def box30328_16_gram415_run0 : Option (Grid 12) := box30328_16_gram415_run0Rows.map Grid.ofRows
private theorem box30328_16_gram415_run0_eq : (box30328_16_gram411_right.bind (run row30328Orientation.signs 24 0x652060b86587b087b08380528730b38782b686757083805282508730821080528210805282b686508210605281502150)) = box30328_16_gram415_run0 := by decide +kernel

private theorem box30328_16_gram415_run : box30328_16_gram411_right.bind (run row30328Orientation.signs 24 0x652060b86587b087b08380528730b38782b686757083805282508730821080528210805282b686508210605281502150) = box30328_16_gram415_run0 :=
  box30328_16_gram415_run0_eq

def box30328_16_gram415 : Tree 12 := .close 24 0x652060b86587b087b08380528730b38782b686757083805282508730821080528210805282b686508210605281502150
private theorem box30328_16_gram415_checked : box30328_16_gram415.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram411_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram415_run (by decide +kernel)

def box30328_16_gram411 : Tree 12 := .split 8 0xb2a680736052a6b765b7b3a787b5ba75 0 5 (137666693116435) box30328_16_gram412 box30328_16_gram415
private theorem box30328_16_gram411_checked : box30328_16_gram411.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram410_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram411_run box30328_16_gram411_left_eq box30328_16_gram411_right_eq box30328_16_gram412_checked box30328_16_gram415_checked

private def box30328_16_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram410_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_16_gram416_run0 : Option (Grid 12) := box30328_16_gram416_run0Rows.map Grid.ofRows
private theorem box30328_16_gram416_run0_eq : (box30328_16_gram410_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_16_gram416_run0 := by decide +kernel

private theorem box30328_16_gram416_run : box30328_16_gram410_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_16_gram416_run0 :=
  box30328_16_gram416_run0_eq

def box30328_16_gram416 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_16_gram416_checked : box30328_16_gram416.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram410_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram416_run (by decide +kernel)

def box30328_16_gram410 : Tree 12 := .split 0 0x0 5 7 (-80961316902564) box30328_16_gram411 box30328_16_gram416
private theorem box30328_16_gram410_checked : box30328_16_gram410.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram409_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram410_run box30328_16_gram410_left_eq box30328_16_gram410_right_eq box30328_16_gram411_checked box30328_16_gram416_checked

private def box30328_16_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram409_right.bind (run row30328Orientation.signs 9 0xa27332707230a32032a7a073a37232707230))).map Grid.toRows)
private def box30328_16_gram417_run0 : Option (Grid 12) := box30328_16_gram417_run0Rows.map Grid.ofRows
private theorem box30328_16_gram417_run0_eq : (box30328_16_gram409_right.bind (run row30328Orientation.signs 9 0xa27332707230a32032a7a073a37232707230)) = box30328_16_gram417_run0 := by decide +kernel

private theorem box30328_16_gram417_run : box30328_16_gram409_right.bind (run row30328Orientation.signs 9 0xa27332707230a32032a7a073a37232707230) = box30328_16_gram417_run0 :=
  box30328_16_gram417_run0_eq

def box30328_16_gram417 : Tree 12 := .close 9 0xa27332707230a32032a7a073a37232707230
private theorem box30328_16_gram417_checked : box30328_16_gram417.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram409_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram417_run (by decide +kernel)

def box30328_16_gram409 : Tree 12 := .split 0 0x0 0 7 (160753824860104) box30328_16_gram410 box30328_16_gram417
private theorem box30328_16_gram409_checked : box30328_16_gram409.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram408_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram409_run box30328_16_gram409_left_eq box30328_16_gram409_right_eq box30328_16_gram410_checked box30328_16_gram417_checked

private def box30328_16_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram408_right.bind (run row30328Orientation.signs 1 0xa052))).map Grid.toRows)
private def box30328_16_gram418_run0 : Option (Grid 12) := box30328_16_gram418_run0Rows.map Grid.ofRows
private theorem box30328_16_gram418_run0_eq : (box30328_16_gram408_right.bind (run row30328Orientation.signs 1 0xa052)) = box30328_16_gram418_run0 := by decide +kernel

private theorem box30328_16_gram418_run : box30328_16_gram408_right.bind (run row30328Orientation.signs 1 0xa052) = box30328_16_gram418_run0 :=
  box30328_16_gram418_run0_eq

private def box30328_16_gram418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram418_run0 0 0 0 7 (160753824860104) false).map Grid.toRows)
private def box30328_16_gram418_left : Option (Grid 12) := box30328_16_gram418_leftRows.map Grid.ofRows
private theorem box30328_16_gram418_left_eq : splitChild? row30328Orientation.signs box30328_16_gram418_run0 0 0 0 7 (160753824860104) false = box30328_16_gram418_left := by decide +kernel

private def box30328_16_gram418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram418_run0 0 0 0 7 (160753824860104) true).map Grid.toRows)
private def box30328_16_gram418_right : Option (Grid 12) := box30328_16_gram418_rightRows.map Grid.ofRows
private theorem box30328_16_gram418_right_eq : splitChild? row30328Orientation.signs box30328_16_gram418_run0 0 0 0 7 (160753824860104) true = box30328_16_gram418_right := by decide +kernel

private theorem box30328_16_gram419_run : box30328_16_gram418_left.bind (run row30328Orientation.signs 0 0x0) = box30328_16_gram418_left :=
  run_from_zero row30328Orientation.signs 0 box30328_16_gram418_left

private def box30328_16_gram419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram418_left 0 0 5 7 (-80961316902564) false).map Grid.toRows)
private def box30328_16_gram419_left : Option (Grid 12) := box30328_16_gram419_leftRows.map Grid.ofRows
private theorem box30328_16_gram419_left_eq : splitChild? row30328Orientation.signs box30328_16_gram418_left 0 0 5 7 (-80961316902564) false = box30328_16_gram419_left := by decide +kernel

private def box30328_16_gram419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram418_left 0 0 5 7 (-80961316902564) true).map Grid.toRows)
private def box30328_16_gram419_right : Option (Grid 12) := box30328_16_gram419_rightRows.map Grid.ofRows
private theorem box30328_16_gram419_right_eq : splitChild? row30328Orientation.signs box30328_16_gram418_left 0 0 5 7 (-80961316902564) true = box30328_16_gram419_right := by decide +kernel

private def box30328_16_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram419_left.bind (run row30328Orientation.signs 7 0x8073a8b765b7b3a7b2a687b5ba75))).map Grid.toRows)
private def box30328_16_gram420_run0 : Option (Grid 12) := box30328_16_gram420_run0Rows.map Grid.ofRows
private theorem box30328_16_gram420_run0_eq : (box30328_16_gram419_left.bind (run row30328Orientation.signs 7 0x8073a8b765b7b3a7b2a687b5ba75)) = box30328_16_gram420_run0 := by decide +kernel

private theorem box30328_16_gram420_run : box30328_16_gram419_left.bind (run row30328Orientation.signs 7 0x8073a8b765b7b3a7b2a687b5ba75) = box30328_16_gram420_run0 :=
  box30328_16_gram420_run0_eq

private def box30328_16_gram420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram420_run0 0 0 0 5 (183840956603773) false).map Grid.toRows)
private def box30328_16_gram420_left : Option (Grid 12) := box30328_16_gram420_leftRows.map Grid.ofRows
private theorem box30328_16_gram420_left_eq : splitChild? row30328Orientation.signs box30328_16_gram420_run0 0 0 0 5 (183840956603773) false = box30328_16_gram420_left := by decide +kernel

private def box30328_16_gram420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram420_run0 0 0 0 5 (183840956603773) true).map Grid.toRows)
private def box30328_16_gram420_right : Option (Grid 12) := box30328_16_gram420_rightRows.map Grid.ofRows
private theorem box30328_16_gram420_right_eq : splitChild? row30328Orientation.signs box30328_16_gram420_run0 0 0 0 5 (183840956603773) true = box30328_16_gram420_right := by decide +kernel

private def box30328_16_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram420_left.bind (run row30328Orientation.signs 1 0x6052))).map Grid.toRows)
private def box30328_16_gram421_run0 : Option (Grid 12) := box30328_16_gram421_run0Rows.map Grid.ofRows
private theorem box30328_16_gram421_run0_eq : (box30328_16_gram420_left.bind (run row30328Orientation.signs 1 0x6052)) = box30328_16_gram421_run0 := by decide +kernel

private theorem box30328_16_gram421_run : box30328_16_gram420_left.bind (run row30328Orientation.signs 1 0x6052) = box30328_16_gram421_run0 :=
  box30328_16_gram421_run0_eq

private def box30328_16_gram421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram421_run0 0 0 0 7 (137666693116435) false).map Grid.toRows)
private def box30328_16_gram421_left : Option (Grid 12) := box30328_16_gram421_leftRows.map Grid.ofRows
private theorem box30328_16_gram421_left_eq : splitChild? row30328Orientation.signs box30328_16_gram421_run0 0 0 0 7 (137666693116435) false = box30328_16_gram421_left := by decide +kernel

private def box30328_16_gram421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram421_run0 0 0 0 7 (137666693116435) true).map Grid.toRows)
private def box30328_16_gram421_right : Option (Grid 12) := box30328_16_gram421_rightRows.map Grid.ofRows
private theorem box30328_16_gram421_right_eq : splitChild? row30328Orientation.signs box30328_16_gram421_run0 0 0 0 7 (137666693116435) true = box30328_16_gram421_right := by decide +kernel

private def box30328_16_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram421_left.bind (run row30328Orientation.signs 17 0x63b8b3878763867063708730763063b8b37680526370823082b6637272a086703270))).map Grid.toRows)
private def box30328_16_gram422_run0 : Option (Grid 12) := box30328_16_gram422_run0Rows.map Grid.ofRows
private theorem box30328_16_gram422_run0_eq : (box30328_16_gram421_left.bind (run row30328Orientation.signs 17 0x63b8b3878763867063708730763063b8b37680526370823082b6637272a086703270)) = box30328_16_gram422_run0 := by decide +kernel

private theorem box30328_16_gram422_run : box30328_16_gram421_left.bind (run row30328Orientation.signs 17 0x63b8b3878763867063708730763063b8b37680526370823082b6637272a086703270) = box30328_16_gram422_run0 :=
  box30328_16_gram422_run0_eq

def box30328_16_gram422 : Tree 12 := .close 17 0x63b8b3878763867063708730763063b8b37680526370823082b6637272a086703270
private theorem box30328_16_gram422_checked : box30328_16_gram422.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram421_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram422_run (by decide +kernel)

private def box30328_16_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram421_right.bind (run row30328Orientation.signs 9 0x763063b8b376637086508073637232707230))).map Grid.toRows)
private def box30328_16_gram423_run0 : Option (Grid 12) := box30328_16_gram423_run0Rows.map Grid.ofRows
private theorem box30328_16_gram423_run0_eq : (box30328_16_gram421_right.bind (run row30328Orientation.signs 9 0x763063b8b376637086508073637232707230)) = box30328_16_gram423_run0 := by decide +kernel

private theorem box30328_16_gram423_run : box30328_16_gram421_right.bind (run row30328Orientation.signs 9 0x763063b8b376637086508073637232707230) = box30328_16_gram423_run0 :=
  box30328_16_gram423_run0_eq

def box30328_16_gram423 : Tree 12 := .close 9 0x763063b8b376637086508073637232707230
private theorem box30328_16_gram423_checked : box30328_16_gram423.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram421_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram423_run (by decide +kernel)

def box30328_16_gram421 : Tree 12 := .split 1 0x6052 0 7 (137666693116435) box30328_16_gram422 box30328_16_gram423
private theorem box30328_16_gram421_checked : box30328_16_gram421.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram420_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram421_run box30328_16_gram421_left_eq box30328_16_gram421_right_eq box30328_16_gram422_checked box30328_16_gram423_checked

private def box30328_16_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram420_right.bind (run row30328Orientation.signs 5 0x60526520a05260522150))).map Grid.toRows)
private def box30328_16_gram424_run0 : Option (Grid 12) := box30328_16_gram424_run0Rows.map Grid.ofRows
private theorem box30328_16_gram424_run0_eq : (box30328_16_gram420_right.bind (run row30328Orientation.signs 5 0x60526520a05260522150)) = box30328_16_gram424_run0 := by decide +kernel

private theorem box30328_16_gram424_run : box30328_16_gram420_right.bind (run row30328Orientation.signs 5 0x60526520a05260522150) = box30328_16_gram424_run0 :=
  box30328_16_gram424_run0_eq

private def box30328_16_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram424_run0 0 0 0 7 (137666693116435) false).map Grid.toRows)
private def box30328_16_gram424_left : Option (Grid 12) := box30328_16_gram424_leftRows.map Grid.ofRows
private theorem box30328_16_gram424_left_eq : splitChild? row30328Orientation.signs box30328_16_gram424_run0 0 0 0 7 (137666693116435) false = box30328_16_gram424_left := by decide +kernel

private def box30328_16_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram424_run0 0 0 0 7 (137666693116435) true).map Grid.toRows)
private def box30328_16_gram424_right : Option (Grid 12) := box30328_16_gram424_rightRows.map Grid.ofRows
private theorem box30328_16_gram424_right_eq : splitChild? row30328Orientation.signs box30328_16_gram424_run0 0 0 0 7 (137666693116435) true = box30328_16_gram424_right := by decide +kernel

private def box30328_16_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram424_left.bind (run row30328Orientation.signs 21 0x652060736052653232a0531063b8b376a37232a06370312063b8b3766572a372637272a032a08670a370))).map Grid.toRows)
private def box30328_16_gram425_run0 : Option (Grid 12) := box30328_16_gram425_run0Rows.map Grid.ofRows
private theorem box30328_16_gram425_run0_eq : (box30328_16_gram424_left.bind (run row30328Orientation.signs 21 0x652060736052653232a0531063b8b376a37232a06370312063b8b3766572a372637272a032a08670a370)) = box30328_16_gram425_run0 := by decide +kernel

private theorem box30328_16_gram425_run : box30328_16_gram424_left.bind (run row30328Orientation.signs 21 0x652060736052653232a0531063b8b376a37232a06370312063b8b3766572a372637272a032a08670a370) = box30328_16_gram425_run0 :=
  box30328_16_gram425_run0_eq

def box30328_16_gram425 : Tree 12 := .close 21 0x652060736052653232a0531063b8b376a37232a06370312063b8b3766572a372637272a032a08670a370
private theorem box30328_16_gram425_checked : box30328_16_gram425.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram424_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram425_run (by decide +kernel)

private def box30328_16_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram424_right.bind (run row30328Orientation.signs 21 0x80b6b076b0a5807387628652605265a082a072a0a860a850823082b6b2a68675a0738073a67232707230))).map Grid.toRows)
private def box30328_16_gram426_run0 : Option (Grid 12) := box30328_16_gram426_run0Rows.map Grid.ofRows
private theorem box30328_16_gram426_run0_eq : (box30328_16_gram424_right.bind (run row30328Orientation.signs 21 0x80b6b076b0a5807387628652605265a082a072a0a860a850823082b6b2a68675a0738073a67232707230)) = box30328_16_gram426_run0 := by decide +kernel

private theorem box30328_16_gram426_run : box30328_16_gram424_right.bind (run row30328Orientation.signs 21 0x80b6b076b0a5807387628652605265a082a072a0a860a850823082b6b2a68675a0738073a67232707230) = box30328_16_gram426_run0 :=
  box30328_16_gram426_run0_eq

def box30328_16_gram426 : Tree 12 := .close 21 0x80b6b076b0a5807387628652605265a082a072a0a860a850823082b6b2a68675a0738073a67232707230
private theorem box30328_16_gram426_checked : box30328_16_gram426.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram424_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram426_run (by decide +kernel)

def box30328_16_gram424 : Tree 12 := .split 5 0x60526520a05260522150 0 7 (137666693116435) box30328_16_gram425 box30328_16_gram426
private theorem box30328_16_gram424_checked : box30328_16_gram424.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram420_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram424_run box30328_16_gram424_left_eq box30328_16_gram424_right_eq box30328_16_gram425_checked box30328_16_gram426_checked

def box30328_16_gram420 : Tree 12 := .split 7 0x8073a8b765b7b3a7b2a687b5ba75 0 5 (183840956603773) box30328_16_gram421 box30328_16_gram424
private theorem box30328_16_gram420_checked : box30328_16_gram420.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram419_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram420_run box30328_16_gram420_left_eq box30328_16_gram420_right_eq box30328_16_gram421_checked box30328_16_gram424_checked

private def box30328_16_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram419_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_16_gram427_run0 : Option (Grid 12) := box30328_16_gram427_run0Rows.map Grid.ofRows
private theorem box30328_16_gram427_run0_eq : (box30328_16_gram419_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_16_gram427_run0 := by decide +kernel

private theorem box30328_16_gram427_run : box30328_16_gram419_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_16_gram427_run0 :=
  box30328_16_gram427_run0_eq

def box30328_16_gram427 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_16_gram427_checked : box30328_16_gram427.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram419_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram427_run (by decide +kernel)

def box30328_16_gram419 : Tree 12 := .split 0 0x0 5 7 (-80961316902564) box30328_16_gram420 box30328_16_gram427
private theorem box30328_16_gram419_checked : box30328_16_gram419.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram418_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram419_run box30328_16_gram419_left_eq box30328_16_gram419_right_eq box30328_16_gram420_checked box30328_16_gram427_checked

private def box30328_16_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram418_right.bind (run row30328Orientation.signs 7 0xa073a32032a7a073a37232707230))).map Grid.toRows)
private def box30328_16_gram428_run0 : Option (Grid 12) := box30328_16_gram428_run0Rows.map Grid.ofRows
private theorem box30328_16_gram428_run0_eq : (box30328_16_gram418_right.bind (run row30328Orientation.signs 7 0xa073a32032a7a073a37232707230)) = box30328_16_gram428_run0 := by decide +kernel

private theorem box30328_16_gram428_run : box30328_16_gram418_right.bind (run row30328Orientation.signs 7 0xa073a32032a7a073a37232707230) = box30328_16_gram428_run0 :=
  box30328_16_gram428_run0_eq

def box30328_16_gram428 : Tree 12 := .close 7 0xa073a32032a7a073a37232707230
private theorem box30328_16_gram428_checked : box30328_16_gram428.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram418_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram428_run (by decide +kernel)

def box30328_16_gram418 : Tree 12 := .split 1 0xa052 0 7 (160753824860104) box30328_16_gram419 box30328_16_gram428
private theorem box30328_16_gram418_checked : box30328_16_gram418.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram408_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram418_run box30328_16_gram418_left_eq box30328_16_gram418_right_eq box30328_16_gram419_checked box30328_16_gram428_checked

def box30328_16_gram408 : Tree 12 := .split 5 0x72a6a6b7ba7575a665a7 0 5 (160753824860104) box30328_16_gram409 box30328_16_gram418
theorem box30328_16_gram408_checked : box30328_16_gram408.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram338_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram408_run box30328_16_gram408_left_eq box30328_16_gram408_right_eq box30328_16_gram409_checked box30328_16_gram418_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
