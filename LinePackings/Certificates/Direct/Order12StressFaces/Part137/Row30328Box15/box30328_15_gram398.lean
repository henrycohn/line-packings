module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box15.Bounds

/-! # Gram checks for row 30328 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_15_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram326_right.bind (run row30328Orientation.signs 8 0x72a6a6b7ba7575a665b775a665b765a7))).map Grid.toRows)
private def box30328_15_gram398_run0 : Option (Grid 12) := box30328_15_gram398_run0Rows.map Grid.ofRows
private theorem box30328_15_gram398_run0_eq : (box30328_15_gram326_right.bind (run row30328Orientation.signs 8 0x72a6a6b7ba7575a665b775a665b765a7)) = box30328_15_gram398_run0 := by decide +kernel

private theorem box30328_15_gram398_run : box30328_15_gram326_right.bind (run row30328Orientation.signs 8 0x72a6a6b7ba7575a665b775a665b765a7) = box30328_15_gram398_run0 :=
  box30328_15_gram398_run0_eq

private def box30328_15_gram398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram398_run0 0 0 0 5 (160479671668762) false).map Grid.toRows)
private def box30328_15_gram398_left : Option (Grid 12) := box30328_15_gram398_leftRows.map Grid.ofRows
private theorem box30328_15_gram398_left_eq : splitChild? row30328Orientation.signs box30328_15_gram398_run0 0 0 0 5 (160479671668762) false = box30328_15_gram398_left := by decide +kernel

private def box30328_15_gram398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram398_run0 0 0 0 5 (160479671668762) true).map Grid.toRows)
private def box30328_15_gram398_right : Option (Grid 12) := box30328_15_gram398_rightRows.map Grid.ofRows
private theorem box30328_15_gram398_right_eq : splitChild? row30328Orientation.signs box30328_15_gram398_run0 0 0 0 5 (160479671668762) true = box30328_15_gram398_right := by decide +kernel

private theorem box30328_15_gram399_run : box30328_15_gram398_left.bind (run row30328Orientation.signs 0 0x0) = box30328_15_gram398_left :=
  run_from_zero row30328Orientation.signs 0 box30328_15_gram398_left

private def box30328_15_gram399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram398_left 0 0 0 7 (160479671668762) false).map Grid.toRows)
private def box30328_15_gram399_left : Option (Grid 12) := box30328_15_gram399_leftRows.map Grid.ofRows
private theorem box30328_15_gram399_left_eq : splitChild? row30328Orientation.signs box30328_15_gram398_left 0 0 0 7 (160479671668762) false = box30328_15_gram399_left := by decide +kernel

private def box30328_15_gram399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram398_left 0 0 0 7 (160479671668762) true).map Grid.toRows)
private def box30328_15_gram399_right : Option (Grid 12) := box30328_15_gram399_rightRows.map Grid.ofRows
private theorem box30328_15_gram399_right_eq : splitChild? row30328Orientation.signs box30328_15_gram398_left 0 0 0 7 (160479671668762) true = box30328_15_gram399_right := by decide +kernel

private theorem box30328_15_gram400_run : box30328_15_gram399_left.bind (run row30328Orientation.signs 0 0x0) = box30328_15_gram399_left :=
  run_from_zero row30328Orientation.signs 0 box30328_15_gram399_left

private def box30328_15_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram399_left 0 0 5 7 (-80133297376361) false).map Grid.toRows)
private def box30328_15_gram400_left : Option (Grid 12) := box30328_15_gram400_leftRows.map Grid.ofRows
private theorem box30328_15_gram400_left_eq : splitChild? row30328Orientation.signs box30328_15_gram399_left 0 0 5 7 (-80133297376361) false = box30328_15_gram400_left := by decide +kernel

private def box30328_15_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram399_left 0 0 5 7 (-80133297376361) true).map Grid.toRows)
private def box30328_15_gram400_right : Option (Grid 12) := box30328_15_gram400_rightRows.map Grid.ofRows
private theorem box30328_15_gram400_right_eq : splitChild? row30328Orientation.signs box30328_15_gram399_left 0 0 5 7 (-80133297376361) true = box30328_15_gram400_right := by decide +kernel

private def box30328_15_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram400_left.bind (run row30328Orientation.signs 9 0x8073605265b7b3a7b2a672a687b5a6b5ba75))).map Grid.toRows)
private def box30328_15_gram401_run0 : Option (Grid 12) := box30328_15_gram401_run0Rows.map Grid.ofRows
private theorem box30328_15_gram401_run0_eq : (box30328_15_gram400_left.bind (run row30328Orientation.signs 9 0x8073605265b7b3a7b2a672a687b5a6b5ba75)) = box30328_15_gram401_run0 := by decide +kernel

private theorem box30328_15_gram401_run : box30328_15_gram400_left.bind (run row30328Orientation.signs 9 0x8073605265b7b3a7b2a672a687b5a6b5ba75) = box30328_15_gram401_run0 :=
  box30328_15_gram401_run0_eq

private def box30328_15_gram401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram401_run0 0 0 0 5 (137347822306155) false).map Grid.toRows)
private def box30328_15_gram401_left : Option (Grid 12) := box30328_15_gram401_leftRows.map Grid.ofRows
private theorem box30328_15_gram401_left_eq : splitChild? row30328Orientation.signs box30328_15_gram401_run0 0 0 0 5 (137347822306155) false = box30328_15_gram401_left := by decide +kernel

private def box30328_15_gram401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram401_run0 0 0 0 5 (137347822306155) true).map Grid.toRows)
private def box30328_15_gram401_right : Option (Grid 12) := box30328_15_gram401_rightRows.map Grid.ofRows
private theorem box30328_15_gram401_right_eq : splitChild? row30328Orientation.signs box30328_15_gram401_run0 0 0 0 5 (137347822306155) true = box30328_15_gram401_right := by decide +kernel

private def box30328_15_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram401_left.bind (run row30328Orientation.signs 4 0x82b6b05286502150))).map Grid.toRows)
private def box30328_15_gram402_run0 : Option (Grid 12) := box30328_15_gram402_run0Rows.map Grid.ofRows
private theorem box30328_15_gram402_run0_eq : (box30328_15_gram401_left.bind (run row30328Orientation.signs 4 0x82b6b05286502150)) = box30328_15_gram402_run0 := by decide +kernel

private theorem box30328_15_gram402_run : box30328_15_gram401_left.bind (run row30328Orientation.signs 4 0x82b6b05286502150) = box30328_15_gram402_run0 :=
  box30328_15_gram402_run0_eq

private def box30328_15_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram402_run0 0 0 0 7 (137347822306155) false).map Grid.toRows)
private def box30328_15_gram402_left : Option (Grid 12) := box30328_15_gram402_leftRows.map Grid.ofRows
private theorem box30328_15_gram402_left_eq : splitChild? row30328Orientation.signs box30328_15_gram402_run0 0 0 0 7 (137347822306155) false = box30328_15_gram402_left := by decide +kernel

private def box30328_15_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram402_run0 0 0 0 7 (137347822306155) true).map Grid.toRows)
private def box30328_15_gram402_right : Option (Grid 12) := box30328_15_gram402_rightRows.map Grid.ofRows
private theorem box30328_15_gram402_right_eq : splitChild? row30328Orientation.signs box30328_15_gram402_run0 0 0 0 7 (137347822306155) true = box30328_15_gram402_right := by decide +kernel

private def box30328_15_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram402_left.bind (run row30328Orientation.signs 16 0x875272a0857087508730a0b7a072b052805272a082508230b210b0a7a0723270))).map Grid.toRows)
private def box30328_15_gram403_run0 : Option (Grid 12) := box30328_15_gram403_run0Rows.map Grid.ofRows
private theorem box30328_15_gram403_run0_eq : (box30328_15_gram402_left.bind (run row30328Orientation.signs 16 0x875272a0857087508730a0b7a072b052805272a082508230b210b0a7a0723270)) = box30328_15_gram403_run0 := by decide +kernel

private theorem box30328_15_gram403_run : box30328_15_gram402_left.bind (run row30328Orientation.signs 16 0x875272a0857087508730a0b7a072b052805272a082508230b210b0a7a0723270) = box30328_15_gram403_run0 :=
  box30328_15_gram403_run0_eq

def box30328_15_gram403 : Tree 12 := .close 16 0x875272a0857087508730a0b7a072b052805272a082508230b210b0a7a0723270
private theorem box30328_15_gram403_checked : box30328_15_gram403.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram402_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram403_run (by decide +kernel)

private def box30328_15_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram402_right.bind (run row30328Orientation.signs 15 0x65808520652060b882b6805286b086508230b0a7a0738073a07232707230))).map Grid.toRows)
private def box30328_15_gram404_run0 : Option (Grid 12) := box30328_15_gram404_run0Rows.map Grid.ofRows
private theorem box30328_15_gram404_run0_eq : (box30328_15_gram402_right.bind (run row30328Orientation.signs 15 0x65808520652060b882b6805286b086508230b0a7a0738073a07232707230)) = box30328_15_gram404_run0 := by decide +kernel

private theorem box30328_15_gram404_run : box30328_15_gram402_right.bind (run row30328Orientation.signs 15 0x65808520652060b882b6805286b086508230b0a7a0738073a07232707230) = box30328_15_gram404_run0 :=
  box30328_15_gram404_run0_eq

def box30328_15_gram404 : Tree 12 := .close 15 0x65808520652060b882b6805286b086508230b0a7a0738073a07232707230
private theorem box30328_15_gram404_checked : box30328_15_gram404.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram402_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram404_run (by decide +kernel)

def box30328_15_gram402 : Tree 12 := .split 4 0x82b6b05286502150 0 7 (137347822306155) box30328_15_gram403 box30328_15_gram404
private theorem box30328_15_gram402_checked : box30328_15_gram402.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram401_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram402_run box30328_15_gram402_left_eq box30328_15_gram402_right_eq box30328_15_gram403_checked box30328_15_gram404_checked

private def box30328_15_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram401_right.bind (run row30328Orientation.signs 13 0x763063b8b3878730805282108052821082b68650605281502150))).map Grid.toRows)
private def box30328_15_gram405_run0 : Option (Grid 12) := box30328_15_gram405_run0Rows.map Grid.ofRows
private theorem box30328_15_gram405_run0_eq : (box30328_15_gram401_right.bind (run row30328Orientation.signs 13 0x763063b8b3878730805282108052821082b68650605281502150)) = box30328_15_gram405_run0 := by decide +kernel

private theorem box30328_15_gram405_run : box30328_15_gram401_right.bind (run row30328Orientation.signs 13 0x763063b8b3878730805282108052821082b68650605281502150) = box30328_15_gram405_run0 :=
  box30328_15_gram405_run0_eq

def box30328_15_gram405 : Tree 12 := .close 13 0x763063b8b3878730805282108052821082b68650605281502150
private theorem box30328_15_gram405_checked : box30328_15_gram405.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram401_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram405_run (by decide +kernel)

def box30328_15_gram401 : Tree 12 := .split 9 0x8073605265b7b3a7b2a672a687b5a6b5ba75 0 5 (137347822306155) box30328_15_gram402 box30328_15_gram405
private theorem box30328_15_gram401_checked : box30328_15_gram401.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram400_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram401_run box30328_15_gram401_left_eq box30328_15_gram401_right_eq box30328_15_gram402_checked box30328_15_gram405_checked

private def box30328_15_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram400_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_15_gram406_run0 : Option (Grid 12) := box30328_15_gram406_run0Rows.map Grid.ofRows
private theorem box30328_15_gram406_run0_eq : (box30328_15_gram400_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_15_gram406_run0 := by decide +kernel

private theorem box30328_15_gram406_run : box30328_15_gram400_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_15_gram406_run0 :=
  box30328_15_gram406_run0_eq

def box30328_15_gram406 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_15_gram406_checked : box30328_15_gram406.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram400_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram406_run (by decide +kernel)

def box30328_15_gram400 : Tree 12 := .split 0 0x0 5 7 (-80133297376361) box30328_15_gram401 box30328_15_gram406
private theorem box30328_15_gram400_checked : box30328_15_gram400.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram399_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram400_run box30328_15_gram400_left_eq box30328_15_gram400_right_eq box30328_15_gram401_checked box30328_15_gram406_checked

private def box30328_15_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram399_right.bind (run row30328Orientation.signs 11 0xa27332707230a32032a772a6a073a672a37232707230))).map Grid.toRows)
private def box30328_15_gram407_run0 : Option (Grid 12) := box30328_15_gram407_run0Rows.map Grid.ofRows
private theorem box30328_15_gram407_run0_eq : (box30328_15_gram399_right.bind (run row30328Orientation.signs 11 0xa27332707230a32032a772a6a073a672a37232707230)) = box30328_15_gram407_run0 := by decide +kernel

private theorem box30328_15_gram407_run : box30328_15_gram399_right.bind (run row30328Orientation.signs 11 0xa27332707230a32032a772a6a073a672a37232707230) = box30328_15_gram407_run0 :=
  box30328_15_gram407_run0_eq

def box30328_15_gram407 : Tree 12 := .close 11 0xa27332707230a32032a772a6a073a672a37232707230
private theorem box30328_15_gram407_checked : box30328_15_gram407.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram399_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram407_run (by decide +kernel)

def box30328_15_gram399 : Tree 12 := .split 0 0x0 0 7 (160479671668762) box30328_15_gram400 box30328_15_gram407
private theorem box30328_15_gram399_checked : box30328_15_gram399.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram398_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram399_run box30328_15_gram399_left_eq box30328_15_gram399_right_eq box30328_15_gram400_checked box30328_15_gram407_checked

private def box30328_15_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram398_right.bind (run row30328Orientation.signs 1 0xa052))).map Grid.toRows)
private def box30328_15_gram408_run0 : Option (Grid 12) := box30328_15_gram408_run0Rows.map Grid.ofRows
private theorem box30328_15_gram408_run0_eq : (box30328_15_gram398_right.bind (run row30328Orientation.signs 1 0xa052)) = box30328_15_gram408_run0 := by decide +kernel

private theorem box30328_15_gram408_run : box30328_15_gram398_right.bind (run row30328Orientation.signs 1 0xa052) = box30328_15_gram408_run0 :=
  box30328_15_gram408_run0_eq

private def box30328_15_gram408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram408_run0 0 0 0 7 (160479671668762) false).map Grid.toRows)
private def box30328_15_gram408_left : Option (Grid 12) := box30328_15_gram408_leftRows.map Grid.ofRows
private theorem box30328_15_gram408_left_eq : splitChild? row30328Orientation.signs box30328_15_gram408_run0 0 0 0 7 (160479671668762) false = box30328_15_gram408_left := by decide +kernel

private def box30328_15_gram408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram408_run0 0 0 0 7 (160479671668762) true).map Grid.toRows)
private def box30328_15_gram408_right : Option (Grid 12) := box30328_15_gram408_rightRows.map Grid.ofRows
private theorem box30328_15_gram408_right_eq : splitChild? row30328Orientation.signs box30328_15_gram408_run0 0 0 0 7 (160479671668762) true = box30328_15_gram408_right := by decide +kernel

private theorem box30328_15_gram409_run : box30328_15_gram408_left.bind (run row30328Orientation.signs 0 0x0) = box30328_15_gram408_left :=
  run_from_zero row30328Orientation.signs 0 box30328_15_gram408_left

private def box30328_15_gram409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram408_left 0 0 5 7 (-80133297376361) false).map Grid.toRows)
private def box30328_15_gram409_left : Option (Grid 12) := box30328_15_gram409_leftRows.map Grid.ofRows
private theorem box30328_15_gram409_left_eq : splitChild? row30328Orientation.signs box30328_15_gram408_left 0 0 5 7 (-80133297376361) false = box30328_15_gram409_left := by decide +kernel

private def box30328_15_gram409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram408_left 0 0 5 7 (-80133297376361) true).map Grid.toRows)
private def box30328_15_gram409_right : Option (Grid 12) := box30328_15_gram409_rightRows.map Grid.ofRows
private theorem box30328_15_gram409_right_eq : splitChild? row30328Orientation.signs box30328_15_gram408_left 0 0 5 7 (-80133297376361) true = box30328_15_gram409_right := by decide +kernel

private def box30328_15_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram409_left.bind (run row30328Orientation.signs 5 0x807365b7b3a787b5ba75))).map Grid.toRows)
private def box30328_15_gram410_run0 : Option (Grid 12) := box30328_15_gram410_run0Rows.map Grid.ofRows
private theorem box30328_15_gram410_run0_eq : (box30328_15_gram409_left.bind (run row30328Orientation.signs 5 0x807365b7b3a787b5ba75)) = box30328_15_gram410_run0 := by decide +kernel

private theorem box30328_15_gram410_run : box30328_15_gram409_left.bind (run row30328Orientation.signs 5 0x807365b7b3a787b5ba75) = box30328_15_gram410_run0 :=
  box30328_15_gram410_run0_eq

private def box30328_15_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram410_run0 0 0 0 5 (183611521031369) false).map Grid.toRows)
private def box30328_15_gram410_left : Option (Grid 12) := box30328_15_gram410_leftRows.map Grid.ofRows
private theorem box30328_15_gram410_left_eq : splitChild? row30328Orientation.signs box30328_15_gram410_run0 0 0 0 5 (183611521031369) false = box30328_15_gram410_left := by decide +kernel

private def box30328_15_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram410_run0 0 0 0 5 (183611521031369) true).map Grid.toRows)
private def box30328_15_gram410_right : Option (Grid 12) := box30328_15_gram410_rightRows.map Grid.ofRows
private theorem box30328_15_gram410_right_eq : splitChild? row30328Orientation.signs box30328_15_gram410_run0 0 0 0 5 (183611521031369) true = box30328_15_gram410_right := by decide +kernel

private def box30328_15_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram410_left.bind (run row30328Orientation.signs 1 0x6052))).map Grid.toRows)
private def box30328_15_gram411_run0 : Option (Grid 12) := box30328_15_gram411_run0Rows.map Grid.ofRows
private theorem box30328_15_gram411_run0_eq : (box30328_15_gram410_left.bind (run row30328Orientation.signs 1 0x6052)) = box30328_15_gram411_run0 := by decide +kernel

private theorem box30328_15_gram411_run : box30328_15_gram410_left.bind (run row30328Orientation.signs 1 0x6052) = box30328_15_gram411_run0 :=
  box30328_15_gram411_run0_eq

private def box30328_15_gram411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram411_run0 0 0 0 7 (137347822306155) false).map Grid.toRows)
private def box30328_15_gram411_left : Option (Grid 12) := box30328_15_gram411_leftRows.map Grid.ofRows
private theorem box30328_15_gram411_left_eq : splitChild? row30328Orientation.signs box30328_15_gram411_run0 0 0 0 7 (137347822306155) false = box30328_15_gram411_left := by decide +kernel

private def box30328_15_gram411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram411_run0 0 0 0 7 (137347822306155) true).map Grid.toRows)
private def box30328_15_gram411_right : Option (Grid 12) := box30328_15_gram411_rightRows.map Grid.ofRows
private theorem box30328_15_gram411_right_eq : splitChild? row30328Orientation.signs box30328_15_gram411_run0 0 0 0 7 (137347822306155) true = box30328_15_gram411_right := by decide +kernel

private def box30328_15_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram411_left.bind (run row30328Orientation.signs 10 0x70636370763063b8b3766370637272a086703270))).map Grid.toRows)
private def box30328_15_gram412_run0 : Option (Grid 12) := box30328_15_gram412_run0Rows.map Grid.ofRows
private theorem box30328_15_gram412_run0_eq : (box30328_15_gram411_left.bind (run row30328Orientation.signs 10 0x70636370763063b8b3766370637272a086703270)) = box30328_15_gram412_run0 := by decide +kernel

private theorem box30328_15_gram412_run : box30328_15_gram411_left.bind (run row30328Orientation.signs 10 0x70636370763063b8b3766370637272a086703270) = box30328_15_gram412_run0 :=
  box30328_15_gram412_run0_eq

def box30328_15_gram412 : Tree 12 := .close 10 0x70636370763063b8b3766370637272a086703270
private theorem box30328_15_gram412_checked : box30328_15_gram412.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram411_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram412_run (by decide +kernel)

private def box30328_15_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram411_right.bind (run row30328Orientation.signs 9 0x763063b8b376637086508073637232707230))).map Grid.toRows)
private def box30328_15_gram413_run0 : Option (Grid 12) := box30328_15_gram413_run0Rows.map Grid.ofRows
private theorem box30328_15_gram413_run0_eq : (box30328_15_gram411_right.bind (run row30328Orientation.signs 9 0x763063b8b376637086508073637232707230)) = box30328_15_gram413_run0 := by decide +kernel

private theorem box30328_15_gram413_run : box30328_15_gram411_right.bind (run row30328Orientation.signs 9 0x763063b8b376637086508073637232707230) = box30328_15_gram413_run0 :=
  box30328_15_gram413_run0_eq

def box30328_15_gram413 : Tree 12 := .close 9 0x763063b8b376637086508073637232707230
private theorem box30328_15_gram413_checked : box30328_15_gram413.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram411_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram413_run (by decide +kernel)

def box30328_15_gram411 : Tree 12 := .split 1 0x6052 0 7 (137347822306155) box30328_15_gram412 box30328_15_gram413
private theorem box30328_15_gram411_checked : box30328_15_gram411.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram410_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram411_run box30328_15_gram411_left_eq box30328_15_gram411_right_eq box30328_15_gram412_checked box30328_15_gram413_checked

private def box30328_15_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram410_right.bind (run row30328Orientation.signs 3 0xa05260522150))).map Grid.toRows)
private def box30328_15_gram414_run0 : Option (Grid 12) := box30328_15_gram414_run0Rows.map Grid.ofRows
private theorem box30328_15_gram414_run0_eq : (box30328_15_gram410_right.bind (run row30328Orientation.signs 3 0xa05260522150)) = box30328_15_gram414_run0 := by decide +kernel

private theorem box30328_15_gram414_run : box30328_15_gram410_right.bind (run row30328Orientation.signs 3 0xa05260522150) = box30328_15_gram414_run0 :=
  box30328_15_gram414_run0_eq

private def box30328_15_gram414_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram414_run0 0 0 0 7 (137347822306155) false).map Grid.toRows)
private def box30328_15_gram414_left : Option (Grid 12) := box30328_15_gram414_leftRows.map Grid.ofRows
private theorem box30328_15_gram414_left_eq : splitChild? row30328Orientation.signs box30328_15_gram414_run0 0 0 0 7 (137347822306155) false = box30328_15_gram414_left := by decide +kernel

private def box30328_15_gram414_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram414_run0 0 0 0 7 (137347822306155) true).map Grid.toRows)
private def box30328_15_gram414_right : Option (Grid 12) := box30328_15_gram414_rightRows.map Grid.ofRows
private theorem box30328_15_gram414_right_eq : splitChild? row30328Orientation.signs box30328_15_gram414_run0 0 0 0 7 (137347822306155) true = box30328_15_gram414_right := by decide +kernel

private def box30328_15_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram414_left.bind (run row30328Orientation.signs 23 0x70636052653232a0531063b853a7b376a37232a086706370312063b8b376a3726372605272a032a08670a3706520))).map Grid.toRows)
private def box30328_15_gram415_run0 : Option (Grid 12) := box30328_15_gram415_run0Rows.map Grid.ofRows
private theorem box30328_15_gram415_run0_eq : (box30328_15_gram414_left.bind (run row30328Orientation.signs 23 0x70636052653232a0531063b853a7b376a37232a086706370312063b8b376a3726372605272a032a08670a3706520)) = box30328_15_gram415_run0 := by decide +kernel

private theorem box30328_15_gram415_run : box30328_15_gram414_left.bind (run row30328Orientation.signs 23 0x70636052653232a0531063b853a7b376a37232a086706370312063b8b376a3726372605272a032a08670a3706520) = box30328_15_gram415_run0 :=
  box30328_15_gram415_run0_eq

def box30328_15_gram415 : Tree 12 := .close 23 0x70636052653232a0531063b853a7b376a37232a086706370312063b8b376a3726372605272a032a08670a3706520
private theorem box30328_15_gram415_checked : box30328_15_gram415.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram414_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram415_run (by decide +kernel)

private def box30328_15_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram414_right.bind (run row30328Orientation.signs 24 0x80b6b076b0a5608580738762605286a065a082a072a0a860a8508230a8b782b6b2a68675a0738073a672327072306520))).map Grid.toRows)
private def box30328_15_gram416_run0 : Option (Grid 12) := box30328_15_gram416_run0Rows.map Grid.ofRows
private theorem box30328_15_gram416_run0_eq : (box30328_15_gram414_right.bind (run row30328Orientation.signs 24 0x80b6b076b0a5608580738762605286a065a082a072a0a860a8508230a8b782b6b2a68675a0738073a672327072306520)) = box30328_15_gram416_run0 := by decide +kernel

private theorem box30328_15_gram416_run : box30328_15_gram414_right.bind (run row30328Orientation.signs 24 0x80b6b076b0a5608580738762605286a065a082a072a0a860a8508230a8b782b6b2a68675a0738073a672327072306520) = box30328_15_gram416_run0 :=
  box30328_15_gram416_run0_eq

def box30328_15_gram416 : Tree 12 := .close 24 0x80b6b076b0a5608580738762605286a065a082a072a0a860a8508230a8b782b6b2a68675a0738073a672327072306520
private theorem box30328_15_gram416_checked : box30328_15_gram416.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram414_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram416_run (by decide +kernel)

def box30328_15_gram414 : Tree 12 := .split 3 0xa05260522150 0 7 (137347822306155) box30328_15_gram415 box30328_15_gram416
private theorem box30328_15_gram414_checked : box30328_15_gram414.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram410_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram414_run box30328_15_gram414_left_eq box30328_15_gram414_right_eq box30328_15_gram415_checked box30328_15_gram416_checked

def box30328_15_gram410 : Tree 12 := .split 5 0x807365b7b3a787b5ba75 0 5 (183611521031369) box30328_15_gram411 box30328_15_gram414
private theorem box30328_15_gram410_checked : box30328_15_gram410.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram409_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram410_run box30328_15_gram410_left_eq box30328_15_gram410_right_eq box30328_15_gram411_checked box30328_15_gram414_checked

private def box30328_15_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram409_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_15_gram417_run0 : Option (Grid 12) := box30328_15_gram417_run0Rows.map Grid.ofRows
private theorem box30328_15_gram417_run0_eq : (box30328_15_gram409_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_15_gram417_run0 := by decide +kernel

private theorem box30328_15_gram417_run : box30328_15_gram409_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_15_gram417_run0 :=
  box30328_15_gram417_run0_eq

def box30328_15_gram417 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_15_gram417_checked : box30328_15_gram417.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram409_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram417_run (by decide +kernel)

def box30328_15_gram409 : Tree 12 := .split 0 0x0 5 7 (-80133297376361) box30328_15_gram410 box30328_15_gram417
private theorem box30328_15_gram409_checked : box30328_15_gram409.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram408_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram409_run box30328_15_gram409_left_eq box30328_15_gram409_right_eq box30328_15_gram410_checked box30328_15_gram417_checked

private def box30328_15_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram408_right.bind (run row30328Orientation.signs 7 0xa073a32032a7a073a37232707230))).map Grid.toRows)
private def box30328_15_gram418_run0 : Option (Grid 12) := box30328_15_gram418_run0Rows.map Grid.ofRows
private theorem box30328_15_gram418_run0_eq : (box30328_15_gram408_right.bind (run row30328Orientation.signs 7 0xa073a32032a7a073a37232707230)) = box30328_15_gram418_run0 := by decide +kernel

private theorem box30328_15_gram418_run : box30328_15_gram408_right.bind (run row30328Orientation.signs 7 0xa073a32032a7a073a37232707230) = box30328_15_gram418_run0 :=
  box30328_15_gram418_run0_eq

def box30328_15_gram418 : Tree 12 := .close 7 0xa073a32032a7a073a37232707230
private theorem box30328_15_gram418_checked : box30328_15_gram418.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram408_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram418_run (by decide +kernel)

def box30328_15_gram408 : Tree 12 := .split 1 0xa052 0 7 (160479671668762) box30328_15_gram409 box30328_15_gram418
private theorem box30328_15_gram408_checked : box30328_15_gram408.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram398_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram408_run box30328_15_gram408_left_eq box30328_15_gram408_right_eq box30328_15_gram409_checked box30328_15_gram418_checked

def box30328_15_gram398 : Tree 12 := .split 8 0x72a6a6b7ba7575a665b775a665b765a7 0 5 (160479671668762) box30328_15_gram399 box30328_15_gram408
theorem box30328_15_gram398_checked : box30328_15_gram398.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram326_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram398_run box30328_15_gram398_left_eq box30328_15_gram398_right_eq box30328_15_gram399_checked box30328_15_gram408_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
