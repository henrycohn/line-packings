module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.Bounds

/-! # Gram checks for row 12112 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_21_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram425_left.bind (run row12112Orientation.signs 5 0x5120b263726350636532))).map Grid.toRows)
private def box12112_21_gram426_run0 : Option (Grid 12) := box12112_21_gram426_run0Rows.map Grid.ofRows
private theorem box12112_21_gram426_run0_eq : (box12112_21_gram425_left.bind (run row12112Orientation.signs 5 0x5120b263726350636532)) = box12112_21_gram426_run0 := by decide +kernel

private theorem box12112_21_gram426_run : box12112_21_gram425_left.bind (run row12112Orientation.signs 5 0x5120b263726350636532) = box12112_21_gram426_run0 :=
  box12112_21_gram426_run0_eq

private def box12112_21_gram426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram426_run0 0 0 2 8 (-93538505663266) false).map Grid.toRows)
private def box12112_21_gram426_left : Option (Grid 12) := box12112_21_gram426_leftRows.map Grid.ofRows
private theorem box12112_21_gram426_left_eq : splitChild? row12112Orientation.signs box12112_21_gram426_run0 0 0 2 8 (-93538505663266) false = box12112_21_gram426_left := by decide +kernel

private def box12112_21_gram426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram426_run0 0 0 2 8 (-93538505663266) true).map Grid.toRows)
private def box12112_21_gram426_right : Option (Grid 12) := box12112_21_gram426_rightRows.map Grid.ofRows
private theorem box12112_21_gram426_right_eq : splitChild? row12112Orientation.signs box12112_21_gram426_run0 0 0 2 8 (-93538505663266) true = box12112_21_gram426_right := by decide +kernel

private theorem box12112_21_gram427_run : box12112_21_gram426_left.bind (run row12112Orientation.signs 0 0x0) = box12112_21_gram426_left :=
  run_from_zero row12112Orientation.signs 0 box12112_21_gram426_left

private def box12112_21_gram427_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram426_left 0 0 2 3 (73100000778758) false).map Grid.toRows)
private def box12112_21_gram427_left : Option (Grid 12) := box12112_21_gram427_leftRows.map Grid.ofRows
private theorem box12112_21_gram427_left_eq : splitChild? row12112Orientation.signs box12112_21_gram426_left 0 0 2 3 (73100000778758) false = box12112_21_gram427_left := by decide +kernel

private def box12112_21_gram427_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram426_left 0 0 2 3 (73100000778758) true).map Grid.toRows)
private def box12112_21_gram427_right : Option (Grid 12) := box12112_21_gram427_rightRows.map Grid.ofRows
private theorem box12112_21_gram427_right_eq : splitChild? row12112Orientation.signs box12112_21_gram426_left 0 0 2 3 (73100000778758) true = box12112_21_gram427_right := by decide +kernel

private def box12112_21_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram427_left.bind (run row12112Orientation.signs 7 0x8673817376327132513272832130))).map Grid.toRows)
private def box12112_21_gram428_run0 : Option (Grid 12) := box12112_21_gram428_run0Rows.map Grid.ofRows
private theorem box12112_21_gram428_run0_eq : (box12112_21_gram427_left.bind (run row12112Orientation.signs 7 0x8673817376327132513272832130)) = box12112_21_gram428_run0 := by decide +kernel

private theorem box12112_21_gram428_run : box12112_21_gram427_left.bind (run row12112Orientation.signs 7 0x8673817376327132513272832130) = box12112_21_gram428_run0 :=
  box12112_21_gram428_run0_eq

private def box12112_21_gram428_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram428_run0 0 0 3 6 (-17591877666999) false).map Grid.toRows)
private def box12112_21_gram428_left : Option (Grid 12) := box12112_21_gram428_leftRows.map Grid.ofRows
private theorem box12112_21_gram428_left_eq : splitChild? row12112Orientation.signs box12112_21_gram428_run0 0 0 3 6 (-17591877666999) false = box12112_21_gram428_left := by decide +kernel

private def box12112_21_gram428_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram428_run0 0 0 3 6 (-17591877666999) true).map Grid.toRows)
private def box12112_21_gram428_right : Option (Grid 12) := box12112_21_gram428_rightRows.map Grid.ofRows
private theorem box12112_21_gram428_right_eq : splitChild? row12112Orientation.signs box12112_21_gram428_run0 0 0 3 6 (-17591877666999) true = box12112_21_gram428_right := by decide +kernel

private def box12112_21_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram428_left.bind (run row12112Orientation.signs 4 0xb376b16576838632))).map Grid.toRows)
private def box12112_21_gram429_run0 : Option (Grid 12) := box12112_21_gram429_run0Rows.map Grid.ofRows
private theorem box12112_21_gram429_run0_eq : (box12112_21_gram428_left.bind (run row12112Orientation.signs 4 0xb376b16576838632)) = box12112_21_gram429_run0 := by decide +kernel

private theorem box12112_21_gram429_run : box12112_21_gram428_left.bind (run row12112Orientation.signs 4 0xb376b16576838632) = box12112_21_gram429_run0 :=
  box12112_21_gram429_run0_eq

private def box12112_21_gram429_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram429_run0 0 0 2 8 (-104969822908417) false).map Grid.toRows)
private def box12112_21_gram429_left : Option (Grid 12) := box12112_21_gram429_leftRows.map Grid.ofRows
private theorem box12112_21_gram429_left_eq : splitChild? row12112Orientation.signs box12112_21_gram429_run0 0 0 2 8 (-104969822908417) false = box12112_21_gram429_left := by decide +kernel

private def box12112_21_gram429_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram429_run0 0 0 2 8 (-104969822908417) true).map Grid.toRows)
private def box12112_21_gram429_right : Option (Grid 12) := box12112_21_gram429_rightRows.map Grid.ofRows
private theorem box12112_21_gram429_right_eq : splitChild? row12112Orientation.signs box12112_21_gram429_run0 0 0 2 8 (-104969822908417) true = box12112_21_gram429_right := by decide +kernel

private def box12112_21_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram429_left.bind (run row12112Orientation.signs 16 0xb263b372b263b372a251a194b2639182b37292867283b2636582518286328132))).map Grid.toRows)
private def box12112_21_gram430_run0 : Option (Grid 12) := box12112_21_gram430_run0Rows.map Grid.ofRows
private theorem box12112_21_gram430_run0_eq : (box12112_21_gram429_left.bind (run row12112Orientation.signs 16 0xb263b372b263b372a251a194b2639182b37292867283b2636582518286328132)) = box12112_21_gram430_run0 := by decide +kernel

private theorem box12112_21_gram430_run : box12112_21_gram429_left.bind (run row12112Orientation.signs 16 0xb263b372b263b372a251a194b2639182b37292867283b2636582518286328132) = box12112_21_gram430_run0 :=
  box12112_21_gram430_run0_eq

private def box12112_21_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram430_run0 0 0 2 3 (65075101014358) false).map Grid.toRows)
private def box12112_21_gram430_left : Option (Grid 12) := box12112_21_gram430_leftRows.map Grid.ofRows
private theorem box12112_21_gram430_left_eq : splitChild? row12112Orientation.signs box12112_21_gram430_run0 0 0 2 3 (65075101014358) false = box12112_21_gram430_left := by decide +kernel

private def box12112_21_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram430_run0 0 0 2 3 (65075101014358) true).map Grid.toRows)
private def box12112_21_gram430_right : Option (Grid 12) := box12112_21_gram430_rightRows.map Grid.ofRows
private theorem box12112_21_gram430_right_eq : splitChild? row12112Orientation.signs box12112_21_gram430_run0 0 0 2 3 (65075101014358) true = box12112_21_gram430_right := by decide +kernel

private def box12112_21_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram430_left.bind (run row12112Orientation.signs 18 0xb1a5a194b563a9826582538291825182b372b17286326532b132813271329271a8212130))).map Grid.toRows)
private def box12112_21_gram431_run0 : Option (Grid 12) := box12112_21_gram431_run0Rows.map Grid.ofRows
private theorem box12112_21_gram431_run0_eq : (box12112_21_gram430_left.bind (run row12112Orientation.signs 18 0xb1a5a194b563a9826582538291825182b372b17286326532b132813271329271a8212130)) = box12112_21_gram431_run0 := by decide +kernel

private theorem box12112_21_gram431_run : box12112_21_gram430_left.bind (run row12112Orientation.signs 18 0xb1a5a194b563a9826582538291825182b372b17286326532b132813271329271a8212130) = box12112_21_gram431_run0 :=
  box12112_21_gram431_run0_eq

def box12112_21_gram431 : Tree 12 := .close 18 0xb1a5a194b563a9826582538291825182b372b17286326532b132813271329271a8212130
private theorem box12112_21_gram431_checked : box12112_21_gram431.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram430_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram431_run (by decide +kernel)

private def box12112_21_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram430_right.bind (run row12112Orientation.signs 16 0x21b7b1a5a194b563b263a982538291825182b3726532713251329271a8212130))).map Grid.toRows)
private def box12112_21_gram432_run0 : Option (Grid 12) := box12112_21_gram432_run0Rows.map Grid.ofRows
private theorem box12112_21_gram432_run0_eq : (box12112_21_gram430_right.bind (run row12112Orientation.signs 16 0x21b7b1a5a194b563b263a982538291825182b3726532713251329271a8212130)) = box12112_21_gram432_run0 := by decide +kernel

private theorem box12112_21_gram432_run : box12112_21_gram430_right.bind (run row12112Orientation.signs 16 0x21b7b1a5a194b563b263a982538291825182b3726532713251329271a8212130) = box12112_21_gram432_run0 :=
  box12112_21_gram432_run0_eq

def box12112_21_gram432 : Tree 12 := .close 16 0x21b7b1a5a194b563b263a982538291825182b3726532713251329271a8212130
private theorem box12112_21_gram432_checked : box12112_21_gram432.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram430_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram432_run (by decide +kernel)

def box12112_21_gram430 : Tree 12 := .split 16 0xb263b372b263b372a251a194b2639182b37292867283b2636582518286328132 2 3 (65075101014358) box12112_21_gram431 box12112_21_gram432
private theorem box12112_21_gram430_checked : box12112_21_gram430.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram429_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram430_run box12112_21_gram430_left_eq box12112_21_gram430_right_eq box12112_21_gram431_checked box12112_21_gram432_checked

private def box12112_21_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram429_right.bind (run row12112Orientation.signs 6 0xb263b372b263b3727283b263))).map Grid.toRows)
private def box12112_21_gram433_run0 : Option (Grid 12) := box12112_21_gram433_run0Rows.map Grid.ofRows
private theorem box12112_21_gram433_run0_eq : (box12112_21_gram429_right.bind (run row12112Orientation.signs 6 0xb263b372b263b3727283b263)) = box12112_21_gram433_run0 := by decide +kernel

private theorem box12112_21_gram433_run : box12112_21_gram429_right.bind (run row12112Orientation.signs 6 0xb263b372b263b3727283b263) = box12112_21_gram433_run0 :=
  box12112_21_gram433_run0_eq

private def box12112_21_gram433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram433_run0 0 0 2 3 (65075101014358) false).map Grid.toRows)
private def box12112_21_gram433_left : Option (Grid 12) := box12112_21_gram433_leftRows.map Grid.ofRows
private theorem box12112_21_gram433_left_eq : splitChild? row12112Orientation.signs box12112_21_gram433_run0 0 0 2 3 (65075101014358) false = box12112_21_gram433_left := by decide +kernel

private def box12112_21_gram433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram433_run0 0 0 2 3 (65075101014358) true).map Grid.toRows)
private def box12112_21_gram433_right : Option (Grid 12) := box12112_21_gram433_rightRows.map Grid.ofRows
private theorem box12112_21_gram433_right_eq : splitChild? row12112Orientation.signs box12112_21_gram433_run0 0 0 2 3 (65075101014358) true = box12112_21_gram433_right := by decide +kernel

private def box12112_21_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram433_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a19472837183b5636582538291825182b372863281322130))).map Grid.toRows)
private def box12112_21_gram434_run0 : Option (Grid 12) := box12112_21_gram434_run0Rows.map Grid.ofRows
private theorem box12112_21_gram434_run0_eq : (box12112_21_gram433_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a19472837183b5636582538291825182b372863281322130)) = box12112_21_gram434_run0 := by decide +kernel

private theorem box12112_21_gram434_run : box12112_21_gram433_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a19472837183b5636582538291825182b372863281322130) = box12112_21_gram434_run0 :=
  box12112_21_gram434_run0_eq

def box12112_21_gram434 : Tree 12 := .close 14 0x21b7b1a5a19472837183b5636582538291825182b372863281322130
private theorem box12112_21_gram434_checked : box12112_21_gram434.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram433_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram434_run (by decide +kernel)

private def box12112_21_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram433_right.bind (run row12112Orientation.signs 16 0x21b7b1a5a19472837183b563b2636582538291825182b3728632813251322130))).map Grid.toRows)
private def box12112_21_gram435_run0 : Option (Grid 12) := box12112_21_gram435_run0Rows.map Grid.ofRows
private theorem box12112_21_gram435_run0_eq : (box12112_21_gram433_right.bind (run row12112Orientation.signs 16 0x21b7b1a5a19472837183b563b2636582538291825182b3728632813251322130)) = box12112_21_gram435_run0 := by decide +kernel

private theorem box12112_21_gram435_run : box12112_21_gram433_right.bind (run row12112Orientation.signs 16 0x21b7b1a5a19472837183b563b2636582538291825182b3728632813251322130) = box12112_21_gram435_run0 :=
  box12112_21_gram435_run0_eq

def box12112_21_gram435 : Tree 12 := .close 16 0x21b7b1a5a19472837183b563b2636582538291825182b3728632813251322130
private theorem box12112_21_gram435_checked : box12112_21_gram435.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram433_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram435_run (by decide +kernel)

def box12112_21_gram433 : Tree 12 := .split 6 0xb263b372b263b3727283b263 2 3 (65075101014358) box12112_21_gram434 box12112_21_gram435
private theorem box12112_21_gram433_checked : box12112_21_gram433.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram429_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram433_run box12112_21_gram433_left_eq box12112_21_gram433_right_eq box12112_21_gram434_checked box12112_21_gram435_checked

def box12112_21_gram429 : Tree 12 := .split 4 0xb376b16576838632 2 8 (-104969822908417) box12112_21_gram430 box12112_21_gram433
private theorem box12112_21_gram429_checked : box12112_21_gram429.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram428_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram429_run box12112_21_gram429_left_eq box12112_21_gram429_right_eq box12112_21_gram430_checked box12112_21_gram433_checked

private def box12112_21_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram428_right.bind (run row12112Orientation.signs 9 0xb263b372b263b372b263b376b16576837632))).map Grid.toRows)
private def box12112_21_gram436_run0 : Option (Grid 12) := box12112_21_gram436_run0Rows.map Grid.ofRows
private theorem box12112_21_gram436_run0_eq : (box12112_21_gram428_right.bind (run row12112Orientation.signs 9 0xb263b372b263b372b263b376b16576837632)) = box12112_21_gram436_run0 := by decide +kernel

private theorem box12112_21_gram436_run : box12112_21_gram428_right.bind (run row12112Orientation.signs 9 0xb263b372b263b372b263b376b16576837632) = box12112_21_gram436_run0 :=
  box12112_21_gram436_run0_eq

private def box12112_21_gram436_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram436_run0 0 0 2 8 (-104969822908417) false).map Grid.toRows)
private def box12112_21_gram436_left : Option (Grid 12) := box12112_21_gram436_leftRows.map Grid.ofRows
private theorem box12112_21_gram436_left_eq : splitChild? row12112Orientation.signs box12112_21_gram436_run0 0 0 2 8 (-104969822908417) false = box12112_21_gram436_left := by decide +kernel

private def box12112_21_gram436_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram436_run0 0 0 2 8 (-104969822908417) true).map Grid.toRows)
private def box12112_21_gram436_right : Option (Grid 12) := box12112_21_gram436_rightRows.map Grid.ofRows
private theorem box12112_21_gram436_right_eq : splitChild? row12112Orientation.signs box12112_21_gram436_run0 0 0 2 8 (-104969822908417) true = box12112_21_gram436_right := by decide +kernel

private def box12112_21_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram436_left.bind (run row12112Orientation.signs 8 0xb372b263b372b263b372b263b3727283))).map Grid.toRows)
private def box12112_21_gram437_run0 : Option (Grid 12) := box12112_21_gram437_run0Rows.map Grid.ofRows
private theorem box12112_21_gram437_run0_eq : (box12112_21_gram436_left.bind (run row12112Orientation.signs 8 0xb372b263b372b263b372b263b3727283)) = box12112_21_gram437_run0 := by decide +kernel

private theorem box12112_21_gram437_run : box12112_21_gram436_left.bind (run row12112Orientation.signs 8 0xb372b263b372b263b372b263b3727283) = box12112_21_gram437_run0 :=
  box12112_21_gram437_run0_eq

private def box12112_21_gram437_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram437_run0 0 0 2 3 (65075101014358) false).map Grid.toRows)
private def box12112_21_gram437_left : Option (Grid 12) := box12112_21_gram437_leftRows.map Grid.ofRows
private theorem box12112_21_gram437_left_eq : splitChild? row12112Orientation.signs box12112_21_gram437_run0 0 0 2 3 (65075101014358) false = box12112_21_gram437_left := by decide +kernel

private def box12112_21_gram437_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram437_run0 0 0 2 3 (65075101014358) true).map Grid.toRows)
private def box12112_21_gram437_right : Option (Grid 12) := box12112_21_gram437_rightRows.map Grid.ofRows
private theorem box12112_21_gram437_right_eq : splitChild? row12112Orientation.signs box12112_21_gram437_run0 0 0 2 3 (65075101014358) true = box12112_21_gram437_right := by decide +kernel

private def box12112_21_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram437_left.bind (run row12112Orientation.signs 12 0xb1a5a194b563658253829182518286326532b13281322130))).map Grid.toRows)
private def box12112_21_gram438_run0 : Option (Grid 12) := box12112_21_gram438_run0Rows.map Grid.ofRows
private theorem box12112_21_gram438_run0_eq : (box12112_21_gram437_left.bind (run row12112Orientation.signs 12 0xb1a5a194b563658253829182518286326532b13281322130)) = box12112_21_gram438_run0 := by decide +kernel

private theorem box12112_21_gram438_run : box12112_21_gram437_left.bind (run row12112Orientation.signs 12 0xb1a5a194b563658253829182518286326532b13281322130) = box12112_21_gram438_run0 :=
  box12112_21_gram438_run0_eq

def box12112_21_gram438 : Tree 12 := .close 12 0xb1a5a194b563658253829182518286326532b13281322130
private theorem box12112_21_gram438_checked : box12112_21_gram438.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram437_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram438_run (by decide +kernel)

private def box12112_21_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram437_right.bind (run row12112Orientation.signs 15 0xb1a5a1949183b563658253825182936286326532b1328132513292712130))).map Grid.toRows)
private def box12112_21_gram439_run0 : Option (Grid 12) := box12112_21_gram439_run0Rows.map Grid.ofRows
private theorem box12112_21_gram439_run0_eq : (box12112_21_gram437_right.bind (run row12112Orientation.signs 15 0xb1a5a1949183b563658253825182936286326532b1328132513292712130)) = box12112_21_gram439_run0 := by decide +kernel

private theorem box12112_21_gram439_run : box12112_21_gram437_right.bind (run row12112Orientation.signs 15 0xb1a5a1949183b563658253825182936286326532b1328132513292712130) = box12112_21_gram439_run0 :=
  box12112_21_gram439_run0_eq

def box12112_21_gram439 : Tree 12 := .close 15 0xb1a5a1949183b563658253825182936286326532b1328132513292712130
private theorem box12112_21_gram439_checked : box12112_21_gram439.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram437_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram439_run (by decide +kernel)

def box12112_21_gram437 : Tree 12 := .split 8 0xb372b263b372b263b372b263b3727283 2 3 (65075101014358) box12112_21_gram438 box12112_21_gram439
private theorem box12112_21_gram437_checked : box12112_21_gram437.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram436_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram437_run box12112_21_gram437_left_eq box12112_21_gram437_right_eq box12112_21_gram438_checked box12112_21_gram439_checked

private def box12112_21_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram436_right.bind (run row12112Orientation.signs 32 0xb1a5a1949183815251bab1a5b5636582a182b132a251b387a8b5a285b8738673b863b563b263a182a251b387a8b576b3b873b863b563b387b873b863b372936265329271a1947283b263538291825182b37286328132))).map Grid.toRows)
private def box12112_21_gram440_run0 : Option (Grid 12) := box12112_21_gram440_run0Rows.map Grid.ofRows
private theorem box12112_21_gram440_run0_eq : (box12112_21_gram436_right.bind (run row12112Orientation.signs 32 0xb1a5a1949183815251bab1a5b5636582a182b132a251b387a8b5a285b8738673b863b563b263a182a251b387a8b576b3b873b863b563b387b873b863b372936265329271a1947283b263538291825182b37286328132)) = box12112_21_gram440_run0 := by decide +kernel

private def box12112_21_gram440_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram440_run0.bind (run row12112Orientation.signs 11 0xb1a5a1949183815251bab1a5b5636582a182b132a251))).map Grid.toRows)
private def box12112_21_gram440_run32 : Option (Grid 12) := box12112_21_gram440_run32Rows.map Grid.ofRows
private theorem box12112_21_gram440_run32_eq : (box12112_21_gram440_run0.bind (run row12112Orientation.signs 11 0xb1a5a1949183815251bab1a5b5636582a182b132a251)) = box12112_21_gram440_run32 := by decide +kernel

private theorem box12112_21_gram440_run : box12112_21_gram436_right.bind (run row12112Orientation.signs 43 0xb1a5a1949183815251bab1a5b5636582a182b132a251b387a8b5a285b8738673b863b563b263a182a251b387a8b576b3b873b863b563b387b873b863b372936265329271a1947283b263538291825182b37286328132) = box12112_21_gram440_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0xb1a5a1949183815251bab1a5b5636582a182b132a251b387a8b5a285b8738673b863b563b263a182a251b387a8b576b3b873b863b563b387b873b863b372936265329271a1947283b263538291825182b37286328132 box12112_21_gram440_run0_eq (box12112_21_gram440_run32_eq)

def box12112_21_gram440 : Tree 12 := .close 43 0xb1a5a1949183815251bab1a5b5636582a182b132a251b387a8b5a285b8738673b863b563b263a182a251b387a8b576b3b873b863b563b387b873b863b372936265329271a1947283b263538291825182b37286328132
private theorem box12112_21_gram440_checked : box12112_21_gram440.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram436_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram440_run (by decide +kernel)

def box12112_21_gram436 : Tree 12 := .split 9 0xb263b372b263b372b263b376b16576837632 2 8 (-104969822908417) box12112_21_gram437 box12112_21_gram440
private theorem box12112_21_gram436_checked : box12112_21_gram436.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram428_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram436_run box12112_21_gram436_left_eq box12112_21_gram436_right_eq box12112_21_gram437_checked box12112_21_gram440_checked

def box12112_21_gram428 : Tree 12 := .split 7 0x8673817376327132513272832130 3 6 (-17591877666999) box12112_21_gram429 box12112_21_gram436
private theorem box12112_21_gram428_checked : box12112_21_gram428.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram427_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram428_run box12112_21_gram428_left_eq box12112_21_gram428_right_eq box12112_21_gram429_checked box12112_21_gram436_checked

private def box12112_21_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram427_right.bind (run row12112Orientation.signs 3 0x927172832130))).map Grid.toRows)
private def box12112_21_gram441_run0 : Option (Grid 12) := box12112_21_gram441_run0Rows.map Grid.ofRows
private theorem box12112_21_gram441_run0_eq : (box12112_21_gram427_right.bind (run row12112Orientation.signs 3 0x927172832130)) = box12112_21_gram441_run0 := by decide +kernel

private theorem box12112_21_gram441_run : box12112_21_gram427_right.bind (run row12112Orientation.signs 3 0x927172832130) = box12112_21_gram441_run0 :=
  box12112_21_gram441_run0_eq

private def box12112_21_gram441_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram441_run0 0 0 3 6 (-17591877666999) false).map Grid.toRows)
private def box12112_21_gram441_left : Option (Grid 12) := box12112_21_gram441_leftRows.map Grid.ofRows
private theorem box12112_21_gram441_left_eq : splitChild? row12112Orientation.signs box12112_21_gram441_run0 0 0 3 6 (-17591877666999) false = box12112_21_gram441_left := by decide +kernel

private def box12112_21_gram441_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram441_run0 0 0 3 6 (-17591877666999) true).map Grid.toRows)
private def box12112_21_gram441_right : Option (Grid 12) := box12112_21_gram441_rightRows.map Grid.ofRows
private theorem box12112_21_gram441_right_eq : splitChild? row12112Orientation.signs box12112_21_gram441_run0 0 0 3 6 (-17591877666999) true = box12112_21_gram441_right := by decide +kernel

private def box12112_21_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram441_left.bind (run row12112Orientation.signs 6 0x867372639362863261326032))).map Grid.toRows)
private def box12112_21_gram442_run0 : Option (Grid 12) := box12112_21_gram442_run0Rows.map Grid.ofRows
private theorem box12112_21_gram442_run0_eq : (box12112_21_gram441_left.bind (run row12112Orientation.signs 6 0x867372639362863261326032)) = box12112_21_gram442_run0 := by decide +kernel

private theorem box12112_21_gram442_run : box12112_21_gram441_left.bind (run row12112Orientation.signs 6 0x867372639362863261326032) = box12112_21_gram442_run0 :=
  box12112_21_gram442_run0_eq

private def box12112_21_gram442_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram442_run0 0 0 2 8 (-104969822908417) false).map Grid.toRows)
private def box12112_21_gram442_left : Option (Grid 12) := box12112_21_gram442_leftRows.map Grid.ofRows
private theorem box12112_21_gram442_left_eq : splitChild? row12112Orientation.signs box12112_21_gram442_run0 0 0 2 8 (-104969822908417) false = box12112_21_gram442_left := by decide +kernel

private def box12112_21_gram442_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram442_run0 0 0 2 8 (-104969822908417) true).map Grid.toRows)
private def box12112_21_gram442_right : Option (Grid 12) := box12112_21_gram442_rightRows.map Grid.ofRows
private theorem box12112_21_gram442_right_eq : splitChild? row12112Orientation.signs box12112_21_gram442_run0 0 0 2 8 (-104969822908417) true = box12112_21_gram442_right := by decide +kernel

private def box12112_21_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram442_left.bind (run row12112Orientation.signs 7 0x8296927192867283918386328132))).map Grid.toRows)
private def box12112_21_gram443_run0 : Option (Grid 12) := box12112_21_gram443_run0Rows.map Grid.ofRows
private theorem box12112_21_gram443_run0_eq : (box12112_21_gram442_left.bind (run row12112Orientation.signs 7 0x8296927192867283918386328132)) = box12112_21_gram443_run0 := by decide +kernel

private theorem box12112_21_gram443_run : box12112_21_gram442_left.bind (run row12112Orientation.signs 7 0x8296927192867283918386328132) = box12112_21_gram443_run0 :=
  box12112_21_gram443_run0_eq

def box12112_21_gram443 : Tree 12 := .close 7 0x8296927192867283918386328132
private theorem box12112_21_gram443_checked : box12112_21_gram443.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram442_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram443_run (by decide +kernel)

private def box12112_21_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram442_right.bind (run row12112Orientation.signs 32 0x864186908490619890866082849190718690918290829052803292719071903192868063958291828632813292868673815276327132513270325032728353825082))).map Grid.toRows)
private def box12112_21_gram444_run0 : Option (Grid 12) := box12112_21_gram444_run0Rows.map Grid.ofRows
private theorem box12112_21_gram444_run0_eq : (box12112_21_gram442_right.bind (run row12112Orientation.signs 32 0x864186908490619890866082849190718690918290829052803292719071903192868063958291828632813292868673815276327132513270325032728353825082)) = box12112_21_gram444_run0 := by decide +kernel

private def box12112_21_gram444_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram444_run0.bind (run row12112Orientation.signs 1 0x8641))).map Grid.toRows)
private def box12112_21_gram444_run32 : Option (Grid 12) := box12112_21_gram444_run32Rows.map Grid.ofRows
private theorem box12112_21_gram444_run32_eq : (box12112_21_gram444_run0.bind (run row12112Orientation.signs 1 0x8641)) = box12112_21_gram444_run32 := by decide +kernel

private theorem box12112_21_gram444_run : box12112_21_gram442_right.bind (run row12112Orientation.signs 33 0x864186908490619890866082849190718690918290829052803292719071903192868063958291828632813292868673815276327132513270325032728353825082) = box12112_21_gram444_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x864186908490619890866082849190718690918290829052803292719071903192868063958291828632813292868673815276327132513270325032728353825082 box12112_21_gram444_run0_eq (box12112_21_gram444_run32_eq)

def box12112_21_gram444 : Tree 12 := .close 33 0x864186908490619890866082849190718690918290829052803292719071903192868063958291828632813292868673815276327132513270325032728353825082
private theorem box12112_21_gram444_checked : box12112_21_gram444.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram442_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram444_run (by decide +kernel)

def box12112_21_gram442 : Tree 12 := .split 6 0x867372639362863261326032 2 8 (-104969822908417) box12112_21_gram443 box12112_21_gram444
private theorem box12112_21_gram442_checked : box12112_21_gram442.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram441_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram442_run box12112_21_gram442_left_eq box12112_21_gram442_right_eq box12112_21_gram443_checked box12112_21_gram444_checked

private def box12112_21_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram441_right.bind (run row12112Orientation.signs 3 0x726393626032))).map Grid.toRows)
private def box12112_21_gram445_run0 : Option (Grid 12) := box12112_21_gram445_run0Rows.map Grid.ofRows
private theorem box12112_21_gram445_run0_eq : (box12112_21_gram441_right.bind (run row12112Orientation.signs 3 0x726393626032)) = box12112_21_gram445_run0 := by decide +kernel

private theorem box12112_21_gram445_run : box12112_21_gram441_right.bind (run row12112Orientation.signs 3 0x726393626032) = box12112_21_gram445_run0 :=
  box12112_21_gram445_run0_eq

private def box12112_21_gram445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram445_run0 0 0 2 8 (-104969822908417) false).map Grid.toRows)
private def box12112_21_gram445_left : Option (Grid 12) := box12112_21_gram445_leftRows.map Grid.ofRows
private theorem box12112_21_gram445_left_eq : splitChild? row12112Orientation.signs box12112_21_gram445_run0 0 0 2 8 (-104969822908417) false = box12112_21_gram445_left := by decide +kernel

private def box12112_21_gram445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram445_run0 0 0 2 8 (-104969822908417) true).map Grid.toRows)
private def box12112_21_gram445_right : Option (Grid 12) := box12112_21_gram445_rightRows.map Grid.ofRows
private theorem box12112_21_gram445_right_eq : splitChild? row12112Orientation.signs box12112_21_gram445_run0 0 0 2 8 (-104969822908417) true = box12112_21_gram445_right := by decide +kernel

private def box12112_21_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram445_left.bind (run row12112Orientation.signs 8 0x90717063903176837283918386328132))).map Grid.toRows)
private def box12112_21_gram446_run0 : Option (Grid 12) := box12112_21_gram446_run0Rows.map Grid.ofRows
private theorem box12112_21_gram446_run0_eq : (box12112_21_gram445_left.bind (run row12112Orientation.signs 8 0x90717063903176837283918386328132)) = box12112_21_gram446_run0 := by decide +kernel

private theorem box12112_21_gram446_run : box12112_21_gram445_left.bind (run row12112Orientation.signs 8 0x90717063903176837283918386328132) = box12112_21_gram446_run0 :=
  box12112_21_gram446_run0_eq

private def box12112_21_gram446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram446_run0 0 0 2 3 (81124900543158) false).map Grid.toRows)
private def box12112_21_gram446_left : Option (Grid 12) := box12112_21_gram446_leftRows.map Grid.ofRows
private theorem box12112_21_gram446_left_eq : splitChild? row12112Orientation.signs box12112_21_gram446_run0 0 0 2 3 (81124900543158) false = box12112_21_gram446_left := by decide +kernel

private def box12112_21_gram446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram446_run0 0 0 2 3 (81124900543158) true).map Grid.toRows)
private def box12112_21_gram446_right : Option (Grid 12) := box12112_21_gram446_rightRows.map Grid.ofRows
private theorem box12112_21_gram446_right_eq : splitChild? row12112Orientation.signs box12112_21_gram446_run0 0 0 2 3 (81124900543158) true = box12112_21_gram446_right := by decide +kernel

private def box12112_21_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram446_left.bind (run row12112Orientation.signs 24 0x986286329271869082969286713292719071903186907283918371837063936286528152863265328132513260322130))).map Grid.toRows)
private def box12112_21_gram447_run0 : Option (Grid 12) := box12112_21_gram447_run0Rows.map Grid.ofRows
private theorem box12112_21_gram447_run0_eq : (box12112_21_gram446_left.bind (run row12112Orientation.signs 24 0x986286329271869082969286713292719071903186907283918371837063936286528152863265328132513260322130)) = box12112_21_gram447_run0 := by decide +kernel

private theorem box12112_21_gram447_run : box12112_21_gram446_left.bind (run row12112Orientation.signs 24 0x986286329271869082969286713292719071903186907283918371837063936286528152863265328132513260322130) = box12112_21_gram447_run0 :=
  box12112_21_gram447_run0_eq

def box12112_21_gram447 : Tree 12 := .close 24 0x986286329271869082969286713292719071903186907283918371837063936286528152863265328132513260322130
private theorem box12112_21_gram447_checked : box12112_21_gram447.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram446_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram447_run (by decide +kernel)

private def box12112_21_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram446_right.bind (run row12112Orientation.signs 3 0x829686329271))).map Grid.toRows)
private def box12112_21_gram448_run0 : Option (Grid 12) := box12112_21_gram448_run0Rows.map Grid.ofRows
private theorem box12112_21_gram448_run0_eq : (box12112_21_gram446_right.bind (run row12112Orientation.signs 3 0x829686329271)) = box12112_21_gram448_run0 := by decide +kernel

private theorem box12112_21_gram448_run : box12112_21_gram446_right.bind (run row12112Orientation.signs 3 0x829686329271) = box12112_21_gram448_run0 :=
  box12112_21_gram448_run0_eq

def box12112_21_gram448 : Tree 12 := .close 3 0x829686329271
private theorem box12112_21_gram448_checked : box12112_21_gram448.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram446_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram448_run (by decide +kernel)

def box12112_21_gram446 : Tree 12 := .split 8 0x90717063903176837283918386328132 2 3 (81124900543158) box12112_21_gram447 box12112_21_gram448
private theorem box12112_21_gram446_checked : box12112_21_gram446.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram445_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram446_run box12112_21_gram446_left_eq box12112_21_gram446_right_eq box12112_21_gram447_checked box12112_21_gram448_checked

private def box12112_21_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram445_right.bind (run row12112Orientation.signs 25 0xb263b372b263b372b263b372b263b372b263b372b263b372b2639286b37676838632b1658673817376326532713251327283))).map Grid.toRows)
private def box12112_21_gram449_run0 : Option (Grid 12) := box12112_21_gram449_run0Rows.map Grid.ofRows
private theorem box12112_21_gram449_run0_eq : (box12112_21_gram445_right.bind (run row12112Orientation.signs 25 0xb263b372b263b372b263b372b263b372b263b372b263b372b2639286b37676838632b1658673817376326532713251327283)) = box12112_21_gram449_run0 := by decide +kernel

private theorem box12112_21_gram449_run : box12112_21_gram445_right.bind (run row12112Orientation.signs 25 0xb263b372b263b372b263b372b263b372b263b372b263b372b2639286b37676838632b1658673817376326532713251327283) = box12112_21_gram449_run0 :=
  box12112_21_gram449_run0_eq

private def box12112_21_gram449_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram449_run0 0 0 2 3 (81124900543158) false).map Grid.toRows)
private def box12112_21_gram449_left : Option (Grid 12) := box12112_21_gram449_leftRows.map Grid.ofRows
private theorem box12112_21_gram449_left_eq : splitChild? row12112Orientation.signs box12112_21_gram449_run0 0 0 2 3 (81124900543158) false = box12112_21_gram449_left := by decide +kernel

private def box12112_21_gram449_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram449_run0 0 0 2 3 (81124900543158) true).map Grid.toRows)
private def box12112_21_gram449_right : Option (Grid 12) := box12112_21_gram449_rightRows.map Grid.ofRows
private theorem box12112_21_gram449_right_eq : splitChild? row12112Orientation.signs box12112_21_gram449_run0 0 0 2 3 (81124900543158) true = box12112_21_gram449_right := by decide +kernel

private def box12112_21_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram449_left.bind (run row12112Orientation.signs 17 0x21b7b1a5a19472837183b563b2636582538291825182b37286326532813251322130))).map Grid.toRows)
private def box12112_21_gram450_run0 : Option (Grid 12) := box12112_21_gram450_run0Rows.map Grid.ofRows
private theorem box12112_21_gram450_run0_eq : (box12112_21_gram449_left.bind (run row12112Orientation.signs 17 0x21b7b1a5a19472837183b563b2636582538291825182b37286326532813251322130)) = box12112_21_gram450_run0 := by decide +kernel

private theorem box12112_21_gram450_run : box12112_21_gram449_left.bind (run row12112Orientation.signs 17 0x21b7b1a5a19472837183b563b2636582538291825182b37286326532813251322130) = box12112_21_gram450_run0 :=
  box12112_21_gram450_run0_eq

def box12112_21_gram450 : Tree 12 := .close 17 0x21b7b1a5a19472837183b563b2636582538291825182b37286326532813251322130
private theorem box12112_21_gram450_checked : box12112_21_gram450.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram449_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram450_run (by decide +kernel)

private def box12112_21_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram449_right.bind (run row12112Orientation.signs 23 0xb1a5a1949183b563b1635163658293825382b372b172863292713261632161987283918386328132613251322130))).map Grid.toRows)
private def box12112_21_gram451_run0 : Option (Grid 12) := box12112_21_gram451_run0Rows.map Grid.ofRows
private theorem box12112_21_gram451_run0_eq : (box12112_21_gram449_right.bind (run row12112Orientation.signs 23 0xb1a5a1949183b563b1635163658293825382b372b172863292713261632161987283918386328132613251322130)) = box12112_21_gram451_run0 := by decide +kernel

private theorem box12112_21_gram451_run : box12112_21_gram449_right.bind (run row12112Orientation.signs 23 0xb1a5a1949183b563b1635163658293825382b372b172863292713261632161987283918386328132613251322130) = box12112_21_gram451_run0 :=
  box12112_21_gram451_run0_eq

def box12112_21_gram451 : Tree 12 := .close 23 0xb1a5a1949183b563b1635163658293825382b372b172863292713261632161987283918386328132613251322130
private theorem box12112_21_gram451_checked : box12112_21_gram451.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram449_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram451_run (by decide +kernel)

def box12112_21_gram449 : Tree 12 := .split 25 0xb263b372b263b372b263b372b263b372b263b372b263b372b2639286b37676838632b1658673817376326532713251327283 2 3 (81124900543158) box12112_21_gram450 box12112_21_gram451
private theorem box12112_21_gram449_checked : box12112_21_gram449.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram445_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram449_run box12112_21_gram449_left_eq box12112_21_gram449_right_eq box12112_21_gram450_checked box12112_21_gram451_checked

def box12112_21_gram445 : Tree 12 := .split 3 0x726393626032 2 8 (-104969822908417) box12112_21_gram446 box12112_21_gram449
private theorem box12112_21_gram445_checked : box12112_21_gram445.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram441_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram445_run box12112_21_gram445_left_eq box12112_21_gram445_right_eq box12112_21_gram446_checked box12112_21_gram449_checked

def box12112_21_gram441 : Tree 12 := .split 3 0x927172832130 3 6 (-17591877666999) box12112_21_gram442 box12112_21_gram445
private theorem box12112_21_gram441_checked : box12112_21_gram441.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram427_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram441_run box12112_21_gram441_left_eq box12112_21_gram441_right_eq box12112_21_gram442_checked box12112_21_gram445_checked

def box12112_21_gram427 : Tree 12 := .split 0 0x0 2 3 (73100000778758) box12112_21_gram428 box12112_21_gram441
private theorem box12112_21_gram427_checked : box12112_21_gram427.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram426_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram427_run box12112_21_gram427_left_eq box12112_21_gram427_right_eq box12112_21_gram428_checked box12112_21_gram441_checked

private theorem box12112_21_gram452_run : box12112_21_gram426_right.bind (run row12112Orientation.signs 0 0x0) = box12112_21_gram426_right :=
  run_from_zero row12112Orientation.signs 0 box12112_21_gram426_right

private def box12112_21_gram452_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram426_right 0 0 2 3 (73100000778758) false).map Grid.toRows)
private def box12112_21_gram452_left : Option (Grid 12) := box12112_21_gram452_leftRows.map Grid.ofRows
private theorem box12112_21_gram452_left_eq : splitChild? row12112Orientation.signs box12112_21_gram426_right 0 0 2 3 (73100000778758) false = box12112_21_gram452_left := by decide +kernel

private def box12112_21_gram452_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram426_right 0 0 2 3 (73100000778758) true).map Grid.toRows)
private def box12112_21_gram452_right : Option (Grid 12) := box12112_21_gram452_rightRows.map Grid.ofRows
private theorem box12112_21_gram452_right_eq : splitChild? row12112Orientation.signs box12112_21_gram426_right 0 0 2 3 (73100000778758) true = box12112_21_gram452_right := by decide +kernel

private def box12112_21_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram452_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5a194b5636582538291825182a152a2b89286a8b586b382b3b873b563b2635182b387b873b832b532b132b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b372b276b165768386327283538286526532813251322130))).map Grid.toRows)
private def box12112_21_gram453_run0 : Option (Grid 12) := box12112_21_gram453_run0Rows.map Grid.ofRows
private theorem box12112_21_gram453_run0_eq : (box12112_21_gram452_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5a194b5636582538291825182a152a2b89286a8b586b382b3b873b563b2635182b387b873b832b532b132b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b372b276b165768386327283538286526532813251322130)) = box12112_21_gram453_run0 := by decide +kernel

private def box12112_21_gram453_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram453_run0.bind (run row12112Orientation.signs 23 0x51baa1b8a8b5b1a5a194b5636582538291825182a152a2b89286a8b586b382b3b873b563b2635182b387b873b832))).map Grid.toRows)
private def box12112_21_gram453_run32 : Option (Grid 12) := box12112_21_gram453_run32Rows.map Grid.ofRows
private theorem box12112_21_gram453_run32_eq : (box12112_21_gram453_run0.bind (run row12112Orientation.signs 23 0x51baa1b8a8b5b1a5a194b5636582538291825182a152a2b89286a8b586b382b3b873b563b2635182b387b873b832)) = box12112_21_gram453_run32 := by decide +kernel

private theorem box12112_21_gram453_run : box12112_21_gram452_left.bind (run row12112Orientation.signs 55 0x51baa1b8a8b5b1a5a194b5636582538291825182a152a2b89286a8b586b382b3b873b563b2635182b387b873b832b532b132b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b372b276b165768386327283538286526532813251322130) = box12112_21_gram453_run32 :=
  run_from_eq row12112Orientation.signs 32 23 0x51baa1b8a8b5b1a5a194b5636582538291825182a152a2b89286a8b586b382b3b873b563b2635182b387b873b832b532b132b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b372b276b165768386327283538286526532813251322130 box12112_21_gram453_run0_eq (box12112_21_gram453_run32_eq)

def box12112_21_gram453 : Tree 12 := .close 55 0x51baa1b8a8b5b1a5a194b5636582538291825182a152a2b89286a8b586b382b3b873b563b2635182b387b873b832b532b132b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b372b276b165768386327283538286526532813251322130
private theorem box12112_21_gram453_checked : box12112_21_gram453.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram452_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram453_run (by decide +kernel)

private def box12112_21_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram452_right.bind (run row12112Orientation.signs 6 0x867376324210728351322130))).map Grid.toRows)
private def box12112_21_gram454_run0 : Option (Grid 12) := box12112_21_gram454_run0Rows.map Grid.ofRows
private theorem box12112_21_gram454_run0_eq : (box12112_21_gram452_right.bind (run row12112Orientation.signs 6 0x867376324210728351322130)) = box12112_21_gram454_run0 := by decide +kernel

private theorem box12112_21_gram454_run : box12112_21_gram452_right.bind (run row12112Orientation.signs 6 0x867376324210728351322130) = box12112_21_gram454_run0 :=
  box12112_21_gram454_run0_eq

private def box12112_21_gram454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram454_run0 0 0 3 6 (-17591877666999) false).map Grid.toRows)
private def box12112_21_gram454_left : Option (Grid 12) := box12112_21_gram454_leftRows.map Grid.ofRows
private theorem box12112_21_gram454_left_eq : splitChild? row12112Orientation.signs box12112_21_gram454_run0 0 0 3 6 (-17591877666999) false = box12112_21_gram454_left := by decide +kernel

private def box12112_21_gram454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram454_run0 0 0 3 6 (-17591877666999) true).map Grid.toRows)
private def box12112_21_gram454_right : Option (Grid 12) := box12112_21_gram454_rightRows.map Grid.ofRows
private theorem box12112_21_gram454_right_eq : splitChild? row12112Orientation.signs box12112_21_gram454_run0 0 0 3 6 (-17591877666999) true = box12112_21_gram454_right := by decide +kernel

private def box12112_21_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram454_left.bind (run row12112Orientation.signs 4 0xb276b16576838632))).map Grid.toRows)
private def box12112_21_gram455_run0 : Option (Grid 12) := box12112_21_gram455_run0Rows.map Grid.ofRows
private theorem box12112_21_gram455_run0_eq : (box12112_21_gram454_left.bind (run row12112Orientation.signs 4 0xb276b16576838632)) = box12112_21_gram455_run0 := by decide +kernel

private theorem box12112_21_gram455_run : box12112_21_gram454_left.bind (run row12112Orientation.signs 4 0xb276b16576838632) = box12112_21_gram455_run0 :=
  box12112_21_gram455_run0_eq

private def box12112_21_gram455_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram455_run0 0 0 2 8 (-82107188418115) false).map Grid.toRows)
private def box12112_21_gram455_left : Option (Grid 12) := box12112_21_gram455_leftRows.map Grid.ofRows
private theorem box12112_21_gram455_left_eq : splitChild? row12112Orientation.signs box12112_21_gram455_run0 0 0 2 8 (-82107188418115) false = box12112_21_gram455_left := by decide +kernel

private def box12112_21_gram455_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram455_run0 0 0 2 8 (-82107188418115) true).map Grid.toRows)
private def box12112_21_gram455_right : Option (Grid 12) := box12112_21_gram455_rightRows.map Grid.ofRows
private theorem box12112_21_gram455_right_eq : splitChild? row12112Orientation.signs box12112_21_gram455_run0 0 0 2 8 (-82107188418115) true = box12112_21_gram455_right := by decide +kernel

private def box12112_21_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram455_left.bind (run row12112Orientation.signs 10 0xb263b372b263b372b263b37292867283b2638632))).map Grid.toRows)
private def box12112_21_gram456_run0 : Option (Grid 12) := box12112_21_gram456_run0Rows.map Grid.ofRows
private theorem box12112_21_gram456_run0_eq : (box12112_21_gram455_left.bind (run row12112Orientation.signs 10 0xb263b372b263b372b263b37292867283b2638632)) = box12112_21_gram456_run0 := by decide +kernel

private theorem box12112_21_gram456_run : box12112_21_gram455_left.bind (run row12112Orientation.signs 10 0xb263b372b263b372b263b37292867283b2638632) = box12112_21_gram456_run0 :=
  box12112_21_gram456_run0_eq

private def box12112_21_gram456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram456_run0 0 0 2 3 (81124900543158) false).map Grid.toRows)
private def box12112_21_gram456_left : Option (Grid 12) := box12112_21_gram456_leftRows.map Grid.ofRows
private theorem box12112_21_gram456_left_eq : splitChild? row12112Orientation.signs box12112_21_gram456_run0 0 0 2 3 (81124900543158) false = box12112_21_gram456_left := by decide +kernel

private def box12112_21_gram456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram456_run0 0 0 2 3 (81124900543158) true).map Grid.toRows)
private def box12112_21_gram456_right : Option (Grid 12) := box12112_21_gram456_rightRows.map Grid.ofRows
private theorem box12112_21_gram456_right_eq : splitChild? row12112Orientation.signs box12112_21_gram456_run0 0 0 2 3 (81124900543158) true = box12112_21_gram456_right := by decide +kernel

private def box12112_21_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram456_left.bind (run row12112Orientation.signs 17 0x21b7b1a5a19472837183b563b2636582538291825182b37286326532813251322130))).map Grid.toRows)
private def box12112_21_gram457_run0 : Option (Grid 12) := box12112_21_gram457_run0Rows.map Grid.ofRows
private theorem box12112_21_gram457_run0_eq : (box12112_21_gram456_left.bind (run row12112Orientation.signs 17 0x21b7b1a5a19472837183b563b2636582538291825182b37286326532813251322130)) = box12112_21_gram457_run0 := by decide +kernel

private theorem box12112_21_gram457_run : box12112_21_gram456_left.bind (run row12112Orientation.signs 17 0x21b7b1a5a19472837183b563b2636582538291825182b37286326532813251322130) = box12112_21_gram457_run0 :=
  box12112_21_gram457_run0_eq

def box12112_21_gram457 : Tree 12 := .close 17 0x21b7b1a5a19472837183b563b2636582538291825182b37286326532813251322130
private theorem box12112_21_gram457_checked : box12112_21_gram457.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram456_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram457_run (by decide +kernel)

private def box12112_21_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram456_right.bind (run row12112Orientation.signs 11 0x81646483849143818461619891828632813261322130))).map Grid.toRows)
private def box12112_21_gram458_run0 : Option (Grid 12) := box12112_21_gram458_run0Rows.map Grid.ofRows
private theorem box12112_21_gram458_run0_eq : (box12112_21_gram456_right.bind (run row12112Orientation.signs 11 0x81646483849143818461619891828632813261322130)) = box12112_21_gram458_run0 := by decide +kernel

private theorem box12112_21_gram458_run : box12112_21_gram456_right.bind (run row12112Orientation.signs 11 0x81646483849143818461619891828632813261322130) = box12112_21_gram458_run0 :=
  box12112_21_gram458_run0_eq

def box12112_21_gram458 : Tree 12 := .close 11 0x81646483849143818461619891828632813261322130
private theorem box12112_21_gram458_checked : box12112_21_gram458.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram456_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram458_run (by decide +kernel)

def box12112_21_gram456 : Tree 12 := .split 10 0xb263b372b263b372b263b37292867283b2638632 2 3 (81124900543158) box12112_21_gram457 box12112_21_gram458
private theorem box12112_21_gram456_checked : box12112_21_gram456.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram455_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram456_run box12112_21_gram456_left_eq box12112_21_gram456_right_eq box12112_21_gram457_checked box12112_21_gram458_checked

private def box12112_21_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram455_right.bind (run row12112Orientation.signs 5 0x81949182842142858132))).map Grid.toRows)
private def box12112_21_gram459_run0 : Option (Grid 12) := box12112_21_gram459_run0Rows.map Grid.ofRows
private theorem box12112_21_gram459_run0_eq : (box12112_21_gram455_right.bind (run row12112Orientation.signs 5 0x81949182842142858132)) = box12112_21_gram459_run0 := by decide +kernel

private theorem box12112_21_gram459_run : box12112_21_gram455_right.bind (run row12112Orientation.signs 5 0x81949182842142858132) = box12112_21_gram459_run0 :=
  box12112_21_gram459_run0_eq

def box12112_21_gram459 : Tree 12 := .close 5 0x81949182842142858132
private theorem box12112_21_gram459_checked : box12112_21_gram459.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram455_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram459_run (by decide +kernel)

def box12112_21_gram455 : Tree 12 := .split 4 0xb276b16576838632 2 8 (-82107188418115) box12112_21_gram456 box12112_21_gram459
private theorem box12112_21_gram455_checked : box12112_21_gram455.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram454_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram455_run box12112_21_gram455_left_eq box12112_21_gram455_right_eq box12112_21_gram456_checked box12112_21_gram459_checked

private def box12112_21_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram454_right.bind (run row12112Orientation.signs 5 0xb276b165768386326132))).map Grid.toRows)
private def box12112_21_gram460_run0 : Option (Grid 12) := box12112_21_gram460_run0Rows.map Grid.ofRows
private theorem box12112_21_gram460_run0_eq : (box12112_21_gram454_right.bind (run row12112Orientation.signs 5 0xb276b165768386326132)) = box12112_21_gram460_run0 := by decide +kernel

private theorem box12112_21_gram460_run : box12112_21_gram454_right.bind (run row12112Orientation.signs 5 0xb276b165768386326132) = box12112_21_gram460_run0 :=
  box12112_21_gram460_run0_eq

private def box12112_21_gram460_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram460_run0 0 0 2 8 (-82107188418115) false).map Grid.toRows)
private def box12112_21_gram460_left : Option (Grid 12) := box12112_21_gram460_leftRows.map Grid.ofRows
private theorem box12112_21_gram460_left_eq : splitChild? row12112Orientation.signs box12112_21_gram460_run0 0 0 2 8 (-82107188418115) false = box12112_21_gram460_left := by decide +kernel

private def box12112_21_gram460_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram460_run0 0 0 2 8 (-82107188418115) true).map Grid.toRows)
private def box12112_21_gram460_right : Option (Grid 12) := box12112_21_gram460_rightRows.map Grid.ofRows
private theorem box12112_21_gram460_right_eq : splitChild? row12112Orientation.signs box12112_21_gram460_run0 0 0 2 8 (-82107188418115) true = box12112_21_gram460_right := by decide +kernel

private def box12112_21_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram460_left.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372928672838632))).map Grid.toRows)
private def box12112_21_gram461_run0 : Option (Grid 12) := box12112_21_gram461_run0Rows.map Grid.ofRows
private theorem box12112_21_gram461_run0_eq : (box12112_21_gram460_left.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372928672838632)) = box12112_21_gram461_run0 := by decide +kernel

private theorem box12112_21_gram461_run : box12112_21_gram460_left.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372928672838632) = box12112_21_gram461_run0 :=
  box12112_21_gram461_run0_eq

private def box12112_21_gram461_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram461_run0 0 0 2 3 (81124900543158) false).map Grid.toRows)
private def box12112_21_gram461_left : Option (Grid 12) := box12112_21_gram461_leftRows.map Grid.ofRows
private theorem box12112_21_gram461_left_eq : splitChild? row12112Orientation.signs box12112_21_gram461_run0 0 0 2 3 (81124900543158) false = box12112_21_gram461_left := by decide +kernel

private def box12112_21_gram461_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram461_run0 0 0 2 3 (81124900543158) true).map Grid.toRows)
private def box12112_21_gram461_right : Option (Grid 12) := box12112_21_gram461_rightRows.map Grid.ofRows
private theorem box12112_21_gram461_right_eq : splitChild? row12112Orientation.signs box12112_21_gram461_run0 0 0 2 3 (81124900543158) true = box12112_21_gram461_right := by decide +kernel

private def box12112_21_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram461_left.bind (run row12112Orientation.signs 13 0x21b7b1a5a19472837183b5636582538291825182863281322130))).map Grid.toRows)
private def box12112_21_gram462_run0 : Option (Grid 12) := box12112_21_gram462_run0Rows.map Grid.ofRows
private theorem box12112_21_gram462_run0_eq : (box12112_21_gram461_left.bind (run row12112Orientation.signs 13 0x21b7b1a5a19472837183b5636582538291825182863281322130)) = box12112_21_gram462_run0 := by decide +kernel

private theorem box12112_21_gram462_run : box12112_21_gram461_left.bind (run row12112Orientation.signs 13 0x21b7b1a5a19472837183b5636582538291825182863281322130) = box12112_21_gram462_run0 :=
  box12112_21_gram462_run0_eq

def box12112_21_gram462 : Tree 12 := .close 13 0x21b7b1a5a19472837183b5636582538291825182863281322130
private theorem box12112_21_gram462_checked : box12112_21_gram462.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram461_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram462_run (by decide +kernel)

private def box12112_21_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram461_right.bind (run row12112Orientation.signs 22 0xb762763272b1b271b1a5a19472837183b563b2636582538291825182b372b172863265328132713251322130))).map Grid.toRows)
private def box12112_21_gram463_run0 : Option (Grid 12) := box12112_21_gram463_run0Rows.map Grid.ofRows
private theorem box12112_21_gram463_run0_eq : (box12112_21_gram461_right.bind (run row12112Orientation.signs 22 0xb762763272b1b271b1a5a19472837183b563b2636582538291825182b372b172863265328132713251322130)) = box12112_21_gram463_run0 := by decide +kernel

private theorem box12112_21_gram463_run : box12112_21_gram461_right.bind (run row12112Orientation.signs 22 0xb762763272b1b271b1a5a19472837183b563b2636582538291825182b372b172863265328132713251322130) = box12112_21_gram463_run0 :=
  box12112_21_gram463_run0_eq

def box12112_21_gram463 : Tree 12 := .close 22 0xb762763272b1b271b1a5a19472837183b563b2636582538291825182b372b172863265328132713251322130
private theorem box12112_21_gram463_checked : box12112_21_gram463.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram461_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram463_run (by decide +kernel)

def box12112_21_gram461 : Tree 12 := .split 23 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372928672838632 2 3 (81124900543158) box12112_21_gram462 box12112_21_gram463
private theorem box12112_21_gram461_checked : box12112_21_gram461.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram460_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram461_run box12112_21_gram461_left_eq box12112_21_gram461_right_eq box12112_21_gram462_checked box12112_21_gram463_checked

private def box12112_21_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram460_right.bind (run row12112Orientation.signs 9 0x619491846483918243818421428586328132))).map Grid.toRows)
private def box12112_21_gram464_run0 : Option (Grid 12) := box12112_21_gram464_run0Rows.map Grid.ofRows
private theorem box12112_21_gram464_run0_eq : (box12112_21_gram460_right.bind (run row12112Orientation.signs 9 0x619491846483918243818421428586328132)) = box12112_21_gram464_run0 := by decide +kernel

private theorem box12112_21_gram464_run : box12112_21_gram460_right.bind (run row12112Orientation.signs 9 0x619491846483918243818421428586328132) = box12112_21_gram464_run0 :=
  box12112_21_gram464_run0_eq

def box12112_21_gram464 : Tree 12 := .close 9 0x619491846483918243818421428586328132
private theorem box12112_21_gram464_checked : box12112_21_gram464.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram460_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram464_run (by decide +kernel)

def box12112_21_gram460 : Tree 12 := .split 5 0xb276b165768386326132 2 8 (-82107188418115) box12112_21_gram461 box12112_21_gram464
private theorem box12112_21_gram460_checked : box12112_21_gram460.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram454_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram460_run box12112_21_gram460_left_eq box12112_21_gram460_right_eq box12112_21_gram461_checked box12112_21_gram464_checked

def box12112_21_gram454 : Tree 12 := .split 6 0x867376324210728351322130 3 6 (-17591877666999) box12112_21_gram455 box12112_21_gram460
private theorem box12112_21_gram454_checked : box12112_21_gram454.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram452_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram454_run box12112_21_gram454_left_eq box12112_21_gram454_right_eq box12112_21_gram455_checked box12112_21_gram460_checked

def box12112_21_gram452 : Tree 12 := .split 0 0x0 2 3 (73100000778758) box12112_21_gram453 box12112_21_gram454
private theorem box12112_21_gram452_checked : box12112_21_gram452.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram426_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram452_run box12112_21_gram452_left_eq box12112_21_gram452_right_eq box12112_21_gram453_checked box12112_21_gram454_checked

def box12112_21_gram426 : Tree 12 := .split 5 0x5120b263726350636532 2 8 (-93538505663266) box12112_21_gram427 box12112_21_gram452
theorem box12112_21_gram426_checked : box12112_21_gram426.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram425_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram426_run box12112_21_gram426_left_eq box12112_21_gram426_right_eq box12112_21_gram427_checked box12112_21_gram452_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
