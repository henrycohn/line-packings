module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.Bounds

/-! # Gram checks for row 12112 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_23_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram465_left.bind (run row12112Orientation.signs 4 0x5120726350636532))).map Grid.toRows)
private def box12112_23_gram466_run0 : Option (Grid 12) := box12112_23_gram466_run0Rows.map Grid.ofRows
private theorem box12112_23_gram466_run0_eq : (box12112_23_gram465_left.bind (run row12112Orientation.signs 4 0x5120726350636532)) = box12112_23_gram466_run0 := by decide +kernel

private theorem box12112_23_gram466_run : box12112_23_gram465_left.bind (run row12112Orientation.signs 4 0x5120726350636532) = box12112_23_gram466_run0 :=
  box12112_23_gram466_run0_eq

private def box12112_23_gram466_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram466_run0 0 0 2 8 (-94359057447180) false).map Grid.toRows)
private def box12112_23_gram466_left : Option (Grid 12) := box12112_23_gram466_leftRows.map Grid.ofRows
private theorem box12112_23_gram466_left_eq : splitChild? row12112Orientation.signs box12112_23_gram466_run0 0 0 2 8 (-94359057447180) false = box12112_23_gram466_left := by decide +kernel

private def box12112_23_gram466_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram466_run0 0 0 2 8 (-94359057447180) true).map Grid.toRows)
private def box12112_23_gram466_right : Option (Grid 12) := box12112_23_gram466_rightRows.map Grid.ofRows
private theorem box12112_23_gram466_right_eq : splitChild? row12112Orientation.signs box12112_23_gram466_run0 0 0 2 8 (-94359057447180) true = box12112_23_gram466_right := by decide +kernel

private theorem box12112_23_gram467_run : box12112_23_gram466_left.bind (run row12112Orientation.signs 0 0x0) = box12112_23_gram466_left :=
  run_from_zero row12112Orientation.signs 0 box12112_23_gram466_left

private def box12112_23_gram467_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram466_left 0 0 2 3 (73986708795910) false).map Grid.toRows)
private def box12112_23_gram467_left : Option (Grid 12) := box12112_23_gram467_leftRows.map Grid.ofRows
private theorem box12112_23_gram467_left_eq : splitChild? row12112Orientation.signs box12112_23_gram466_left 0 0 2 3 (73986708795910) false = box12112_23_gram467_left := by decide +kernel

private def box12112_23_gram467_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram466_left 0 0 2 3 (73986708795910) true).map Grid.toRows)
private def box12112_23_gram467_right : Option (Grid 12) := box12112_23_gram467_rightRows.map Grid.ofRows
private theorem box12112_23_gram467_right_eq : splitChild? row12112Orientation.signs box12112_23_gram466_left 0 0 2 3 (73986708795910) true = box12112_23_gram467_right := by decide +kernel

private def box12112_23_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram467_left.bind (run row12112Orientation.signs 5 0x867376327283b1622130))).map Grid.toRows)
private def box12112_23_gram468_run0 : Option (Grid 12) := box12112_23_gram468_run0Rows.map Grid.ofRows
private theorem box12112_23_gram468_run0_eq : (box12112_23_gram467_left.bind (run row12112Orientation.signs 5 0x867376327283b1622130)) = box12112_23_gram468_run0 := by decide +kernel

private theorem box12112_23_gram468_run : box12112_23_gram467_left.bind (run row12112Orientation.signs 5 0x867376327283b1622130) = box12112_23_gram468_run0 :=
  box12112_23_gram468_run0_eq

private def box12112_23_gram468_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram468_run0 0 0 3 6 (-16666236474296) false).map Grid.toRows)
private def box12112_23_gram468_left : Option (Grid 12) := box12112_23_gram468_leftRows.map Grid.ofRows
private theorem box12112_23_gram468_left_eq : splitChild? row12112Orientation.signs box12112_23_gram468_run0 0 0 3 6 (-16666236474296) false = box12112_23_gram468_left := by decide +kernel

private def box12112_23_gram468_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram468_run0 0 0 3 6 (-16666236474296) true).map Grid.toRows)
private def box12112_23_gram468_right : Option (Grid 12) := box12112_23_gram468_rightRows.map Grid.ofRows
private theorem box12112_23_gram468_right_eq : splitChild? row12112Orientation.signs box12112_23_gram468_run0 0 0 3 6 (-16666236474296) true = box12112_23_gram468_right := by decide +kernel

private def box12112_23_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram468_left.bind (run row12112Orientation.signs 4 0x8163863261326032))).map Grid.toRows)
private def box12112_23_gram469_run0 : Option (Grid 12) := box12112_23_gram469_run0Rows.map Grid.ofRows
private theorem box12112_23_gram469_run0_eq : (box12112_23_gram468_left.bind (run row12112Orientation.signs 4 0x8163863261326032)) = box12112_23_gram469_run0 := by decide +kernel

private theorem box12112_23_gram469_run : box12112_23_gram468_left.bind (run row12112Orientation.signs 4 0x8163863261326032) = box12112_23_gram469_run0 :=
  box12112_23_gram469_run0_eq

private def box12112_23_gram469_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram469_run0 0 0 2 8 (-105745263104633) false).map Grid.toRows)
private def box12112_23_gram469_left : Option (Grid 12) := box12112_23_gram469_leftRows.map Grid.ofRows
private theorem box12112_23_gram469_left_eq : splitChild? row12112Orientation.signs box12112_23_gram469_run0 0 0 2 8 (-105745263104633) false = box12112_23_gram469_left := by decide +kernel

private def box12112_23_gram469_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram469_run0 0 0 2 8 (-105745263104633) true).map Grid.toRows)
private def box12112_23_gram469_right : Option (Grid 12) := box12112_23_gram469_rightRows.map Grid.ofRows
private theorem box12112_23_gram469_right_eq : splitChild? row12112Orientation.signs box12112_23_gram469_run0 0 0 2 8 (-105745263104633) true = box12112_23_gram469_right := by decide +kernel

private def box12112_23_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram469_left.bind (run row12112Orientation.signs 16 0xb2639582b3729271b2639182b3729286b2767683728371838063538286328132))).map Grid.toRows)
private def box12112_23_gram470_run0 : Option (Grid 12) := box12112_23_gram470_run0Rows.map Grid.ofRows
private theorem box12112_23_gram470_run0_eq : (box12112_23_gram469_left.bind (run row12112Orientation.signs 16 0xb2639582b3729271b2639182b3729286b2767683728371838063538286328132)) = box12112_23_gram470_run0 := by decide +kernel

private theorem box12112_23_gram470_run : box12112_23_gram469_left.bind (run row12112Orientation.signs 16 0xb2639582b3729271b2639182b3729286b2767683728371838063538286328132) = box12112_23_gram470_run0 :=
  box12112_23_gram470_run0_eq

private def box12112_23_gram470_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram470_run0 0 0 2 3 (65995894580335) false).map Grid.toRows)
private def box12112_23_gram470_left : Option (Grid 12) := box12112_23_gram470_leftRows.map Grid.ofRows
private theorem box12112_23_gram470_left_eq : splitChild? row12112Orientation.signs box12112_23_gram470_run0 0 0 2 3 (65995894580335) false = box12112_23_gram470_left := by decide +kernel

private def box12112_23_gram470_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram470_run0 0 0 2 3 (65995894580335) true).map Grid.toRows)
private def box12112_23_gram470_right : Option (Grid 12) := box12112_23_gram470_rightRows.map Grid.ofRows
private theorem box12112_23_gram470_right_eq : splitChild? row12112Orientation.signs box12112_23_gram470_run0 0 0 2 3 (65995894580335) true = box12112_23_gram470_right := by decide +kernel

private def box12112_23_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram470_left.bind (run row12112Orientation.signs 17 0x21b7b1a5a1947283b563b2636582538291825182b372863265328132713251322130))).map Grid.toRows)
private def box12112_23_gram471_run0 : Option (Grid 12) := box12112_23_gram471_run0Rows.map Grid.ofRows
private theorem box12112_23_gram471_run0_eq : (box12112_23_gram470_left.bind (run row12112Orientation.signs 17 0x21b7b1a5a1947283b563b2636582538291825182b372863265328132713251322130)) = box12112_23_gram471_run0 := by decide +kernel

private theorem box12112_23_gram471_run : box12112_23_gram470_left.bind (run row12112Orientation.signs 17 0x21b7b1a5a1947283b563b2636582538291825182b372863265328132713251322130) = box12112_23_gram471_run0 :=
  box12112_23_gram471_run0_eq

def box12112_23_gram471 : Tree 12 := .close 17 0x21b7b1a5a1947283b563b2636582538291825182b372863265328132713251322130
private theorem box12112_23_gram471_checked : box12112_23_gram471.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram470_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram471_run (by decide +kernel)

private def box12112_23_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram470_right.bind (run row12112Orientation.signs 18 0x849184618690918061988196908691829082905286328132613280326032503292712130))).map Grid.toRows)
private def box12112_23_gram472_run0 : Option (Grid 12) := box12112_23_gram472_run0Rows.map Grid.ofRows
private theorem box12112_23_gram472_run0_eq : (box12112_23_gram470_right.bind (run row12112Orientation.signs 18 0x849184618690918061988196908691829082905286328132613280326032503292712130)) = box12112_23_gram472_run0 := by decide +kernel

private theorem box12112_23_gram472_run : box12112_23_gram470_right.bind (run row12112Orientation.signs 18 0x849184618690918061988196908691829082905286328132613280326032503292712130) = box12112_23_gram472_run0 :=
  box12112_23_gram472_run0_eq

def box12112_23_gram472 : Tree 12 := .close 18 0x849184618690918061988196908691829082905286328132613280326032503292712130
private theorem box12112_23_gram472_checked : box12112_23_gram472.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram470_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram472_run (by decide +kernel)

def box12112_23_gram470 : Tree 12 := .split 16 0xb2639582b3729271b2639182b3729286b2767683728371838063538286328132 2 3 (65995894580335) box12112_23_gram471 box12112_23_gram472
private theorem box12112_23_gram470_checked : box12112_23_gram470.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram469_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram470_run box12112_23_gram470_left_eq box12112_23_gram470_right_eq box12112_23_gram471_checked box12112_23_gram472_checked

private def box12112_23_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram469_right.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b372b263b372b263b376768372838632))).map Grid.toRows)
private def box12112_23_gram473_run0 : Option (Grid 12) := box12112_23_gram473_run0Rows.map Grid.ofRows
private theorem box12112_23_gram473_run0_eq : (box12112_23_gram469_right.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b372b263b372b263b376768372838632)) = box12112_23_gram473_run0 := by decide +kernel

private theorem box12112_23_gram473_run : box12112_23_gram469_right.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b372b263b372b263b376768372838632) = box12112_23_gram473_run0 :=
  box12112_23_gram473_run0_eq

private def box12112_23_gram473_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram473_run0 0 0 2 3 (65995894580335) false).map Grid.toRows)
private def box12112_23_gram473_left : Option (Grid 12) := box12112_23_gram473_leftRows.map Grid.ofRows
private theorem box12112_23_gram473_left_eq : splitChild? row12112Orientation.signs box12112_23_gram473_run0 0 0 2 3 (65995894580335) false = box12112_23_gram473_left := by decide +kernel

private def box12112_23_gram473_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram473_run0 0 0 2 3 (65995894580335) true).map Grid.toRows)
private def box12112_23_gram473_right : Option (Grid 12) := box12112_23_gram473_rightRows.map Grid.ofRows
private theorem box12112_23_gram473_right_eq : splitChild? row12112Orientation.signs box12112_23_gram473_run0 0 0 2 3 (65995894580335) true = box12112_23_gram473_right := by decide +kernel

private def box12112_23_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram473_left.bind (run row12112Orientation.signs 17 0x21b7b1a5a19472837183b563b2636582538291825182b37286326532813251322130))).map Grid.toRows)
private def box12112_23_gram474_run0 : Option (Grid 12) := box12112_23_gram474_run0Rows.map Grid.ofRows
private theorem box12112_23_gram474_run0_eq : (box12112_23_gram473_left.bind (run row12112Orientation.signs 17 0x21b7b1a5a19472837183b563b2636582538291825182b37286326532813251322130)) = box12112_23_gram474_run0 := by decide +kernel

private theorem box12112_23_gram474_run : box12112_23_gram473_left.bind (run row12112Orientation.signs 17 0x21b7b1a5a19472837183b563b2636582538291825182b37286326532813251322130) = box12112_23_gram474_run0 :=
  box12112_23_gram474_run0_eq

def box12112_23_gram474 : Tree 12 := .close 17 0x21b7b1a5a19472837183b563b2636582538291825182b37286326532813251322130
private theorem box12112_23_gram474_checked : box12112_23_gram474.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram473_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram474_run (by decide +kernel)

private def box12112_23_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram473_right.bind (run row12112Orientation.signs 21 0x217371b272b1b271b1a5a19472837183b563b2636582538291825182b37286326532b132813251322130))).map Grid.toRows)
private def box12112_23_gram475_run0 : Option (Grid 12) := box12112_23_gram475_run0Rows.map Grid.ofRows
private theorem box12112_23_gram475_run0_eq : (box12112_23_gram473_right.bind (run row12112Orientation.signs 21 0x217371b272b1b271b1a5a19472837183b563b2636582538291825182b37286326532b132813251322130)) = box12112_23_gram475_run0 := by decide +kernel

private theorem box12112_23_gram475_run : box12112_23_gram473_right.bind (run row12112Orientation.signs 21 0x217371b272b1b271b1a5a19472837183b563b2636582538291825182b37286326532b132813251322130) = box12112_23_gram475_run0 :=
  box12112_23_gram475_run0_eq

def box12112_23_gram475 : Tree 12 := .close 21 0x217371b272b1b271b1a5a19472837183b563b2636582538291825182b37286326532b132813251322130
private theorem box12112_23_gram475_checked : box12112_23_gram475.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram473_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram475_run (by decide +kernel)

def box12112_23_gram473 : Tree 12 := .split 13 0xb263b372b263b372b263b372b263b372b263b376768372838632 2 3 (65995894580335) box12112_23_gram474 box12112_23_gram475
private theorem box12112_23_gram473_checked : box12112_23_gram473.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram469_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram473_run box12112_23_gram473_left_eq box12112_23_gram473_right_eq box12112_23_gram474_checked box12112_23_gram475_checked

def box12112_23_gram469 : Tree 12 := .split 4 0x8163863261326032 2 8 (-105745263104633) box12112_23_gram470 box12112_23_gram473
private theorem box12112_23_gram469_checked : box12112_23_gram469.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram468_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram469_run box12112_23_gram469_left_eq box12112_23_gram469_right_eq box12112_23_gram470_checked box12112_23_gram473_checked

private def box12112_23_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram468_right.bind (run row12112Orientation.signs 6 0xb27676838163863286736132))).map Grid.toRows)
private def box12112_23_gram476_run0 : Option (Grid 12) := box12112_23_gram476_run0Rows.map Grid.ofRows
private theorem box12112_23_gram476_run0_eq : (box12112_23_gram468_right.bind (run row12112Orientation.signs 6 0xb27676838163863286736132)) = box12112_23_gram476_run0 := by decide +kernel

private theorem box12112_23_gram476_run : box12112_23_gram468_right.bind (run row12112Orientation.signs 6 0xb27676838163863286736132) = box12112_23_gram476_run0 :=
  box12112_23_gram476_run0_eq

private def box12112_23_gram476_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram476_run0 0 0 2 8 (-105745263104633) false).map Grid.toRows)
private def box12112_23_gram476_left : Option (Grid 12) := box12112_23_gram476_leftRows.map Grid.ofRows
private theorem box12112_23_gram476_left_eq : splitChild? row12112Orientation.signs box12112_23_gram476_run0 0 0 2 8 (-105745263104633) false = box12112_23_gram476_left := by decide +kernel

private def box12112_23_gram476_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram476_run0 0 0 2 8 (-105745263104633) true).map Grid.toRows)
private def box12112_23_gram476_right : Option (Grid 12) := box12112_23_gram476_rightRows.map Grid.ofRows
private theorem box12112_23_gram476_right_eq : splitChild? row12112Orientation.signs box12112_23_gram476_run0 0 0 2 8 (-105745263104633) true = box12112_23_gram476_right := by decide +kernel

private def box12112_23_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram476_left.bind (run row12112Orientation.signs 9 0xb263b372b263b372b263b3727283b263b372))).map Grid.toRows)
private def box12112_23_gram477_run0 : Option (Grid 12) := box12112_23_gram477_run0Rows.map Grid.ofRows
private theorem box12112_23_gram477_run0_eq : (box12112_23_gram476_left.bind (run row12112Orientation.signs 9 0xb263b372b263b372b263b3727283b263b372)) = box12112_23_gram477_run0 := by decide +kernel

private theorem box12112_23_gram477_run : box12112_23_gram476_left.bind (run row12112Orientation.signs 9 0xb263b372b263b372b263b3727283b263b372) = box12112_23_gram477_run0 :=
  box12112_23_gram477_run0_eq

private def box12112_23_gram477_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram477_run0 0 0 2 3 (65995894580335) false).map Grid.toRows)
private def box12112_23_gram477_left : Option (Grid 12) := box12112_23_gram477_leftRows.map Grid.ofRows
private theorem box12112_23_gram477_left_eq : splitChild? row12112Orientation.signs box12112_23_gram477_run0 0 0 2 3 (65995894580335) false = box12112_23_gram477_left := by decide +kernel

private def box12112_23_gram477_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram477_run0 0 0 2 3 (65995894580335) true).map Grid.toRows)
private def box12112_23_gram477_right : Option (Grid 12) := box12112_23_gram477_rightRows.map Grid.ofRows
private theorem box12112_23_gram477_right_eq : splitChild? row12112Orientation.signs box12112_23_gram477_run0 0 0 2 3 (65995894580335) true = box12112_23_gram477_right := by decide +kernel

private def box12112_23_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram477_left.bind (run row12112Orientation.signs 15 0x21b7b1a5a1947283b563b263658291825182b37286328132713251322130))).map Grid.toRows)
private def box12112_23_gram478_run0 : Option (Grid 12) := box12112_23_gram478_run0Rows.map Grid.ofRows
private theorem box12112_23_gram478_run0_eq : (box12112_23_gram477_left.bind (run row12112Orientation.signs 15 0x21b7b1a5a1947283b563b263658291825182b37286328132713251322130)) = box12112_23_gram478_run0 := by decide +kernel

private theorem box12112_23_gram478_run : box12112_23_gram477_left.bind (run row12112Orientation.signs 15 0x21b7b1a5a1947283b563b263658291825182b37286328132713251322130) = box12112_23_gram478_run0 :=
  box12112_23_gram478_run0_eq

def box12112_23_gram478 : Tree 12 := .close 15 0x21b7b1a5a1947283b563b263658291825182b37286328132713251322130
private theorem box12112_23_gram478_checked : box12112_23_gram478.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram477_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram478_run (by decide +kernel)

private def box12112_23_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram477_right.bind (run row12112Orientation.signs 19 0x21b7b1a5a19472839183b563b263658253825182b37293628632653281327132513292712130))).map Grid.toRows)
private def box12112_23_gram479_run0 : Option (Grid 12) := box12112_23_gram479_run0Rows.map Grid.ofRows
private theorem box12112_23_gram479_run0_eq : (box12112_23_gram477_right.bind (run row12112Orientation.signs 19 0x21b7b1a5a19472839183b563b263658253825182b37293628632653281327132513292712130)) = box12112_23_gram479_run0 := by decide +kernel

private theorem box12112_23_gram479_run : box12112_23_gram477_right.bind (run row12112Orientation.signs 19 0x21b7b1a5a19472839183b563b263658253825182b37293628632653281327132513292712130) = box12112_23_gram479_run0 :=
  box12112_23_gram479_run0_eq

def box12112_23_gram479 : Tree 12 := .close 19 0x21b7b1a5a19472839183b563b263658253825182b37293628632653281327132513292712130
private theorem box12112_23_gram479_checked : box12112_23_gram479.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram477_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram479_run (by decide +kernel)

def box12112_23_gram477 : Tree 12 := .split 9 0xb263b372b263b372b263b3727283b263b372 2 3 (65995894580335) box12112_23_gram478 box12112_23_gram479
private theorem box12112_23_gram477_checked : box12112_23_gram477.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram476_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram477_run box12112_23_gram477_left_eq box12112_23_gram477_right_eq box12112_23_gram478_checked box12112_23_gram479_checked

private def box12112_23_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram476_right.bind (run row12112Orientation.signs 6 0xb263b3727283b2635382b372))).map Grid.toRows)
private def box12112_23_gram480_run0 : Option (Grid 12) := box12112_23_gram480_run0Rows.map Grid.ofRows
private theorem box12112_23_gram480_run0_eq : (box12112_23_gram476_right.bind (run row12112Orientation.signs 6 0xb263b3727283b2635382b372)) = box12112_23_gram480_run0 := by decide +kernel

private theorem box12112_23_gram480_run : box12112_23_gram476_right.bind (run row12112Orientation.signs 6 0xb263b3727283b2635382b372) = box12112_23_gram480_run0 :=
  box12112_23_gram480_run0_eq

private def box12112_23_gram480_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram480_run0 0 0 2 3 (65995894580335) false).map Grid.toRows)
private def box12112_23_gram480_left : Option (Grid 12) := box12112_23_gram480_leftRows.map Grid.ofRows
private theorem box12112_23_gram480_left_eq : splitChild? row12112Orientation.signs box12112_23_gram480_run0 0 0 2 3 (65995894580335) false = box12112_23_gram480_left := by decide +kernel

private def box12112_23_gram480_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram480_run0 0 0 2 3 (65995894580335) true).map Grid.toRows)
private def box12112_23_gram480_right : Option (Grid 12) := box12112_23_gram480_rightRows.map Grid.ofRows
private theorem box12112_23_gram480_right_eq : splitChild? row12112Orientation.signs box12112_23_gram480_run0 0 0 2 3 (65995894580335) true = box12112_23_gram480_right := by decide +kernel

private def box12112_23_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram480_left.bind (run row12112Orientation.signs 13 0x21b7b1a5a194b563b26391825182b37265328132713251322130))).map Grid.toRows)
private def box12112_23_gram481_run0 : Option (Grid 12) := box12112_23_gram481_run0Rows.map Grid.ofRows
private theorem box12112_23_gram481_run0_eq : (box12112_23_gram480_left.bind (run row12112Orientation.signs 13 0x21b7b1a5a194b563b26391825182b37265328132713251322130)) = box12112_23_gram481_run0 := by decide +kernel

private theorem box12112_23_gram481_run : box12112_23_gram480_left.bind (run row12112Orientation.signs 13 0x21b7b1a5a194b563b26391825182b37265328132713251322130) = box12112_23_gram481_run0 :=
  box12112_23_gram481_run0_eq

def box12112_23_gram481 : Tree 12 := .close 13 0x21b7b1a5a194b563b26391825182b37265328132713251322130
private theorem box12112_23_gram481_checked : box12112_23_gram481.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram480_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram481_run (by decide +kernel)

private def box12112_23_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram480_right.bind (run row12112Orientation.signs 14 0x21b7b1a5a19472837183b563b26391825182b3726532813251322130))).map Grid.toRows)
private def box12112_23_gram482_run0 : Option (Grid 12) := box12112_23_gram482_run0Rows.map Grid.ofRows
private theorem box12112_23_gram482_run0_eq : (box12112_23_gram480_right.bind (run row12112Orientation.signs 14 0x21b7b1a5a19472837183b563b26391825182b3726532813251322130)) = box12112_23_gram482_run0 := by decide +kernel

private theorem box12112_23_gram482_run : box12112_23_gram480_right.bind (run row12112Orientation.signs 14 0x21b7b1a5a19472837183b563b26391825182b3726532813251322130) = box12112_23_gram482_run0 :=
  box12112_23_gram482_run0_eq

def box12112_23_gram482 : Tree 12 := .close 14 0x21b7b1a5a19472837183b563b26391825182b3726532813251322130
private theorem box12112_23_gram482_checked : box12112_23_gram482.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram480_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram482_run (by decide +kernel)

def box12112_23_gram480 : Tree 12 := .split 6 0xb263b3727283b2635382b372 2 3 (65995894580335) box12112_23_gram481 box12112_23_gram482
private theorem box12112_23_gram480_checked : box12112_23_gram480.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram476_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram480_run box12112_23_gram480_left_eq box12112_23_gram480_right_eq box12112_23_gram481_checked box12112_23_gram482_checked

def box12112_23_gram476 : Tree 12 := .split 6 0xb27676838163863286736132 2 8 (-105745263104633) box12112_23_gram477 box12112_23_gram480
private theorem box12112_23_gram476_checked : box12112_23_gram476.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram468_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram476_run box12112_23_gram476_left_eq box12112_23_gram476_right_eq box12112_23_gram477_checked box12112_23_gram480_checked

def box12112_23_gram468 : Tree 12 := .split 5 0x867376327283b1622130 3 6 (-16666236474296) box12112_23_gram469 box12112_23_gram476
private theorem box12112_23_gram468_checked : box12112_23_gram468.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram467_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram468_run box12112_23_gram468_left_eq box12112_23_gram468_right_eq box12112_23_gram469_checked box12112_23_gram476_checked

private def box12112_23_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram467_right.bind (run row12112Orientation.signs 4 0x9021927172832130))).map Grid.toRows)
private def box12112_23_gram483_run0 : Option (Grid 12) := box12112_23_gram483_run0Rows.map Grid.ofRows
private theorem box12112_23_gram483_run0_eq : (box12112_23_gram467_right.bind (run row12112Orientation.signs 4 0x9021927172832130)) = box12112_23_gram483_run0 := by decide +kernel

private theorem box12112_23_gram483_run : box12112_23_gram467_right.bind (run row12112Orientation.signs 4 0x9021927172832130) = box12112_23_gram483_run0 :=
  box12112_23_gram483_run0_eq

private def box12112_23_gram483_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram483_run0 0 0 3 6 (-16666236474296) false).map Grid.toRows)
private def box12112_23_gram483_left : Option (Grid 12) := box12112_23_gram483_leftRows.map Grid.ofRows
private theorem box12112_23_gram483_left_eq : splitChild? row12112Orientation.signs box12112_23_gram483_run0 0 0 3 6 (-16666236474296) false = box12112_23_gram483_left := by decide +kernel

private def box12112_23_gram483_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram483_run0 0 0 3 6 (-16666236474296) true).map Grid.toRows)
private def box12112_23_gram483_right : Option (Grid 12) := box12112_23_gram483_rightRows.map Grid.ofRows
private theorem box12112_23_gram483_right_eq : splitChild? row12112Orientation.signs box12112_23_gram483_run0 0 0 3 6 (-16666236474296) true = box12112_23_gram483_right := by decide +kernel

private def box12112_23_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram483_left.bind (run row12112Orientation.signs 5 0x86737263936261326032))).map Grid.toRows)
private def box12112_23_gram484_run0 : Option (Grid 12) := box12112_23_gram484_run0Rows.map Grid.ofRows
private theorem box12112_23_gram484_run0_eq : (box12112_23_gram483_left.bind (run row12112Orientation.signs 5 0x86737263936261326032)) = box12112_23_gram484_run0 := by decide +kernel

private theorem box12112_23_gram484_run : box12112_23_gram483_left.bind (run row12112Orientation.signs 5 0x86737263936261326032) = box12112_23_gram484_run0 :=
  box12112_23_gram484_run0_eq

private def box12112_23_gram484_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram484_run0 0 0 2 8 (-105745263104633) false).map Grid.toRows)
private def box12112_23_gram484_left : Option (Grid 12) := box12112_23_gram484_leftRows.map Grid.ofRows
private theorem box12112_23_gram484_left_eq : splitChild? row12112Orientation.signs box12112_23_gram484_run0 0 0 2 8 (-105745263104633) false = box12112_23_gram484_left := by decide +kernel

private def box12112_23_gram484_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram484_run0 0 0 2 8 (-105745263104633) true).map Grid.toRows)
private def box12112_23_gram484_right : Option (Grid 12) := box12112_23_gram484_rightRows.map Grid.ofRows
private theorem box12112_23_gram484_right_eq : splitChild? row12112Orientation.signs box12112_23_gram484_run0 0 0 2 8 (-105745263104633) true = box12112_23_gram484_right := by decide +kernel

private def box12112_23_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram484_left.bind (run row12112Orientation.signs 7 0x8296928686329271728391838132))).map Grid.toRows)
private def box12112_23_gram485_run0 : Option (Grid 12) := box12112_23_gram485_run0Rows.map Grid.ofRows
private theorem box12112_23_gram485_run0_eq : (box12112_23_gram484_left.bind (run row12112Orientation.signs 7 0x8296928686329271728391838132)) = box12112_23_gram485_run0 := by decide +kernel

private theorem box12112_23_gram485_run : box12112_23_gram484_left.bind (run row12112Orientation.signs 7 0x8296928686329271728391838132) = box12112_23_gram485_run0 :=
  box12112_23_gram485_run0_eq

def box12112_23_gram485 : Tree 12 := .close 7 0x8296928686329271728391838132
private theorem box12112_23_gram485_checked : box12112_23_gram485.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram484_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram485_run (by decide +kernel)

private def box12112_23_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram484_right.bind (run row12112Orientation.signs 32 0x846242818461425186908490648061985496908680636582956284919071869090659582918250829052803292719071928680639182863281328673815276326532713251327032503272835382))).map Grid.toRows)
private def box12112_23_gram486_run0 : Option (Grid 12) := box12112_23_gram486_run0Rows.map Grid.ofRows
private theorem box12112_23_gram486_run0_eq : (box12112_23_gram484_right.bind (run row12112Orientation.signs 32 0x846242818461425186908490648061985496908680636582956284919071869090659582918250829052803292719071928680639182863281328673815276326532713251327032503272835382)) = box12112_23_gram486_run0 := by decide +kernel

private def box12112_23_gram486_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram486_run0.bind (run row12112Orientation.signs 7 0x8462428184614251869084906480))).map Grid.toRows)
private def box12112_23_gram486_run32 : Option (Grid 12) := box12112_23_gram486_run32Rows.map Grid.ofRows
private theorem box12112_23_gram486_run32_eq : (box12112_23_gram486_run0.bind (run row12112Orientation.signs 7 0x8462428184614251869084906480)) = box12112_23_gram486_run32 := by decide +kernel

private theorem box12112_23_gram486_run : box12112_23_gram484_right.bind (run row12112Orientation.signs 39 0x846242818461425186908490648061985496908680636582956284919071869090659582918250829052803292719071928680639182863281328673815276326532713251327032503272835382) = box12112_23_gram486_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0x846242818461425186908490648061985496908680636582956284919071869090659582918250829052803292719071928680639182863281328673815276326532713251327032503272835382 box12112_23_gram486_run0_eq (box12112_23_gram486_run32_eq)

def box12112_23_gram486 : Tree 12 := .close 39 0x846242818461425186908490648061985496908680636582956284919071869090659582918250829052803292719071928680639182863281328673815276326532713251327032503272835382
private theorem box12112_23_gram486_checked : box12112_23_gram486.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram484_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram486_run (by decide +kernel)

def box12112_23_gram484 : Tree 12 := .split 5 0x86737263936261326032 2 8 (-105745263104633) box12112_23_gram485 box12112_23_gram486
private theorem box12112_23_gram484_checked : box12112_23_gram484.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram483_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram484_run box12112_23_gram484_left_eq box12112_23_gram484_right_eq box12112_23_gram485_checked box12112_23_gram486_checked

private def box12112_23_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram483_right.bind (run row12112Orientation.signs 2 0x72636032))).map Grid.toRows)
private def box12112_23_gram487_run0 : Option (Grid 12) := box12112_23_gram487_run0Rows.map Grid.ofRows
private theorem box12112_23_gram487_run0_eq : (box12112_23_gram483_right.bind (run row12112Orientation.signs 2 0x72636032)) = box12112_23_gram487_run0 := by decide +kernel

private theorem box12112_23_gram487_run : box12112_23_gram483_right.bind (run row12112Orientation.signs 2 0x72636032) = box12112_23_gram487_run0 :=
  box12112_23_gram487_run0_eq

private def box12112_23_gram487_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram487_run0 0 0 2 8 (-105745263104633) false).map Grid.toRows)
private def box12112_23_gram487_left : Option (Grid 12) := box12112_23_gram487_leftRows.map Grid.ofRows
private theorem box12112_23_gram487_left_eq : splitChild? row12112Orientation.signs box12112_23_gram487_run0 0 0 2 8 (-105745263104633) false = box12112_23_gram487_left := by decide +kernel

private def box12112_23_gram487_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram487_run0 0 0 2 8 (-105745263104633) true).map Grid.toRows)
private def box12112_23_gram487_right : Option (Grid 12) := box12112_23_gram487_rightRows.map Grid.ofRows
private theorem box12112_23_gram487_right_eq : splitChild? row12112Orientation.signs box12112_23_gram487_run0 0 0 2 8 (-105745263104633) true = box12112_23_gram487_right := by decide +kernel

private def box12112_23_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram487_left.bind (run row12112Orientation.signs 7 0x9071918370639362768386328132))).map Grid.toRows)
private def box12112_23_gram488_run0 : Option (Grid 12) := box12112_23_gram488_run0Rows.map Grid.ofRows
private theorem box12112_23_gram488_run0_eq : (box12112_23_gram487_left.bind (run row12112Orientation.signs 7 0x9071918370639362768386328132)) = box12112_23_gram488_run0 := by decide +kernel

private theorem box12112_23_gram488_run : box12112_23_gram487_left.bind (run row12112Orientation.signs 7 0x9071918370639362768386328132) = box12112_23_gram488_run0 :=
  box12112_23_gram488_run0_eq

private def box12112_23_gram488_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram488_run0 0 0 2 3 (81977523011485) false).map Grid.toRows)
private def box12112_23_gram488_left : Option (Grid 12) := box12112_23_gram488_leftRows.map Grid.ofRows
private theorem box12112_23_gram488_left_eq : splitChild? row12112Orientation.signs box12112_23_gram488_run0 0 0 2 3 (81977523011485) false = box12112_23_gram488_left := by decide +kernel

private def box12112_23_gram488_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram488_run0 0 0 2 3 (81977523011485) true).map Grid.toRows)
private def box12112_23_gram488_right : Option (Grid 12) := box12112_23_gram488_rightRows.map Grid.ofRows
private theorem box12112_23_gram488_right_eq : splitChild? row12112Orientation.signs box12112_23_gram488_run0 0 0 2 3 (81977523011485) true = box12112_23_gram488_right := by decide +kernel

private def box12112_23_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram488_left.bind (run row12112Orientation.signs 17 0x98628632829692869271869072839183718390628652815265328132513260322130))).map Grid.toRows)
private def box12112_23_gram489_run0 : Option (Grid 12) := box12112_23_gram489_run0Rows.map Grid.ofRows
private theorem box12112_23_gram489_run0_eq : (box12112_23_gram488_left.bind (run row12112Orientation.signs 17 0x98628632829692869271869072839183718390628652815265328132513260322130)) = box12112_23_gram489_run0 := by decide +kernel

private theorem box12112_23_gram489_run : box12112_23_gram488_left.bind (run row12112Orientation.signs 17 0x98628632829692869271869072839183718390628652815265328132513260322130) = box12112_23_gram489_run0 :=
  box12112_23_gram489_run0_eq

def box12112_23_gram489 : Tree 12 := .close 17 0x98628632829692869271869072839183718390628652815265328132513260322130
private theorem box12112_23_gram489_checked : box12112_23_gram489.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram488_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram489_run (by decide +kernel)

private def box12112_23_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram488_right.bind (run row12112Orientation.signs 4 0x8296863292712130))).map Grid.toRows)
private def box12112_23_gram490_run0 : Option (Grid 12) := box12112_23_gram490_run0Rows.map Grid.ofRows
private theorem box12112_23_gram490_run0_eq : (box12112_23_gram488_right.bind (run row12112Orientation.signs 4 0x8296863292712130)) = box12112_23_gram490_run0 := by decide +kernel

private theorem box12112_23_gram490_run : box12112_23_gram488_right.bind (run row12112Orientation.signs 4 0x8296863292712130) = box12112_23_gram490_run0 :=
  box12112_23_gram490_run0_eq

def box12112_23_gram490 : Tree 12 := .close 4 0x8296863292712130
private theorem box12112_23_gram490_checked : box12112_23_gram490.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram488_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram490_run (by decide +kernel)

def box12112_23_gram488 : Tree 12 := .split 7 0x9071918370639362768386328132 2 3 (81977523011485) box12112_23_gram489 box12112_23_gram490
private theorem box12112_23_gram488_checked : box12112_23_gram488.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram487_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram488_run box12112_23_gram488_left_eq box12112_23_gram488_right_eq box12112_23_gram489_checked box12112_23_gram490_checked

private def box12112_23_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram487_right.bind (run row12112Orientation.signs 28 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b2639286b376b1657683863286738173763265327132513272835382))).map Grid.toRows)
private def box12112_23_gram491_run0 : Option (Grid 12) := box12112_23_gram491_run0Rows.map Grid.ofRows
private theorem box12112_23_gram491_run0_eq : (box12112_23_gram487_right.bind (run row12112Orientation.signs 28 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b2639286b376b1657683863286738173763265327132513272835382)) = box12112_23_gram491_run0 := by decide +kernel

private theorem box12112_23_gram491_run : box12112_23_gram487_right.bind (run row12112Orientation.signs 28 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b2639286b376b1657683863286738173763265327132513272835382) = box12112_23_gram491_run0 :=
  box12112_23_gram491_run0_eq

private def box12112_23_gram491_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram491_run0 0 0 2 3 (81977523011485) false).map Grid.toRows)
private def box12112_23_gram491_left : Option (Grid 12) := box12112_23_gram491_leftRows.map Grid.ofRows
private theorem box12112_23_gram491_left_eq : splitChild? row12112Orientation.signs box12112_23_gram491_run0 0 0 2 3 (81977523011485) false = box12112_23_gram491_left := by decide +kernel

private def box12112_23_gram491_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram491_run0 0 0 2 3 (81977523011485) true).map Grid.toRows)
private def box12112_23_gram491_right : Option (Grid 12) := box12112_23_gram491_rightRows.map Grid.ofRows
private theorem box12112_23_gram491_right_eq : splitChild? row12112Orientation.signs box12112_23_gram491_run0 0 0 2 3 (81977523011485) true = box12112_23_gram491_right := by decide +kernel

private def box12112_23_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram491_left.bind (run row12112Orientation.signs 23 0xb1a5a194b563a9829182b372b172653271329271a2519286a1947283b263538291825182b3728632813271322130))).map Grid.toRows)
private def box12112_23_gram492_run0 : Option (Grid 12) := box12112_23_gram492_run0Rows.map Grid.ofRows
private theorem box12112_23_gram492_run0_eq : (box12112_23_gram491_left.bind (run row12112Orientation.signs 23 0xb1a5a194b563a9829182b372b172653271329271a2519286a1947283b263538291825182b3728632813271322130)) = box12112_23_gram492_run0 := by decide +kernel

private theorem box12112_23_gram492_run : box12112_23_gram491_left.bind (run row12112Orientation.signs 23 0xb1a5a194b563a9829182b372b172653271329271a2519286a1947283b263538291825182b3728632813271322130) = box12112_23_gram492_run0 :=
  box12112_23_gram492_run0_eq

def box12112_23_gram492 : Tree 12 := .close 23 0xb1a5a194b563a9829182b372b172653271329271a2519286a1947283b263538291825182b3728632813271322130
private theorem box12112_23_gram492_checked : box12112_23_gram492.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram491_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram492_run (by decide +kernel)

private def box12112_23_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram491_right.bind (run row12112Orientation.signs 32 0xb1a5a1949183b563b1635163a953658293825382b372b17295629362a35286326132513292613261a25163216198a3b79286a19472839183b2635182b372936286326532813261322130))).map Grid.toRows)
private def box12112_23_gram493_run0 : Option (Grid 12) := box12112_23_gram493_run0Rows.map Grid.ofRows
private theorem box12112_23_gram493_run0_eq : (box12112_23_gram491_right.bind (run row12112Orientation.signs 32 0xb1a5a1949183b563b1635163a953658293825382b372b17295629362a35286326132513292613261a25163216198a3b79286a19472839183b2635182b372936286326532813261322130)) = box12112_23_gram493_run0 := by decide +kernel

private def box12112_23_gram493_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram493_run0.bind (run row12112Orientation.signs 5 0xb1a5a1949183b563b163))).map Grid.toRows)
private def box12112_23_gram493_run32 : Option (Grid 12) := box12112_23_gram493_run32Rows.map Grid.ofRows
private theorem box12112_23_gram493_run32_eq : (box12112_23_gram493_run0.bind (run row12112Orientation.signs 5 0xb1a5a1949183b563b163)) = box12112_23_gram493_run32 := by decide +kernel

private theorem box12112_23_gram493_run : box12112_23_gram491_right.bind (run row12112Orientation.signs 37 0xb1a5a1949183b563b1635163a953658293825382b372b17295629362a35286326132513292613261a25163216198a3b79286a19472839183b2635182b372936286326532813261322130) = box12112_23_gram493_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0xb1a5a1949183b563b1635163a953658293825382b372b17295629362a35286326132513292613261a25163216198a3b79286a19472839183b2635182b372936286326532813261322130 box12112_23_gram493_run0_eq (box12112_23_gram493_run32_eq)

def box12112_23_gram493 : Tree 12 := .close 37 0xb1a5a1949183b563b1635163a953658293825382b372b17295629362a35286326132513292613261a25163216198a3b79286a19472839183b2635182b372936286326532813261322130
private theorem box12112_23_gram493_checked : box12112_23_gram493.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram491_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram493_run (by decide +kernel)

def box12112_23_gram491 : Tree 12 := .split 28 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b2639286b376b1657683863286738173763265327132513272835382 2 3 (81977523011485) box12112_23_gram492 box12112_23_gram493
private theorem box12112_23_gram491_checked : box12112_23_gram491.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram487_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram491_run box12112_23_gram491_left_eq box12112_23_gram491_right_eq box12112_23_gram492_checked box12112_23_gram493_checked

def box12112_23_gram487 : Tree 12 := .split 2 0x72636032 2 8 (-105745263104633) box12112_23_gram488 box12112_23_gram491
private theorem box12112_23_gram487_checked : box12112_23_gram487.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram483_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram487_run box12112_23_gram487_left_eq box12112_23_gram487_right_eq box12112_23_gram488_checked box12112_23_gram491_checked

def box12112_23_gram483 : Tree 12 := .split 4 0x9021927172832130 3 6 (-16666236474296) box12112_23_gram484 box12112_23_gram487
private theorem box12112_23_gram483_checked : box12112_23_gram483.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram467_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram483_run box12112_23_gram483_left_eq box12112_23_gram483_right_eq box12112_23_gram484_checked box12112_23_gram487_checked

def box12112_23_gram467 : Tree 12 := .split 0 0x0 2 3 (73986708795910) box12112_23_gram468 box12112_23_gram483
private theorem box12112_23_gram467_checked : box12112_23_gram467.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram466_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram467_run box12112_23_gram467_left_eq box12112_23_gram467_right_eq box12112_23_gram468_checked box12112_23_gram483_checked

private theorem box12112_23_gram494_run : box12112_23_gram466_right.bind (run row12112Orientation.signs 0 0x0) = box12112_23_gram466_right :=
  run_from_zero row12112Orientation.signs 0 box12112_23_gram466_right

private def box12112_23_gram494_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram466_right 0 0 2 3 (73986708795910) false).map Grid.toRows)
private def box12112_23_gram494_left : Option (Grid 12) := box12112_23_gram494_leftRows.map Grid.ofRows
private theorem box12112_23_gram494_left_eq : splitChild? row12112Orientation.signs box12112_23_gram466_right 0 0 2 3 (73986708795910) false = box12112_23_gram494_left := by decide +kernel

private def box12112_23_gram494_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram466_right 0 0 2 3 (73986708795910) true).map Grid.toRows)
private def box12112_23_gram494_right : Option (Grid 12) := box12112_23_gram494_rightRows.map Grid.ofRows
private theorem box12112_23_gram494_right_eq : splitChild? row12112Orientation.signs box12112_23_gram466_right 0 0 2 3 (73986708795910) true = box12112_23_gram494_right := by decide +kernel

private def box12112_23_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram494_left.bind (run row12112Orientation.signs 31 0xb387b832b873b263b387b873b832b387b263b832b387b873b263b832b387b873b863b263b387b873b863b372b263b372b276768386327283865265322130))).map Grid.toRows)
private def box12112_23_gram495_run0 : Option (Grid 12) := box12112_23_gram495_run0Rows.map Grid.ofRows
private theorem box12112_23_gram495_run0_eq : (box12112_23_gram494_left.bind (run row12112Orientation.signs 31 0xb387b832b873b263b387b873b832b387b263b832b387b873b263b832b387b873b863b263b387b873b863b372b263b372b276768386327283865265322130)) = box12112_23_gram495_run0 := by decide +kernel

private theorem box12112_23_gram495_run : box12112_23_gram494_left.bind (run row12112Orientation.signs 31 0xb387b832b873b263b387b873b832b387b263b832b387b873b263b832b387b873b863b263b387b873b863b372b263b372b276768386327283865265322130) = box12112_23_gram495_run0 :=
  box12112_23_gram495_run0_eq

private def box12112_23_gram495_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram495_run0 0 0 3 6 (-16666236474296) false).map Grid.toRows)
private def box12112_23_gram495_left : Option (Grid 12) := box12112_23_gram495_leftRows.map Grid.ofRows
private theorem box12112_23_gram495_left_eq : splitChild? row12112Orientation.signs box12112_23_gram495_run0 0 0 3 6 (-16666236474296) false = box12112_23_gram495_left := by decide +kernel

private def box12112_23_gram495_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram495_run0 0 0 3 6 (-16666236474296) true).map Grid.toRows)
private def box12112_23_gram495_right : Option (Grid 12) := box12112_23_gram495_rightRows.map Grid.ofRows
private theorem box12112_23_gram495_right_eq : splitChild? row12112Orientation.signs box12112_23_gram495_run0 0 0 3 6 (-16666236474296) true = box12112_23_gram495_right := by decide +kernel

private def box12112_23_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram495_left.bind (run row12112Orientation.signs 8 0x819491828461928686b3b87381326132))).map Grid.toRows)
private def box12112_23_gram496_run0 : Option (Grid 12) := box12112_23_gram496_run0Rows.map Grid.ofRows
private theorem box12112_23_gram496_run0_eq : (box12112_23_gram495_left.bind (run row12112Orientation.signs 8 0x819491828461928686b3b87381326132)) = box12112_23_gram496_run0 := by decide +kernel

private theorem box12112_23_gram496_run : box12112_23_gram495_left.bind (run row12112Orientation.signs 8 0x819491828461928686b3b87381326132) = box12112_23_gram496_run0 :=
  box12112_23_gram496_run0_eq

def box12112_23_gram496 : Tree 12 := .close 8 0x819491828461928686b3b87381326132
private theorem box12112_23_gram496_checked : box12112_23_gram496.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram495_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram496_run (by decide +kernel)

private def box12112_23_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram495_right.bind (run row12112Orientation.signs 12 0x819491828461928686b382b3b873b2638163863281326132))).map Grid.toRows)
private def box12112_23_gram497_run0 : Option (Grid 12) := box12112_23_gram497_run0Rows.map Grid.ofRows
private theorem box12112_23_gram497_run0_eq : (box12112_23_gram495_right.bind (run row12112Orientation.signs 12 0x819491828461928686b382b3b873b2638163863281326132)) = box12112_23_gram497_run0 := by decide +kernel

private theorem box12112_23_gram497_run : box12112_23_gram495_right.bind (run row12112Orientation.signs 12 0x819491828461928686b382b3b873b2638163863281326132) = box12112_23_gram497_run0 :=
  box12112_23_gram497_run0_eq

def box12112_23_gram497 : Tree 12 := .close 12 0x819491828461928686b382b3b873b2638163863281326132
private theorem box12112_23_gram497_checked : box12112_23_gram497.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram495_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram497_run (by decide +kernel)

def box12112_23_gram495 : Tree 12 := .split 31 0xb387b832b873b263b387b873b832b387b263b832b387b873b263b832b387b873b863b263b387b873b863b372b263b372b276768386327283865265322130 3 6 (-16666236474296) box12112_23_gram496 box12112_23_gram497
private theorem box12112_23_gram495_checked : box12112_23_gram495.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram494_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram495_run box12112_23_gram495_left_eq box12112_23_gram495_right_eq box12112_23_gram496_checked box12112_23_gram497_checked

private def box12112_23_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram494_right.bind (run row12112Orientation.signs 7 0x8673763242107283b16261322130))).map Grid.toRows)
private def box12112_23_gram498_run0 : Option (Grid 12) := box12112_23_gram498_run0Rows.map Grid.ofRows
private theorem box12112_23_gram498_run0_eq : (box12112_23_gram494_right.bind (run row12112Orientation.signs 7 0x8673763242107283b16261322130)) = box12112_23_gram498_run0 := by decide +kernel

private theorem box12112_23_gram498_run : box12112_23_gram494_right.bind (run row12112Orientation.signs 7 0x8673763242107283b16261322130) = box12112_23_gram498_run0 :=
  box12112_23_gram498_run0_eq

private def box12112_23_gram498_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram498_run0 0 0 3 6 (-16666236474296) false).map Grid.toRows)
private def box12112_23_gram498_left : Option (Grid 12) := box12112_23_gram498_leftRows.map Grid.ofRows
private theorem box12112_23_gram498_left_eq : splitChild? row12112Orientation.signs box12112_23_gram498_run0 0 0 3 6 (-16666236474296) false = box12112_23_gram498_left := by decide +kernel

private def box12112_23_gram498_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram498_run0 0 0 3 6 (-16666236474296) true).map Grid.toRows)
private def box12112_23_gram498_right : Option (Grid 12) := box12112_23_gram498_rightRows.map Grid.ofRows
private theorem box12112_23_gram498_right_eq : splitChild? row12112Orientation.signs box12112_23_gram498_run0 0 0 3 6 (-16666236474296) true = box12112_23_gram498_right := by decide +kernel

private theorem box12112_23_gram499_run : box12112_23_gram498_left.bind (run row12112Orientation.signs 0 0x0) = box12112_23_gram498_left :=
  run_from_zero row12112Orientation.signs 0 box12112_23_gram498_left

private def box12112_23_gram499_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram498_left 0 0 2 8 (-82972851789727) false).map Grid.toRows)
private def box12112_23_gram499_left : Option (Grid 12) := box12112_23_gram499_leftRows.map Grid.ofRows
private theorem box12112_23_gram499_left_eq : splitChild? row12112Orientation.signs box12112_23_gram498_left 0 0 2 8 (-82972851789727) false = box12112_23_gram499_left := by decide +kernel

private def box12112_23_gram499_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram498_left 0 0 2 8 (-82972851789727) true).map Grid.toRows)
private def box12112_23_gram499_right : Option (Grid 12) := box12112_23_gram499_rightRows.map Grid.ofRows
private theorem box12112_23_gram499_right_eq : splitChild? row12112Orientation.signs box12112_23_gram498_left 0 0 2 8 (-82972851789727) true = box12112_23_gram499_right := by decide +kernel

private def box12112_23_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram499_left.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b2639286b3767683728365828632))).map Grid.toRows)
private def box12112_23_gram500_run0 : Option (Grid 12) := box12112_23_gram500_run0Rows.map Grid.ofRows
private theorem box12112_23_gram500_run0_eq : (box12112_23_gram499_left.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b2639286b3767683728365828632)) = box12112_23_gram500_run0 := by decide +kernel

private theorem box12112_23_gram500_run : box12112_23_gram499_left.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b2639286b3767683728365828632) = box12112_23_gram500_run0 :=
  box12112_23_gram500_run0_eq

private def box12112_23_gram500_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram500_run0 0 0 2 3 (81977523011485) false).map Grid.toRows)
private def box12112_23_gram500_left : Option (Grid 12) := box12112_23_gram500_leftRows.map Grid.ofRows
private theorem box12112_23_gram500_left_eq : splitChild? row12112Orientation.signs box12112_23_gram500_run0 0 0 2 3 (81977523011485) false = box12112_23_gram500_left := by decide +kernel

private def box12112_23_gram500_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram500_run0 0 0 2 3 (81977523011485) true).map Grid.toRows)
private def box12112_23_gram500_right : Option (Grid 12) := box12112_23_gram500_rightRows.map Grid.ofRows
private theorem box12112_23_gram500_right_eq : splitChild? row12112Orientation.signs box12112_23_gram500_run0 0 0 2 3 (81977523011485) true = box12112_23_gram500_right := by decide +kernel

private def box12112_23_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram500_left.bind (run row12112Orientation.signs 24 0xb273b263b372b36272b1b271b1a5a19472837183b563b2636582538291825182b372b172863265328132713251322130))).map Grid.toRows)
private def box12112_23_gram501_run0 : Option (Grid 12) := box12112_23_gram501_run0Rows.map Grid.ofRows
private theorem box12112_23_gram501_run0_eq : (box12112_23_gram500_left.bind (run row12112Orientation.signs 24 0xb273b263b372b36272b1b271b1a5a19472837183b563b2636582538291825182b372b172863265328132713251322130)) = box12112_23_gram501_run0 := by decide +kernel

private theorem box12112_23_gram501_run : box12112_23_gram500_left.bind (run row12112Orientation.signs 24 0xb273b263b372b36272b1b271b1a5a19472837183b563b2636582538291825182b372b172863265328132713251322130) = box12112_23_gram501_run0 :=
  box12112_23_gram501_run0_eq

def box12112_23_gram501 : Tree 12 := .close 24 0xb273b263b372b36272b1b271b1a5a19472837183b563b2636582538291825182b372b172863265328132713251322130
private theorem box12112_23_gram501_checked : box12112_23_gram501.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram500_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram501_run (by decide +kernel)

private def box12112_23_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram500_right.bind (run row12112Orientation.signs 20 0x86546483869284914381927184615461619892867283718391825182863265328132613251322130))).map Grid.toRows)
private def box12112_23_gram502_run0 : Option (Grid 12) := box12112_23_gram502_run0Rows.map Grid.ofRows
private theorem box12112_23_gram502_run0_eq : (box12112_23_gram500_right.bind (run row12112Orientation.signs 20 0x86546483869284914381927184615461619892867283718391825182863265328132613251322130)) = box12112_23_gram502_run0 := by decide +kernel

private theorem box12112_23_gram502_run : box12112_23_gram500_right.bind (run row12112Orientation.signs 20 0x86546483869284914381927184615461619892867283718391825182863265328132613251322130) = box12112_23_gram502_run0 :=
  box12112_23_gram502_run0_eq

def box12112_23_gram502 : Tree 12 := .close 20 0x86546483869284914381927184615461619892867283718391825182863265328132613251322130
private theorem box12112_23_gram502_checked : box12112_23_gram502.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram500_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram502_run (by decide +kernel)

def box12112_23_gram500 : Tree 12 := .split 21 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b2639286b3767683728365828632 2 3 (81977523011485) box12112_23_gram501 box12112_23_gram502
private theorem box12112_23_gram500_checked : box12112_23_gram500.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram499_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram500_run box12112_23_gram500_left_eq box12112_23_gram500_right_eq box12112_23_gram501_checked box12112_23_gram502_checked

private def box12112_23_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram499_right.bind (run row12112Orientation.signs 5 0x81948421428591828132))).map Grid.toRows)
private def box12112_23_gram503_run0 : Option (Grid 12) := box12112_23_gram503_run0Rows.map Grid.ofRows
private theorem box12112_23_gram503_run0_eq : (box12112_23_gram499_right.bind (run row12112Orientation.signs 5 0x81948421428591828132)) = box12112_23_gram503_run0 := by decide +kernel

private theorem box12112_23_gram503_run : box12112_23_gram499_right.bind (run row12112Orientation.signs 5 0x81948421428591828132) = box12112_23_gram503_run0 :=
  box12112_23_gram503_run0_eq

def box12112_23_gram503 : Tree 12 := .close 5 0x81948421428591828132
private theorem box12112_23_gram503_checked : box12112_23_gram503.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram499_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram503_run (by decide +kernel)

def box12112_23_gram499 : Tree 12 := .split 0 0x0 2 8 (-82972851789727) box12112_23_gram500 box12112_23_gram503
private theorem box12112_23_gram499_checked : box12112_23_gram499.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram498_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram499_run box12112_23_gram499_left_eq box12112_23_gram499_right_eq box12112_23_gram500_checked box12112_23_gram503_checked

private def box12112_23_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram498_right.bind (run row12112Orientation.signs 3 0xb37676838632))).map Grid.toRows)
private def box12112_23_gram504_run0 : Option (Grid 12) := box12112_23_gram504_run0Rows.map Grid.ofRows
private theorem box12112_23_gram504_run0_eq : (box12112_23_gram498_right.bind (run row12112Orientation.signs 3 0xb37676838632)) = box12112_23_gram504_run0 := by decide +kernel

private theorem box12112_23_gram504_run : box12112_23_gram498_right.bind (run row12112Orientation.signs 3 0xb37676838632) = box12112_23_gram504_run0 :=
  box12112_23_gram504_run0_eq

private def box12112_23_gram504_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram504_run0 0 0 2 8 (-82972851789727) false).map Grid.toRows)
private def box12112_23_gram504_left : Option (Grid 12) := box12112_23_gram504_leftRows.map Grid.ofRows
private theorem box12112_23_gram504_left_eq : splitChild? row12112Orientation.signs box12112_23_gram504_run0 0 0 2 8 (-82972851789727) false = box12112_23_gram504_left := by decide +kernel

private def box12112_23_gram504_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram504_run0 0 0 2 8 (-82972851789727) true).map Grid.toRows)
private def box12112_23_gram504_right : Option (Grid 12) := box12112_23_gram504_rightRows.map Grid.ofRows
private theorem box12112_23_gram504_right_eq : splitChild? row12112Orientation.signs box12112_23_gram504_run0 0 0 2 8 (-82972851789727) true = box12112_23_gram504_right := by decide +kernel

private def box12112_23_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram504_left.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b372b263b372b263b37292867283b2638632))).map Grid.toRows)
private def box12112_23_gram505_run0 : Option (Grid 12) := box12112_23_gram505_run0Rows.map Grid.ofRows
private theorem box12112_23_gram505_run0_eq : (box12112_23_gram504_left.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b372b263b372b263b37292867283b2638632)) = box12112_23_gram505_run0 := by decide +kernel

private theorem box12112_23_gram505_run : box12112_23_gram504_left.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b372b263b372b263b37292867283b2638632) = box12112_23_gram505_run0 :=
  box12112_23_gram505_run0_eq

private def box12112_23_gram505_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram505_run0 0 0 2 3 (81977523011485) false).map Grid.toRows)
private def box12112_23_gram505_left : Option (Grid 12) := box12112_23_gram505_leftRows.map Grid.ofRows
private theorem box12112_23_gram505_left_eq : splitChild? row12112Orientation.signs box12112_23_gram505_run0 0 0 2 3 (81977523011485) false = box12112_23_gram505_left := by decide +kernel

private def box12112_23_gram505_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram505_run0 0 0 2 3 (81977523011485) true).map Grid.toRows)
private def box12112_23_gram505_right : Option (Grid 12) := box12112_23_gram505_rightRows.map Grid.ofRows
private theorem box12112_23_gram505_right_eq : splitChild? row12112Orientation.signs box12112_23_gram505_run0 0 0 2 3 (81977523011485) true = box12112_23_gram505_right := by decide +kernel

private def box12112_23_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram505_left.bind (run row12112Orientation.signs 17 0x21b7b1a5a19472837183b563b2636582538291825182b37286326532813251322130))).map Grid.toRows)
private def box12112_23_gram506_run0 : Option (Grid 12) := box12112_23_gram506_run0Rows.map Grid.ofRows
private theorem box12112_23_gram506_run0_eq : (box12112_23_gram505_left.bind (run row12112Orientation.signs 17 0x21b7b1a5a19472837183b563b2636582538291825182b37286326532813251322130)) = box12112_23_gram506_run0 := by decide +kernel

private theorem box12112_23_gram506_run : box12112_23_gram505_left.bind (run row12112Orientation.signs 17 0x21b7b1a5a19472837183b563b2636582538291825182b37286326532813251322130) = box12112_23_gram506_run0 :=
  box12112_23_gram506_run0_eq

def box12112_23_gram506 : Tree 12 := .close 17 0x21b7b1a5a19472837183b563b2636582538291825182b37286326532813251322130
private theorem box12112_23_gram506_checked : box12112_23_gram506.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram505_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram506_run (by decide +kernel)

private def box12112_23_gram507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram505_right.bind (run row12112Orientation.signs 8 0x91849182846192868632813261322130))).map Grid.toRows)
private def box12112_23_gram507_run0 : Option (Grid 12) := box12112_23_gram507_run0Rows.map Grid.ofRows
private theorem box12112_23_gram507_run0_eq : (box12112_23_gram505_right.bind (run row12112Orientation.signs 8 0x91849182846192868632813261322130)) = box12112_23_gram507_run0 := by decide +kernel

private theorem box12112_23_gram507_run : box12112_23_gram505_right.bind (run row12112Orientation.signs 8 0x91849182846192868632813261322130) = box12112_23_gram507_run0 :=
  box12112_23_gram507_run0_eq

def box12112_23_gram507 : Tree 12 := .close 8 0x91849182846192868632813261322130
private theorem box12112_23_gram507_checked : box12112_23_gram507.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram505_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram507_run (by decide +kernel)

def box12112_23_gram505 : Tree 12 := .split 14 0xb263b372b263b372b263b372b263b372b263b37292867283b2638632 2 3 (81977523011485) box12112_23_gram506 box12112_23_gram507
private theorem box12112_23_gram505_checked : box12112_23_gram505.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram504_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram505_run box12112_23_gram505_left_eq box12112_23_gram505_right_eq box12112_23_gram506_checked box12112_23_gram507_checked

private def box12112_23_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram504_right.bind (run row12112Orientation.signs 5 0x81948421428591828132))).map Grid.toRows)
private def box12112_23_gram508_run0 : Option (Grid 12) := box12112_23_gram508_run0Rows.map Grid.ofRows
private theorem box12112_23_gram508_run0_eq : (box12112_23_gram504_right.bind (run row12112Orientation.signs 5 0x81948421428591828132)) = box12112_23_gram508_run0 := by decide +kernel

private theorem box12112_23_gram508_run : box12112_23_gram504_right.bind (run row12112Orientation.signs 5 0x81948421428591828132) = box12112_23_gram508_run0 :=
  box12112_23_gram508_run0_eq

def box12112_23_gram508 : Tree 12 := .close 5 0x81948421428591828132
private theorem box12112_23_gram508_checked : box12112_23_gram508.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram504_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram508_run (by decide +kernel)

def box12112_23_gram504 : Tree 12 := .split 3 0xb37676838632 2 8 (-82972851789727) box12112_23_gram505 box12112_23_gram508
private theorem box12112_23_gram504_checked : box12112_23_gram504.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram498_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram504_run box12112_23_gram504_left_eq box12112_23_gram504_right_eq box12112_23_gram505_checked box12112_23_gram508_checked

def box12112_23_gram498 : Tree 12 := .split 7 0x8673763242107283b16261322130 3 6 (-16666236474296) box12112_23_gram499 box12112_23_gram504
private theorem box12112_23_gram498_checked : box12112_23_gram498.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram494_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram498_run box12112_23_gram498_left_eq box12112_23_gram498_right_eq box12112_23_gram499_checked box12112_23_gram504_checked

def box12112_23_gram494 : Tree 12 := .split 0 0x0 2 3 (73986708795910) box12112_23_gram495 box12112_23_gram498
private theorem box12112_23_gram494_checked : box12112_23_gram494.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram466_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram494_run box12112_23_gram494_left_eq box12112_23_gram494_right_eq box12112_23_gram495_checked box12112_23_gram498_checked

def box12112_23_gram466 : Tree 12 := .split 4 0x5120726350636532 2 8 (-94359057447180) box12112_23_gram467 box12112_23_gram494
theorem box12112_23_gram466_checked : box12112_23_gram466.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram465_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram466_run box12112_23_gram466_left_eq box12112_23_gram466_right_eq box12112_23_gram467_checked box12112_23_gram494_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
