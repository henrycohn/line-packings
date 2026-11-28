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
private def box12112_21_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram425_right.bind (run row12112Orientation.signs 3 0x512050636532))).map Grid.toRows)
private def box12112_21_gram465_run0 : Option (Grid 12) := box12112_21_gram465_run0Rows.map Grid.ofRows
private theorem box12112_21_gram465_run0_eq : (box12112_21_gram425_right.bind (run row12112Orientation.signs 3 0x512050636532)) = box12112_21_gram465_run0 := by decide +kernel

private theorem box12112_21_gram465_run : box12112_21_gram425_right.bind (run row12112Orientation.signs 3 0x512050636532) = box12112_21_gram465_run0 :=
  box12112_21_gram465_run0_eq

private def box12112_21_gram465_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram465_run0 0 0 2 8 (-93538505663266) false).map Grid.toRows)
private def box12112_21_gram465_left : Option (Grid 12) := box12112_21_gram465_leftRows.map Grid.ofRows
private theorem box12112_21_gram465_left_eq : splitChild? row12112Orientation.signs box12112_21_gram465_run0 0 0 2 8 (-93538505663266) false = box12112_21_gram465_left := by decide +kernel

private def box12112_21_gram465_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram465_run0 0 0 2 8 (-93538505663266) true).map Grid.toRows)
private def box12112_21_gram465_right : Option (Grid 12) := box12112_21_gram465_rightRows.map Grid.ofRows
private theorem box12112_21_gram465_right_eq : splitChild? row12112Orientation.signs box12112_21_gram465_run0 0 0 2 8 (-93538505663266) true = box12112_21_gram465_right := by decide +kernel

private theorem box12112_21_gram466_run : box12112_21_gram465_left.bind (run row12112Orientation.signs 0 0x0) = box12112_21_gram465_left :=
  run_from_zero row12112Orientation.signs 0 box12112_21_gram465_left

private def box12112_21_gram466_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram465_left 0 0 2 3 (73100000778758) false).map Grid.toRows)
private def box12112_21_gram466_left : Option (Grid 12) := box12112_21_gram466_leftRows.map Grid.ofRows
private theorem box12112_21_gram466_left_eq : splitChild? row12112Orientation.signs box12112_21_gram465_left 0 0 2 3 (73100000778758) false = box12112_21_gram466_left := by decide +kernel

private def box12112_21_gram466_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram465_left 0 0 2 3 (73100000778758) true).map Grid.toRows)
private def box12112_21_gram466_right : Option (Grid 12) := box12112_21_gram466_rightRows.map Grid.ofRows
private theorem box12112_21_gram466_right_eq : splitChild? row12112Orientation.signs box12112_21_gram465_left 0 0 2 3 (73100000778758) true = box12112_21_gram466_right := by decide +kernel

private def box12112_21_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram466_left.bind (run row12112Orientation.signs 10 0x8673763272837281726381328152513253822130))).map Grid.toRows)
private def box12112_21_gram467_run0 : Option (Grid 12) := box12112_21_gram467_run0Rows.map Grid.ofRows
private theorem box12112_21_gram467_run0_eq : (box12112_21_gram466_left.bind (run row12112Orientation.signs 10 0x8673763272837281726381328152513253822130)) = box12112_21_gram467_run0 := by decide +kernel

private theorem box12112_21_gram467_run : box12112_21_gram466_left.bind (run row12112Orientation.signs 10 0x8673763272837281726381328152513253822130) = box12112_21_gram467_run0 :=
  box12112_21_gram467_run0_eq

private def box12112_21_gram467_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram467_run0 0 0 3 6 (6139022941609) false).map Grid.toRows)
private def box12112_21_gram467_left : Option (Grid 12) := box12112_21_gram467_leftRows.map Grid.ofRows
private theorem box12112_21_gram467_left_eq : splitChild? row12112Orientation.signs box12112_21_gram467_run0 0 0 3 6 (6139022941609) false = box12112_21_gram467_left := by decide +kernel

private def box12112_21_gram467_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram467_run0 0 0 3 6 (6139022941609) true).map Grid.toRows)
private def box12112_21_gram467_right : Option (Grid 12) := box12112_21_gram467_rightRows.map Grid.ofRows
private theorem box12112_21_gram467_right_eq : splitChild? row12112Orientation.signs box12112_21_gram467_run0 0 0 3 6 (6139022941609) true = box12112_21_gram467_right := by decide +kernel

private def box12112_21_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram467_left.bind (run row12112Orientation.signs 1 0x6132))).map Grid.toRows)
private def box12112_21_gram468_run0 : Option (Grid 12) := box12112_21_gram468_run0Rows.map Grid.ofRows
private theorem box12112_21_gram468_run0_eq : (box12112_21_gram467_left.bind (run row12112Orientation.signs 1 0x6132)) = box12112_21_gram468_run0 := by decide +kernel

private theorem box12112_21_gram468_run : box12112_21_gram467_left.bind (run row12112Orientation.signs 1 0x6132) = box12112_21_gram468_run0 :=
  box12112_21_gram468_run0_eq

private def box12112_21_gram468_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram468_run0 0 0 2 8 (-104969822908417) false).map Grid.toRows)
private def box12112_21_gram468_left : Option (Grid 12) := box12112_21_gram468_leftRows.map Grid.ofRows
private theorem box12112_21_gram468_left_eq : splitChild? row12112Orientation.signs box12112_21_gram468_run0 0 0 2 8 (-104969822908417) false = box12112_21_gram468_left := by decide +kernel

private def box12112_21_gram468_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram468_run0 0 0 2 8 (-104969822908417) true).map Grid.toRows)
private def box12112_21_gram468_right : Option (Grid 12) := box12112_21_gram468_rightRows.map Grid.ofRows
private theorem box12112_21_gram468_right_eq : splitChild? row12112Orientation.signs box12112_21_gram468_run0 0 0 2 8 (-104969822908417) true = box12112_21_gram468_right := by decide +kernel

private def box12112_21_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram468_left.bind (run row12112Orientation.signs 21 0xb1a5a152a285a8b5b873b563b372b832b263b372b263b372b263b372b263b37265327283b26353825182))).map Grid.toRows)
private def box12112_21_gram469_run0 : Option (Grid 12) := box12112_21_gram469_run0Rows.map Grid.ofRows
private theorem box12112_21_gram469_run0_eq : (box12112_21_gram468_left.bind (run row12112Orientation.signs 21 0xb1a5a152a285a8b5b873b563b372b832b263b372b263b372b263b372b263b37265327283b26353825182)) = box12112_21_gram469_run0 := by decide +kernel

private theorem box12112_21_gram469_run : box12112_21_gram468_left.bind (run row12112Orientation.signs 21 0xb1a5a152a285a8b5b873b563b372b832b263b372b263b372b263b372b263b37265327283b26353825182) = box12112_21_gram469_run0 :=
  box12112_21_gram469_run0_eq

private def box12112_21_gram469_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram469_run0 0 0 2 3 (65075101014358) false).map Grid.toRows)
private def box12112_21_gram469_left : Option (Grid 12) := box12112_21_gram469_leftRows.map Grid.ofRows
private theorem box12112_21_gram469_left_eq : splitChild? row12112Orientation.signs box12112_21_gram469_run0 0 0 2 3 (65075101014358) false = box12112_21_gram469_left := by decide +kernel

private def box12112_21_gram469_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram469_run0 0 0 2 3 (65075101014358) true).map Grid.toRows)
private def box12112_21_gram469_right : Option (Grid 12) := box12112_21_gram469_rightRows.map Grid.ofRows
private theorem box12112_21_gram469_right_eq : splitChild? row12112Orientation.signs box12112_21_gram469_run0 0 0 2 3 (65075101014358) true = box12112_21_gram469_right := by decide +kernel

private def box12112_21_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram469_left.bind (run row12112Orientation.signs 10 0xb1a5a194b563538291825182b3726532b1328132))).map Grid.toRows)
private def box12112_21_gram470_run0 : Option (Grid 12) := box12112_21_gram470_run0Rows.map Grid.ofRows
private theorem box12112_21_gram470_run0_eq : (box12112_21_gram469_left.bind (run row12112Orientation.signs 10 0xb1a5a194b563538291825182b3726532b1328132)) = box12112_21_gram470_run0 := by decide +kernel

private theorem box12112_21_gram470_run : box12112_21_gram469_left.bind (run row12112Orientation.signs 10 0xb1a5a194b563538291825182b3726532b1328132) = box12112_21_gram470_run0 :=
  box12112_21_gram470_run0_eq

def box12112_21_gram470 : Tree 12 := .close 10 0xb1a5a194b563538291825182b3726532b1328132
private theorem box12112_21_gram470_checked : box12112_21_gram470.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram469_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram470_run (by decide +kernel)

private def box12112_21_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram469_right.bind (run row12112Orientation.signs 10 0xb1a5a194b5635382918251826532b13281322130))).map Grid.toRows)
private def box12112_21_gram471_run0 : Option (Grid 12) := box12112_21_gram471_run0Rows.map Grid.ofRows
private theorem box12112_21_gram471_run0_eq : (box12112_21_gram469_right.bind (run row12112Orientation.signs 10 0xb1a5a194b5635382918251826532b13281322130)) = box12112_21_gram471_run0 := by decide +kernel

private theorem box12112_21_gram471_run : box12112_21_gram469_right.bind (run row12112Orientation.signs 10 0xb1a5a194b5635382918251826532b13281322130) = box12112_21_gram471_run0 :=
  box12112_21_gram471_run0_eq

def box12112_21_gram471 : Tree 12 := .close 10 0xb1a5a194b5635382918251826532b13281322130
private theorem box12112_21_gram471_checked : box12112_21_gram471.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram469_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram471_run (by decide +kernel)

def box12112_21_gram469 : Tree 12 := .split 21 0xb1a5a152a285a8b5b873b563b372b832b263b372b263b372b263b372b263b37265327283b26353825182 2 3 (65075101014358) box12112_21_gram470 box12112_21_gram471
private theorem box12112_21_gram469_checked : box12112_21_gram469.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram468_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram469_run box12112_21_gram469_left_eq box12112_21_gram469_right_eq box12112_21_gram470_checked box12112_21_gram471_checked

private def box12112_21_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram468_right.bind (run row12112Orientation.signs 5 0x81948461918286328132))).map Grid.toRows)
private def box12112_21_gram472_run0 : Option (Grid 12) := box12112_21_gram472_run0Rows.map Grid.ofRows
private theorem box12112_21_gram472_run0_eq : (box12112_21_gram468_right.bind (run row12112Orientation.signs 5 0x81948461918286328132)) = box12112_21_gram472_run0 := by decide +kernel

private theorem box12112_21_gram472_run : box12112_21_gram468_right.bind (run row12112Orientation.signs 5 0x81948461918286328132) = box12112_21_gram472_run0 :=
  box12112_21_gram472_run0_eq

def box12112_21_gram472 : Tree 12 := .close 5 0x81948461918286328132
private theorem box12112_21_gram472_checked : box12112_21_gram472.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram468_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram472_run (by decide +kernel)

def box12112_21_gram468 : Tree 12 := .split 1 0x6132 2 8 (-104969822908417) box12112_21_gram469 box12112_21_gram472
private theorem box12112_21_gram468_checked : box12112_21_gram468.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram467_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram468_run box12112_21_gram468_left_eq box12112_21_gram468_right_eq box12112_21_gram469_checked box12112_21_gram472_checked

private def box12112_21_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram467_right.bind (run row12112Orientation.signs 31 0xb2637263b37276b3b2637263b37276b3b2637263b3726532538676b37263b3726532538676b3b263b372b263b372b263b372936265329271b26386326132))).map Grid.toRows)
private def box12112_21_gram473_run0 : Option (Grid 12) := box12112_21_gram473_run0Rows.map Grid.ofRows
private theorem box12112_21_gram473_run0_eq : (box12112_21_gram467_right.bind (run row12112Orientation.signs 31 0xb2637263b37276b3b2637263b37276b3b2637263b3726532538676b37263b3726532538676b3b263b372b263b372b263b372936265329271b26386326132)) = box12112_21_gram473_run0 := by decide +kernel

private theorem box12112_21_gram473_run : box12112_21_gram467_right.bind (run row12112Orientation.signs 31 0xb2637263b37276b3b2637263b37276b3b2637263b3726532538676b37263b3726532538676b3b263b372b263b372b263b372936265329271b26386326132) = box12112_21_gram473_run0 :=
  box12112_21_gram473_run0_eq

private def box12112_21_gram473_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram473_run0 0 0 2 8 (-104969822908417) false).map Grid.toRows)
private def box12112_21_gram473_left : Option (Grid 12) := box12112_21_gram473_leftRows.map Grid.ofRows
private theorem box12112_21_gram473_left_eq : splitChild? row12112Orientation.signs box12112_21_gram473_run0 0 0 2 8 (-104969822908417) false = box12112_21_gram473_left := by decide +kernel

private def box12112_21_gram473_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram473_run0 0 0 2 8 (-104969822908417) true).map Grid.toRows)
private def box12112_21_gram473_right : Option (Grid 12) := box12112_21_gram473_rightRows.map Grid.ofRows
private theorem box12112_21_gram473_right_eq : splitChild? row12112Orientation.signs box12112_21_gram473_run0 0 0 2 8 (-104969822908417) true = box12112_21_gram473_right := by decide +kernel

private def box12112_21_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram473_left.bind (run row12112Orientation.signs 32 0xb1a5a1949183815251baa152b132b1a5a285b563b263b372a152a251a8b5a285b873b563b263b3726532a8b5a1947283b873b863b563538291825182b3728132))).map Grid.toRows)
private def box12112_21_gram474_run0 : Option (Grid 12) := box12112_21_gram474_run0Rows.map Grid.ofRows
private theorem box12112_21_gram474_run0_eq : (box12112_21_gram473_left.bind (run row12112Orientation.signs 32 0xb1a5a1949183815251baa152b132b1a5a285b563b263b372a152a251a8b5a285b873b563b263b3726532a8b5a1947283b873b863b563538291825182b3728132)) = box12112_21_gram474_run0 := by decide +kernel

private theorem box12112_21_gram474_run : box12112_21_gram473_left.bind (run row12112Orientation.signs 32 0xb1a5a1949183815251baa152b132b1a5a285b563b263b372a152a251a8b5a285b873b563b263b3726532a8b5a1947283b873b863b563538291825182b3728132) = box12112_21_gram474_run0 :=
  box12112_21_gram474_run0_eq

def box12112_21_gram474 : Tree 12 := .close 32 0xb1a5a1949183815251baa152b132b1a5a285b563b263b372a152a251a8b5a285b873b563b263b3726532a8b5a1947283b873b863b563538291825182b3728132
private theorem box12112_21_gram474_checked : box12112_21_gram474.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram473_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram474_run (by decide +kernel)

private def box12112_21_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram473_right.bind (run row12112Orientation.signs 5 0x81948461918286328132))).map Grid.toRows)
private def box12112_21_gram475_run0 : Option (Grid 12) := box12112_21_gram475_run0Rows.map Grid.ofRows
private theorem box12112_21_gram475_run0_eq : (box12112_21_gram473_right.bind (run row12112Orientation.signs 5 0x81948461918286328132)) = box12112_21_gram475_run0 := by decide +kernel

private theorem box12112_21_gram475_run : box12112_21_gram473_right.bind (run row12112Orientation.signs 5 0x81948461918286328132) = box12112_21_gram475_run0 :=
  box12112_21_gram475_run0_eq

def box12112_21_gram475 : Tree 12 := .close 5 0x81948461918286328132
private theorem box12112_21_gram475_checked : box12112_21_gram475.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram473_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram475_run (by decide +kernel)

def box12112_21_gram473 : Tree 12 := .split 31 0xb2637263b37276b3b2637263b37276b3b2637263b3726532538676b37263b3726532538676b3b263b372b263b372b263b372936265329271b26386326132 2 8 (-104969822908417) box12112_21_gram474 box12112_21_gram475
private theorem box12112_21_gram473_checked : box12112_21_gram473.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram467_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram473_run box12112_21_gram473_left_eq box12112_21_gram473_right_eq box12112_21_gram474_checked box12112_21_gram475_checked

def box12112_21_gram467 : Tree 12 := .split 10 0x8673763272837281726381328152513253822130 3 6 (6139022941609) box12112_21_gram468 box12112_21_gram473
private theorem box12112_21_gram467_checked : box12112_21_gram467.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram466_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram467_run box12112_21_gram467_left_eq box12112_21_gram467_right_eq box12112_21_gram468_checked box12112_21_gram473_checked

private def box12112_21_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram466_right.bind (run row12112Orientation.signs 5 0x92717283513272302130))).map Grid.toRows)
private def box12112_21_gram476_run0 : Option (Grid 12) := box12112_21_gram476_run0Rows.map Grid.ofRows
private theorem box12112_21_gram476_run0_eq : (box12112_21_gram466_right.bind (run row12112Orientation.signs 5 0x92717283513272302130)) = box12112_21_gram476_run0 := by decide +kernel

private theorem box12112_21_gram476_run : box12112_21_gram466_right.bind (run row12112Orientation.signs 5 0x92717283513272302130) = box12112_21_gram476_run0 :=
  box12112_21_gram476_run0_eq

private def box12112_21_gram476_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram476_run0 0 0 3 6 (6139022941609) false).map Grid.toRows)
private def box12112_21_gram476_left : Option (Grid 12) := box12112_21_gram476_leftRows.map Grid.ofRows
private theorem box12112_21_gram476_left_eq : splitChild? row12112Orientation.signs box12112_21_gram476_run0 0 0 3 6 (6139022941609) false = box12112_21_gram476_left := by decide +kernel

private def box12112_21_gram476_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram476_run0 0 0 3 6 (6139022941609) true).map Grid.toRows)
private def box12112_21_gram476_right : Option (Grid 12) := box12112_21_gram476_rightRows.map Grid.ofRows
private theorem box12112_21_gram476_right_eq : splitChild? row12112Orientation.signs box12112_21_gram476_run0 0 0 3 6 (6139022941609) true = box12112_21_gram476_right := by decide +kernel

private def box12112_21_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram476_left.bind (run row12112Orientation.signs 4 0x8673936290626032))).map Grid.toRows)
private def box12112_21_gram477_run0 : Option (Grid 12) := box12112_21_gram477_run0Rows.map Grid.ofRows
private theorem box12112_21_gram477_run0_eq : (box12112_21_gram476_left.bind (run row12112Orientation.signs 4 0x8673936290626032)) = box12112_21_gram477_run0 := by decide +kernel

private theorem box12112_21_gram477_run : box12112_21_gram476_left.bind (run row12112Orientation.signs 4 0x8673936290626032) = box12112_21_gram477_run0 :=
  box12112_21_gram477_run0_eq

private def box12112_21_gram477_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram477_run0 0 0 2 8 (-104969822908417) false).map Grid.toRows)
private def box12112_21_gram477_left : Option (Grid 12) := box12112_21_gram477_leftRows.map Grid.ofRows
private theorem box12112_21_gram477_left_eq : splitChild? row12112Orientation.signs box12112_21_gram477_run0 0 0 2 8 (-104969822908417) false = box12112_21_gram477_left := by decide +kernel

private def box12112_21_gram477_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram477_run0 0 0 2 8 (-104969822908417) true).map Grid.toRows)
private def box12112_21_gram477_right : Option (Grid 12) := box12112_21_gram477_rightRows.map Grid.ofRows
private theorem box12112_21_gram477_right_eq : splitChild? row12112Orientation.signs box12112_21_gram477_run0 0 0 2 8 (-104969822908417) true = box12112_21_gram477_right := by decide +kernel

private def box12112_21_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram477_left.bind (run row12112Orientation.signs 20 0xb387b860b063b387b860b063b387b1629071b8607285b263b0637063752176837283918386328132))).map Grid.toRows)
private def box12112_21_gram478_run0 : Option (Grid 12) := box12112_21_gram478_run0Rows.map Grid.ofRows
private theorem box12112_21_gram478_run0_eq : (box12112_21_gram477_left.bind (run row12112Orientation.signs 20 0xb387b860b063b387b860b063b387b1629071b8607285b263b0637063752176837283918386328132)) = box12112_21_gram478_run0 := by decide +kernel

private theorem box12112_21_gram478_run : box12112_21_gram477_left.bind (run row12112Orientation.signs 20 0xb387b860b063b387b860b063b387b1629071b8607285b263b0637063752176837283918386328132) = box12112_21_gram478_run0 :=
  box12112_21_gram478_run0_eq

private def box12112_21_gram478_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram478_run0 0 0 2 3 (81124900543158) false).map Grid.toRows)
private def box12112_21_gram478_left : Option (Grid 12) := box12112_21_gram478_leftRows.map Grid.ofRows
private theorem box12112_21_gram478_left_eq : splitChild? row12112Orientation.signs box12112_21_gram478_run0 0 0 2 3 (81124900543158) false = box12112_21_gram478_left := by decide +kernel

private def box12112_21_gram478_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram478_run0 0 0 2 3 (81124900543158) true).map Grid.toRows)
private def box12112_21_gram478_right : Option (Grid 12) := box12112_21_gram478_rightRows.map Grid.ofRows
private theorem box12112_21_gram478_right_eq : splitChild? row12112Orientation.signs box12112_21_gram478_run0 0 0 2 3 (81124900543158) true = box12112_21_gram478_right := by decide +kernel

private def box12112_21_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram478_left.bind (run row12112Orientation.signs 32 0x864186906480619861b78196b1a5a19476839183b5638692a98265825182b372b17293629062813284919271a2518690928691838173b26380639382b3728632653271325132927190718690a194728391837183b2637063538293629062815281326132513260322130))).map Grid.toRows)
private def box12112_21_gram479_run0 : Option (Grid 12) := box12112_21_gram479_run0Rows.map Grid.ofRows
private theorem box12112_21_gram479_run0_eq : (box12112_21_gram478_left.bind (run row12112Orientation.signs 32 0x864186906480619861b78196b1a5a19476839183b5638692a98265825182b372b17293629062813284919271a2518690928691838173b26380639382b3728632653271325132927190718690a194728391837183b2637063538293629062815281326132513260322130)) = box12112_21_gram479_run0 := by decide +kernel

private def box12112_21_gram479_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram479_run0.bind (run row12112Orientation.signs 21 0x864186906480619861b78196b1a5a19476839183b5638692a98265825182b372b1729362906281328491))).map Grid.toRows)
private def box12112_21_gram479_run32 : Option (Grid 12) := box12112_21_gram479_run32Rows.map Grid.ofRows
private theorem box12112_21_gram479_run32_eq : (box12112_21_gram479_run0.bind (run row12112Orientation.signs 21 0x864186906480619861b78196b1a5a19476839183b5638692a98265825182b372b1729362906281328491)) = box12112_21_gram479_run32 := by decide +kernel

private theorem box12112_21_gram479_run : box12112_21_gram478_left.bind (run row12112Orientation.signs 53 0x864186906480619861b78196b1a5a19476839183b5638692a98265825182b372b17293629062813284919271a2518690928691838173b26380639382b3728632653271325132927190718690a194728391837183b2637063538293629062815281326132513260322130) = box12112_21_gram479_run32 :=
  run_from_eq row12112Orientation.signs 32 21 0x864186906480619861b78196b1a5a19476839183b5638692a98265825182b372b17293629062813284919271a2518690928691838173b26380639382b3728632653271325132927190718690a194728391837183b2637063538293629062815281326132513260322130 box12112_21_gram479_run0_eq (box12112_21_gram479_run32_eq)

def box12112_21_gram479 : Tree 12 := .close 53 0x864186906480619861b78196b1a5a19476839183b5638692a98265825182b372b17293629062813284919271a2518690928691838173b26380639382b3728632653271325132927190718690a194728391837183b2637063538293629062815281326132513260322130
private theorem box12112_21_gram479_checked : box12112_21_gram479.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram478_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram479_run (by decide +kernel)

private def box12112_21_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram478_right.bind (run row12112Orientation.signs 14 0x92868632927186908296928672839183936290628632603292712130))).map Grid.toRows)
private def box12112_21_gram480_run0 : Option (Grid 12) := box12112_21_gram480_run0Rows.map Grid.ofRows
private theorem box12112_21_gram480_run0_eq : (box12112_21_gram478_right.bind (run row12112Orientation.signs 14 0x92868632927186908296928672839183936290628632603292712130)) = box12112_21_gram480_run0 := by decide +kernel

private theorem box12112_21_gram480_run : box12112_21_gram478_right.bind (run row12112Orientation.signs 14 0x92868632927186908296928672839183936290628632603292712130) = box12112_21_gram480_run0 :=
  box12112_21_gram480_run0_eq

def box12112_21_gram480 : Tree 12 := .close 14 0x92868632927186908296928672839183936290628632603292712130
private theorem box12112_21_gram480_checked : box12112_21_gram480.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram478_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram480_run (by decide +kernel)

def box12112_21_gram478 : Tree 12 := .split 20 0xb387b860b063b387b860b063b387b1629071b8607285b263b0637063752176837283918386328132 2 3 (81124900543158) box12112_21_gram479 box12112_21_gram480
private theorem box12112_21_gram478_checked : box12112_21_gram478.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram477_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram478_run box12112_21_gram478_left_eq box12112_21_gram478_right_eq box12112_21_gram479_checked box12112_21_gram480_checked

private def box12112_21_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram477_right.bind (run row12112Orientation.signs 28 0xb263b372b263b372b263b372b263b372b263b372b263b372b2637132b376b165768372837263918286328132768386528152653251325382))).map Grid.toRows)
private def box12112_21_gram481_run0 : Option (Grid 12) := box12112_21_gram481_run0Rows.map Grid.ofRows
private theorem box12112_21_gram481_run0_eq : (box12112_21_gram477_right.bind (run row12112Orientation.signs 28 0xb263b372b263b372b263b372b263b372b263b372b263b372b2637132b376b165768372837263918286328132768386528152653251325382)) = box12112_21_gram481_run0 := by decide +kernel

private theorem box12112_21_gram481_run : box12112_21_gram477_right.bind (run row12112Orientation.signs 28 0xb263b372b263b372b263b372b263b372b263b372b263b372b2637132b376b165768372837263918286328132768386528152653251325382) = box12112_21_gram481_run0 :=
  box12112_21_gram481_run0_eq

private def box12112_21_gram481_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram481_run0 0 0 2 3 (81124900543158) false).map Grid.toRows)
private def box12112_21_gram481_left : Option (Grid 12) := box12112_21_gram481_leftRows.map Grid.ofRows
private theorem box12112_21_gram481_left_eq : splitChild? row12112Orientation.signs box12112_21_gram481_run0 0 0 2 3 (81124900543158) false = box12112_21_gram481_left := by decide +kernel

private def box12112_21_gram481_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram481_run0 0 0 2 3 (81124900543158) true).map Grid.toRows)
private def box12112_21_gram481_right : Option (Grid 12) := box12112_21_gram481_rightRows.map Grid.ofRows
private theorem box12112_21_gram481_right_eq : splitChild? row12112Orientation.signs box12112_21_gram481_run0 0 0 2 3 (81124900543158) true = box12112_21_gram481_right := by decide +kernel

private def box12112_21_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram481_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a19472837183b563b2636582538291825182813251322130))).map Grid.toRows)
private def box12112_21_gram482_run0 : Option (Grid 12) := box12112_21_gram482_run0Rows.map Grid.ofRows
private theorem box12112_21_gram482_run0_eq : (box12112_21_gram481_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a19472837183b563b2636582538291825182813251322130)) = box12112_21_gram482_run0 := by decide +kernel

private theorem box12112_21_gram482_run : box12112_21_gram481_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a19472837183b563b2636582538291825182813251322130) = box12112_21_gram482_run0 :=
  box12112_21_gram482_run0_eq

def box12112_21_gram482 : Tree 12 := .close 14 0x21b7b1a5a19472837183b563b2636582538291825182813251322130
private theorem box12112_21_gram482_checked : box12112_21_gram482.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram481_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram482_run (by decide +kernel)

private def box12112_21_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram481_right.bind (run row12112Orientation.signs 21 0x321021b7b1a5a194728391837183b563b2636582938253825182b3729362863265328132513292712130))).map Grid.toRows)
private def box12112_21_gram483_run0 : Option (Grid 12) := box12112_21_gram483_run0Rows.map Grid.ofRows
private theorem box12112_21_gram483_run0_eq : (box12112_21_gram481_right.bind (run row12112Orientation.signs 21 0x321021b7b1a5a194728391837183b563b2636582938253825182b3729362863265328132513292712130)) = box12112_21_gram483_run0 := by decide +kernel

private theorem box12112_21_gram483_run : box12112_21_gram481_right.bind (run row12112Orientation.signs 21 0x321021b7b1a5a194728391837183b563b2636582938253825182b3729362863265328132513292712130) = box12112_21_gram483_run0 :=
  box12112_21_gram483_run0_eq

def box12112_21_gram483 : Tree 12 := .close 21 0x321021b7b1a5a194728391837183b563b2636582938253825182b3729362863265328132513292712130
private theorem box12112_21_gram483_checked : box12112_21_gram483.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram481_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram483_run (by decide +kernel)

def box12112_21_gram481 : Tree 12 := .split 28 0xb263b372b263b372b263b372b263b372b263b372b263b372b2637132b376b165768372837263918286328132768386528152653251325382 2 3 (81124900543158) box12112_21_gram482 box12112_21_gram483
private theorem box12112_21_gram481_checked : box12112_21_gram481.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram477_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram481_run box12112_21_gram481_left_eq box12112_21_gram481_right_eq box12112_21_gram482_checked box12112_21_gram483_checked

def box12112_21_gram477 : Tree 12 := .split 4 0x8673936290626032 2 8 (-104969822908417) box12112_21_gram478 box12112_21_gram481
private theorem box12112_21_gram477_checked : box12112_21_gram477.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram476_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram477_run box12112_21_gram477_left_eq box12112_21_gram477_right_eq box12112_21_gram478_checked box12112_21_gram481_checked

private def box12112_21_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram476_right.bind (run row12112Orientation.signs 5 0xb1629062865265326032))).map Grid.toRows)
private def box12112_21_gram484_run0 : Option (Grid 12) := box12112_21_gram484_run0Rows.map Grid.ofRows
private theorem box12112_21_gram484_run0_eq : (box12112_21_gram476_right.bind (run row12112Orientation.signs 5 0xb1629062865265326032)) = box12112_21_gram484_run0 := by decide +kernel

private theorem box12112_21_gram484_run : box12112_21_gram476_right.bind (run row12112Orientation.signs 5 0xb1629062865265326032) = box12112_21_gram484_run0 :=
  box12112_21_gram484_run0_eq

private def box12112_21_gram484_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram484_run0 0 0 2 8 (-104969822908417) false).map Grid.toRows)
private def box12112_21_gram484_left : Option (Grid 12) := box12112_21_gram484_leftRows.map Grid.ofRows
private theorem box12112_21_gram484_left_eq : splitChild? row12112Orientation.signs box12112_21_gram484_run0 0 0 2 8 (-104969822908417) false = box12112_21_gram484_left := by decide +kernel

private def box12112_21_gram484_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram484_run0 0 0 2 8 (-104969822908417) true).map Grid.toRows)
private def box12112_21_gram484_right : Option (Grid 12) := box12112_21_gram484_rightRows.map Grid.ofRows
private theorem box12112_21_gram484_right_eq : splitChild? row12112Orientation.signs box12112_21_gram484_run0 0 0 2 8 (-104969822908417) true = box12112_21_gram484_right := by decide +kernel

private def box12112_21_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram484_left.bind (run row12112Orientation.signs 11 0x86909071728591837063936275217683728386328132))).map Grid.toRows)
private def box12112_21_gram485_run0 : Option (Grid 12) := box12112_21_gram485_run0Rows.map Grid.ofRows
private theorem box12112_21_gram485_run0_eq : (box12112_21_gram484_left.bind (run row12112Orientation.signs 11 0x86909071728591837063936275217683728386328132)) = box12112_21_gram485_run0 := by decide +kernel

private theorem box12112_21_gram485_run : box12112_21_gram484_left.bind (run row12112Orientation.signs 11 0x86909071728591837063936275217683728386328132) = box12112_21_gram485_run0 :=
  box12112_21_gram485_run0_eq

private def box12112_21_gram485_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram485_run0 0 0 2 3 (81124900543158) false).map Grid.toRows)
private def box12112_21_gram485_left : Option (Grid 12) := box12112_21_gram485_leftRows.map Grid.ofRows
private theorem box12112_21_gram485_left_eq : splitChild? row12112Orientation.signs box12112_21_gram485_run0 0 0 2 3 (81124900543158) false = box12112_21_gram485_left := by decide +kernel

private def box12112_21_gram485_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram485_run0 0 0 2 3 (81124900543158) true).map Grid.toRows)
private def box12112_21_gram485_right : Option (Grid 12) := box12112_21_gram485_rightRows.map Grid.ofRows
private theorem box12112_21_gram485_right_eq : splitChild? row12112Orientation.signs box12112_21_gram485_run0 0 0 2 3 (81124900543158) true = box12112_21_gram485_right := by decide +kernel

private def box12112_21_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram485_left.bind (run row12112Orientation.signs 22 0x21b7b1a5a1949183b563b263a982b37293629271a251b263b372653271325132a19472839183b26353829362))).map Grid.toRows)
private def box12112_21_gram486_run0 : Option (Grid 12) := box12112_21_gram486_run0Rows.map Grid.ofRows
private theorem box12112_21_gram486_run0_eq : (box12112_21_gram485_left.bind (run row12112Orientation.signs 22 0x21b7b1a5a1949183b563b263a982b37293629271a251b263b372653271325132a19472839183b26353829362)) = box12112_21_gram486_run0 := by decide +kernel

private theorem box12112_21_gram486_run : box12112_21_gram485_left.bind (run row12112Orientation.signs 22 0x21b7b1a5a1949183b563b263a982b37293629271a251b263b372653271325132a19472839183b26353829362) = box12112_21_gram486_run0 :=
  box12112_21_gram486_run0_eq

def box12112_21_gram486 : Tree 12 := .close 22 0x21b7b1a5a1949183b563b263a982b37293629271a251b263b372653271325132a19472839183b26353829362
private theorem box12112_21_gram486_checked : box12112_21_gram486.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram485_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram486_run (by decide +kernel)

private def box12112_21_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram485_right.bind (run row12112Orientation.signs 32 0x61848193648384636453658293628491439192718690813053985496809692869183816380638692958265829382956293629062927190718690928672839183718370639362906281528632763265328132613260322130))).map Grid.toRows)
private def box12112_21_gram487_run0 : Option (Grid 12) := box12112_21_gram487_run0Rows.map Grid.ofRows
private theorem box12112_21_gram487_run0_eq : (box12112_21_gram485_right.bind (run row12112Orientation.signs 32 0x61848193648384636453658293628491439192718690813053985496809692869183816380638692958265829382956293629062927190718690928672839183718370639362906281528632763265328132613260322130)) = box12112_21_gram487_run0 := by decide +kernel

private def box12112_21_gram487_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram487_run0.bind (run row12112Orientation.signs 12 0x618481936483846364536582936284914391927186908130))).map Grid.toRows)
private def box12112_21_gram487_run32 : Option (Grid 12) := box12112_21_gram487_run32Rows.map Grid.ofRows
private theorem box12112_21_gram487_run32_eq : (box12112_21_gram487_run0.bind (run row12112Orientation.signs 12 0x618481936483846364536582936284914391927186908130)) = box12112_21_gram487_run32 := by decide +kernel

private theorem box12112_21_gram487_run : box12112_21_gram485_right.bind (run row12112Orientation.signs 44 0x61848193648384636453658293628491439192718690813053985496809692869183816380638692958265829382956293629062927190718690928672839183718370639362906281528632763265328132613260322130) = box12112_21_gram487_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0x61848193648384636453658293628491439192718690813053985496809692869183816380638692958265829382956293629062927190718690928672839183718370639362906281528632763265328132613260322130 box12112_21_gram487_run0_eq (box12112_21_gram487_run32_eq)

def box12112_21_gram487 : Tree 12 := .close 44 0x61848193648384636453658293628491439192718690813053985496809692869183816380638692958265829382956293629062927190718690928672839183718370639362906281528632763265328132613260322130
private theorem box12112_21_gram487_checked : box12112_21_gram487.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram485_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram487_run (by decide +kernel)

def box12112_21_gram485 : Tree 12 := .split 11 0x86909071728591837063936275217683728386328132 2 3 (81124900543158) box12112_21_gram486 box12112_21_gram487
private theorem box12112_21_gram485_checked : box12112_21_gram485.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram484_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram485_run box12112_21_gram485_left_eq box12112_21_gram485_right_eq box12112_21_gram486_checked box12112_21_gram487_checked

private def box12112_21_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram484_right.bind (run row12112Orientation.signs 15 0xb263b372b276768372837183726386328132768386528152653251325382))).map Grid.toRows)
private def box12112_21_gram488_run0 : Option (Grid 12) := box12112_21_gram488_run0Rows.map Grid.ofRows
private theorem box12112_21_gram488_run0_eq : (box12112_21_gram484_right.bind (run row12112Orientation.signs 15 0xb263b372b276768372837183726386328132768386528152653251325382)) = box12112_21_gram488_run0 := by decide +kernel

private theorem box12112_21_gram488_run : box12112_21_gram484_right.bind (run row12112Orientation.signs 15 0xb263b372b276768372837183726386328132768386528152653251325382) = box12112_21_gram488_run0 :=
  box12112_21_gram488_run0_eq

private def box12112_21_gram488_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram488_run0 0 0 2 3 (81124900543158) false).map Grid.toRows)
private def box12112_21_gram488_left : Option (Grid 12) := box12112_21_gram488_leftRows.map Grid.ofRows
private theorem box12112_21_gram488_left_eq : splitChild? row12112Orientation.signs box12112_21_gram488_run0 0 0 2 3 (81124900543158) false = box12112_21_gram488_left := by decide +kernel

private def box12112_21_gram488_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram488_run0 0 0 2 3 (81124900543158) true).map Grid.toRows)
private def box12112_21_gram488_right : Option (Grid 12) := box12112_21_gram488_rightRows.map Grid.ofRows
private theorem box12112_21_gram488_right_eq : splitChild? row12112Orientation.signs box12112_21_gram488_run0 0 0 2 3 (81124900543158) true = box12112_21_gram488_right := by decide +kernel

private def box12112_21_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram488_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a19472837183b563b2636582538291825182b37286328132))).map Grid.toRows)
private def box12112_21_gram489_run0 : Option (Grid 12) := box12112_21_gram489_run0Rows.map Grid.ofRows
private theorem box12112_21_gram489_run0_eq : (box12112_21_gram488_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a19472837183b563b2636582538291825182b37286328132)) = box12112_21_gram489_run0 := by decide +kernel

private theorem box12112_21_gram489_run : box12112_21_gram488_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a19472837183b563b2636582538291825182b37286328132) = box12112_21_gram489_run0 :=
  box12112_21_gram489_run0_eq

def box12112_21_gram489 : Tree 12 := .close 14 0x21b7b1a5a19472837183b563b2636582538291825182b37286328132
private theorem box12112_21_gram489_checked : box12112_21_gram489.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram488_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram489_run (by decide +kernel)

private def box12112_21_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram488_right.bind (run row12112Orientation.signs 19 0x21b7b1a5a194728391837183b563b263658253825182b3729362863265328132513292712130))).map Grid.toRows)
private def box12112_21_gram490_run0 : Option (Grid 12) := box12112_21_gram490_run0Rows.map Grid.ofRows
private theorem box12112_21_gram490_run0_eq : (box12112_21_gram488_right.bind (run row12112Orientation.signs 19 0x21b7b1a5a194728391837183b563b263658253825182b3729362863265328132513292712130)) = box12112_21_gram490_run0 := by decide +kernel

private theorem box12112_21_gram490_run : box12112_21_gram488_right.bind (run row12112Orientation.signs 19 0x21b7b1a5a194728391837183b563b263658253825182b3729362863265328132513292712130) = box12112_21_gram490_run0 :=
  box12112_21_gram490_run0_eq

def box12112_21_gram490 : Tree 12 := .close 19 0x21b7b1a5a194728391837183b563b263658253825182b3729362863265328132513292712130
private theorem box12112_21_gram490_checked : box12112_21_gram490.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram488_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram490_run (by decide +kernel)

def box12112_21_gram488 : Tree 12 := .split 15 0xb263b372b276768372837183726386328132768386528152653251325382 2 3 (81124900543158) box12112_21_gram489 box12112_21_gram490
private theorem box12112_21_gram488_checked : box12112_21_gram488.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram484_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram488_run box12112_21_gram488_left_eq box12112_21_gram488_right_eq box12112_21_gram489_checked box12112_21_gram490_checked

def box12112_21_gram484 : Tree 12 := .split 5 0xb1629062865265326032 2 8 (-104969822908417) box12112_21_gram485 box12112_21_gram488
private theorem box12112_21_gram484_checked : box12112_21_gram484.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram476_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram484_run box12112_21_gram484_left_eq box12112_21_gram484_right_eq box12112_21_gram485_checked box12112_21_gram488_checked

def box12112_21_gram476 : Tree 12 := .split 5 0x92717283513272302130 3 6 (6139022941609) box12112_21_gram477 box12112_21_gram484
private theorem box12112_21_gram476_checked : box12112_21_gram476.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram466_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram476_run box12112_21_gram476_left_eq box12112_21_gram476_right_eq box12112_21_gram477_checked box12112_21_gram484_checked

def box12112_21_gram466 : Tree 12 := .split 0 0x0 2 3 (73100000778758) box12112_21_gram467 box12112_21_gram476
private theorem box12112_21_gram466_checked : box12112_21_gram466.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram465_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram466_run box12112_21_gram466_left_eq box12112_21_gram466_right_eq box12112_21_gram467_checked box12112_21_gram476_checked

private def box12112_21_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram465_right.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_21_gram491_run0 : Option (Grid 12) := box12112_21_gram491_run0Rows.map Grid.ofRows
private theorem box12112_21_gram491_run0_eq : (box12112_21_gram465_right.bind (run row12112Orientation.signs 1 0x8652)) = box12112_21_gram491_run0 := by decide +kernel

private theorem box12112_21_gram491_run : box12112_21_gram465_right.bind (run row12112Orientation.signs 1 0x8652) = box12112_21_gram491_run0 :=
  box12112_21_gram491_run0_eq

private def box12112_21_gram491_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram491_run0 0 0 2 3 (73100000778758) false).map Grid.toRows)
private def box12112_21_gram491_left : Option (Grid 12) := box12112_21_gram491_leftRows.map Grid.ofRows
private theorem box12112_21_gram491_left_eq : splitChild? row12112Orientation.signs box12112_21_gram491_run0 0 0 2 3 (73100000778758) false = box12112_21_gram491_left := by decide +kernel

private def box12112_21_gram491_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram491_run0 0 0 2 3 (73100000778758) true).map Grid.toRows)
private def box12112_21_gram491_right : Option (Grid 12) := box12112_21_gram491_rightRows.map Grid.ofRows
private theorem box12112_21_gram491_right_eq : splitChild? row12112Orientation.signs box12112_21_gram491_run0 0 0 2 3 (73100000778758) true = box12112_21_gram491_right := by decide +kernel

private def box12112_21_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram491_left.bind (run row12112Orientation.signs 11 0x43214398428593628461421092868632813261322130))).map Grid.toRows)
private def box12112_21_gram492_run0 : Option (Grid 12) := box12112_21_gram492_run0Rows.map Grid.ofRows
private theorem box12112_21_gram492_run0_eq : (box12112_21_gram491_left.bind (run row12112Orientation.signs 11 0x43214398428593628461421092868632813261322130)) = box12112_21_gram492_run0 := by decide +kernel

private theorem box12112_21_gram492_run : box12112_21_gram491_left.bind (run row12112Orientation.signs 11 0x43214398428593628461421092868632813261322130) = box12112_21_gram492_run0 :=
  box12112_21_gram492_run0_eq

def box12112_21_gram492 : Tree 12 := .close 11 0x43214398428593628461421092868632813261322130
private theorem box12112_21_gram492_checked : box12112_21_gram492.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram491_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram492_run (by decide +kernel)

private def box12112_21_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram491_right.bind (run row12112Orientation.signs 11 0x86328673b263b372763242107283b2637263b1622130))).map Grid.toRows)
private def box12112_21_gram493_run0 : Option (Grid 12) := box12112_21_gram493_run0Rows.map Grid.ofRows
private theorem box12112_21_gram493_run0_eq : (box12112_21_gram491_right.bind (run row12112Orientation.signs 11 0x86328673b263b372763242107283b2637263b1622130)) = box12112_21_gram493_run0 := by decide +kernel

private theorem box12112_21_gram493_run : box12112_21_gram491_right.bind (run row12112Orientation.signs 11 0x86328673b263b372763242107283b2637263b1622130) = box12112_21_gram493_run0 :=
  box12112_21_gram493_run0_eq

private def box12112_21_gram493_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram493_run0 0 0 3 6 (6139022941609) false).map Grid.toRows)
private def box12112_21_gram493_left : Option (Grid 12) := box12112_21_gram493_leftRows.map Grid.ofRows
private theorem box12112_21_gram493_left_eq : splitChild? row12112Orientation.signs box12112_21_gram493_run0 0 0 3 6 (6139022941609) false = box12112_21_gram493_left := by decide +kernel

private def box12112_21_gram493_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram493_run0 0 0 3 6 (6139022941609) true).map Grid.toRows)
private def box12112_21_gram493_right : Option (Grid 12) := box12112_21_gram493_rightRows.map Grid.ofRows
private theorem box12112_21_gram493_right_eq : splitChild? row12112Orientation.signs box12112_21_gram493_run0 0 0 3 6 (6139022941609) true = box12112_21_gram493_right := by decide +kernel

private def box12112_21_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram493_left.bind (run row12112Orientation.signs 2 0xb3726132))).map Grid.toRows)
private def box12112_21_gram494_run0 : Option (Grid 12) := box12112_21_gram494_run0Rows.map Grid.ofRows
private theorem box12112_21_gram494_run0_eq : (box12112_21_gram493_left.bind (run row12112Orientation.signs 2 0xb3726132)) = box12112_21_gram494_run0 := by decide +kernel

private theorem box12112_21_gram494_run : box12112_21_gram493_left.bind (run row12112Orientation.signs 2 0xb3726132) = box12112_21_gram494_run0 :=
  box12112_21_gram494_run0_eq

private def box12112_21_gram494_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram494_run0 0 0 2 8 (-82107188418115) false).map Grid.toRows)
private def box12112_21_gram494_left : Option (Grid 12) := box12112_21_gram494_leftRows.map Grid.ofRows
private theorem box12112_21_gram494_left_eq : splitChild? row12112Orientation.signs box12112_21_gram494_run0 0 0 2 8 (-82107188418115) false = box12112_21_gram494_left := by decide +kernel

private def box12112_21_gram494_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram494_run0 0 0 2 8 (-82107188418115) true).map Grid.toRows)
private def box12112_21_gram494_right : Option (Grid 12) := box12112_21_gram494_rightRows.map Grid.ofRows
private theorem box12112_21_gram494_right_eq : splitChild? row12112Orientation.signs box12112_21_gram494_run0 0 0 2 8 (-82107188418115) true = box12112_21_gram494_right := by decide +kernel

private def box12112_21_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram494_left.bind (run row12112Orientation.signs 15 0xb387b873b863b387b873b863b387b873b863b387b873b863b387b873b863))).map Grid.toRows)
private def box12112_21_gram495_run0 : Option (Grid 12) := box12112_21_gram495_run0Rows.map Grid.ofRows
private theorem box12112_21_gram495_run0_eq : (box12112_21_gram494_left.bind (run row12112Orientation.signs 15 0xb387b873b863b387b873b863b387b873b863b387b873b863b387b873b863)) = box12112_21_gram495_run0 := by decide +kernel

private theorem box12112_21_gram495_run : box12112_21_gram494_left.bind (run row12112Orientation.signs 15 0xb387b873b863b387b873b863b387b873b863b387b873b863b387b873b863) = box12112_21_gram495_run0 :=
  box12112_21_gram495_run0_eq

private def box12112_21_gram495_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram495_run0 0 0 2 3 (81124900543158) false).map Grid.toRows)
private def box12112_21_gram495_left : Option (Grid 12) := box12112_21_gram495_leftRows.map Grid.ofRows
private theorem box12112_21_gram495_left_eq : splitChild? row12112Orientation.signs box12112_21_gram495_run0 0 0 2 3 (81124900543158) false = box12112_21_gram495_left := by decide +kernel

private def box12112_21_gram495_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram495_run0 0 0 2 3 (81124900543158) true).map Grid.toRows)
private def box12112_21_gram495_right : Option (Grid 12) := box12112_21_gram495_rightRows.map Grid.ofRows
private theorem box12112_21_gram495_right_eq : splitChild? row12112Orientation.signs box12112_21_gram495_run0 0 0 2 3 (81124900543158) true = box12112_21_gram495_right := by decide +kernel

private def box12112_21_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram495_left.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472837183b563b26365825382918251828632813251322130))).map Grid.toRows)
private def box12112_21_gram496_run0 : Option (Grid 12) := box12112_21_gram496_run0Rows.map Grid.ofRows
private theorem box12112_21_gram496_run0_eq : (box12112_21_gram495_left.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472837183b563b26365825382918251828632813251322130)) = box12112_21_gram496_run0 := by decide +kernel

private theorem box12112_21_gram496_run : box12112_21_gram495_left.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472837183b563b26365825382918251828632813251322130) = box12112_21_gram496_run0 :=
  box12112_21_gram496_run0_eq

def box12112_21_gram496 : Tree 12 := .close 15 0x21b7b1a5a19472837183b563b26365825382918251828632813251322130
private theorem box12112_21_gram496_checked : box12112_21_gram496.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram495_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram496_run (by decide +kernel)

private def box12112_21_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram495_right.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472837183b563b26365825382918251826532813251322130))).map Grid.toRows)
private def box12112_21_gram497_run0 : Option (Grid 12) := box12112_21_gram497_run0Rows.map Grid.ofRows
private theorem box12112_21_gram497_run0_eq : (box12112_21_gram495_right.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472837183b563b26365825382918251826532813251322130)) = box12112_21_gram497_run0 := by decide +kernel

private theorem box12112_21_gram497_run : box12112_21_gram495_right.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472837183b563b26365825382918251826532813251322130) = box12112_21_gram497_run0 :=
  box12112_21_gram497_run0_eq

def box12112_21_gram497 : Tree 12 := .close 15 0x21b7b1a5a19472837183b563b26365825382918251826532813251322130
private theorem box12112_21_gram497_checked : box12112_21_gram497.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram495_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram497_run (by decide +kernel)

def box12112_21_gram495 : Tree 12 := .split 15 0xb387b873b863b387b873b863b387b873b863b387b873b863b387b873b863 2 3 (81124900543158) box12112_21_gram496 box12112_21_gram497
private theorem box12112_21_gram495_checked : box12112_21_gram495.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram494_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram495_run box12112_21_gram495_left_eq box12112_21_gram495_right_eq box12112_21_gram496_checked box12112_21_gram497_checked

private def box12112_21_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram494_right.bind (run row12112Orientation.signs 15 0x619491846453548291824251842154969586538642856582518286328132))).map Grid.toRows)
private def box12112_21_gram498_run0 : Option (Grid 12) := box12112_21_gram498_run0Rows.map Grid.ofRows
private theorem box12112_21_gram498_run0_eq : (box12112_21_gram494_right.bind (run row12112Orientation.signs 15 0x619491846453548291824251842154969586538642856582518286328132)) = box12112_21_gram498_run0 := by decide +kernel

private theorem box12112_21_gram498_run : box12112_21_gram494_right.bind (run row12112Orientation.signs 15 0x619491846453548291824251842154969586538642856582518286328132) = box12112_21_gram498_run0 :=
  box12112_21_gram498_run0_eq

def box12112_21_gram498 : Tree 12 := .close 15 0x619491846453548291824251842154969586538642856582518286328132
private theorem box12112_21_gram498_checked : box12112_21_gram498.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram494_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram498_run (by decide +kernel)

def box12112_21_gram494 : Tree 12 := .split 2 0xb3726132 2 8 (-82107188418115) box12112_21_gram495 box12112_21_gram498
private theorem box12112_21_gram494_checked : box12112_21_gram494.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram493_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram494_run box12112_21_gram494_left_eq box12112_21_gram494_right_eq box12112_21_gram495_checked box12112_21_gram498_checked

private def box12112_21_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram493_right.bind (run row12112Orientation.signs 32 0xa2b8b387a8b5b873b863b563b2635132b3875386b873b8636532b387b873b863b387b873b863b387b873b863b387b873b863b38753869286b873b863b372863265326132))).map Grid.toRows)
private def box12112_21_gram499_run0 : Option (Grid 12) := box12112_21_gram499_run0Rows.map Grid.ofRows
private theorem box12112_21_gram499_run0_eq : (box12112_21_gram493_right.bind (run row12112Orientation.signs 32 0xa2b8b387a8b5b873b863b563b2635132b3875386b873b8636532b387b873b863b387b873b863b387b873b863b387b873b863b38753869286b873b863b372863265326132)) = box12112_21_gram499_run0 := by decide +kernel

private def box12112_21_gram499_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram499_run0.bind (run row12112Orientation.signs 2 0xa2b8b387))).map Grid.toRows)
private def box12112_21_gram499_run32 : Option (Grid 12) := box12112_21_gram499_run32Rows.map Grid.ofRows
private theorem box12112_21_gram499_run32_eq : (box12112_21_gram499_run0.bind (run row12112Orientation.signs 2 0xa2b8b387)) = box12112_21_gram499_run32 := by decide +kernel

private theorem box12112_21_gram499_run : box12112_21_gram493_right.bind (run row12112Orientation.signs 34 0xa2b8b387a8b5b873b863b563b2635132b3875386b873b8636532b387b873b863b387b873b863b387b873b863b387b873b863b38753869286b873b863b372863265326132) = box12112_21_gram499_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0xa2b8b387a8b5b873b863b563b2635132b3875386b873b8636532b387b873b863b387b873b863b387b873b863b387b873b863b38753869286b873b863b372863265326132 box12112_21_gram499_run0_eq (box12112_21_gram499_run32_eq)

private def box12112_21_gram499_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram499_run32 0 0 2 8 (-82107188418115) false).map Grid.toRows)
private def box12112_21_gram499_left : Option (Grid 12) := box12112_21_gram499_leftRows.map Grid.ofRows
private theorem box12112_21_gram499_left_eq : splitChild? row12112Orientation.signs box12112_21_gram499_run32 0 0 2 8 (-82107188418115) false = box12112_21_gram499_left := by decide +kernel

private def box12112_21_gram499_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram499_run32 0 0 2 8 (-82107188418115) true).map Grid.toRows)
private def box12112_21_gram499_right : Option (Grid 12) := box12112_21_gram499_rightRows.map Grid.ofRows
private theorem box12112_21_gram499_right_eq : splitChild? row12112Orientation.signs box12112_21_gram499_run32 0 0 2 8 (-82107188418115) true = box12112_21_gram499_right := by decide +kernel

private def box12112_21_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram499_left.bind (run row12112Orientation.signs 23 0xb1a551a4a1949182a15281525461a25151baa2b8a8b5b1a5a194b873b563b2636582538291825182a152b1328132))).map Grid.toRows)
private def box12112_21_gram500_run0 : Option (Grid 12) := box12112_21_gram500_run0Rows.map Grid.ofRows
private theorem box12112_21_gram500_run0_eq : (box12112_21_gram499_left.bind (run row12112Orientation.signs 23 0xb1a551a4a1949182a15281525461a25151baa2b8a8b5b1a5a194b873b563b2636582538291825182a152b1328132)) = box12112_21_gram500_run0 := by decide +kernel

private theorem box12112_21_gram500_run : box12112_21_gram499_left.bind (run row12112Orientation.signs 23 0xb1a551a4a1949182a15281525461a25151baa2b8a8b5b1a5a194b873b563b2636582538291825182a152b1328132) = box12112_21_gram500_run0 :=
  box12112_21_gram500_run0_eq

def box12112_21_gram500 : Tree 12 := .close 23 0xb1a551a4a1949182a15281525461a25151baa2b8a8b5b1a5a194b873b563b2636582538291825182a152b1328132
private theorem box12112_21_gram500_checked : box12112_21_gram500.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram499_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram500_run (by decide +kernel)

private def box12112_21_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram499_right.bind (run row12112Orientation.signs 12 0x814242814251842154969586428584656582518286328132))).map Grid.toRows)
private def box12112_21_gram501_run0 : Option (Grid 12) := box12112_21_gram501_run0Rows.map Grid.ofRows
private theorem box12112_21_gram501_run0_eq : (box12112_21_gram499_right.bind (run row12112Orientation.signs 12 0x814242814251842154969586428584656582518286328132)) = box12112_21_gram501_run0 := by decide +kernel

private theorem box12112_21_gram501_run : box12112_21_gram499_right.bind (run row12112Orientation.signs 12 0x814242814251842154969586428584656582518286328132) = box12112_21_gram501_run0 :=
  box12112_21_gram501_run0_eq

def box12112_21_gram501 : Tree 12 := .close 12 0x814242814251842154969586428584656582518286328132
private theorem box12112_21_gram501_checked : box12112_21_gram501.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram499_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram501_run (by decide +kernel)

def box12112_21_gram499 : Tree 12 := .split 34 0xa2b8b387a8b5b873b863b563b2635132b3875386b873b8636532b387b873b863b387b873b863b387b873b863b387b873b863b38753869286b873b863b372863265326132 2 8 (-82107188418115) box12112_21_gram500 box12112_21_gram501
private theorem box12112_21_gram499_checked : box12112_21_gram499.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram493_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram499_run box12112_21_gram499_left_eq box12112_21_gram499_right_eq box12112_21_gram500_checked box12112_21_gram501_checked

def box12112_21_gram493 : Tree 12 := .split 11 0x86328673b263b372763242107283b2637263b1622130 3 6 (6139022941609) box12112_21_gram494 box12112_21_gram499
private theorem box12112_21_gram493_checked : box12112_21_gram493.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram491_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram493_run box12112_21_gram493_left_eq box12112_21_gram493_right_eq box12112_21_gram494_checked box12112_21_gram499_checked

def box12112_21_gram491 : Tree 12 := .split 1 0x8652 2 3 (73100000778758) box12112_21_gram492 box12112_21_gram493
private theorem box12112_21_gram491_checked : box12112_21_gram491.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram465_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram491_run box12112_21_gram491_left_eq box12112_21_gram491_right_eq box12112_21_gram492_checked box12112_21_gram493_checked

def box12112_21_gram465 : Tree 12 := .split 3 0x512050636532 2 8 (-93538505663266) box12112_21_gram466 box12112_21_gram491
theorem box12112_21_gram465_checked : box12112_21_gram465.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram425_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram465_run box12112_21_gram465_left_eq box12112_21_gram465_right_eq box12112_21_gram466_checked box12112_21_gram491_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
