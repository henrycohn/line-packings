module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box19.Bounds

/-! # Gram checks for row 12112 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_19_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram401_right.bind (run row12112Orientation.signs 3 0x512050636532))).map Grid.toRows)
private def box12112_19_gram437_run0 : Option (Grid 12) := box12112_19_gram437_run0Rows.map Grid.ofRows
private theorem box12112_19_gram437_run0_eq : (box12112_19_gram401_right.bind (run row12112Orientation.signs 3 0x512050636532)) = box12112_19_gram437_run0 := by decide +kernel

private theorem box12112_19_gram437_run : box12112_19_gram401_right.bind (run row12112Orientation.signs 3 0x512050636532) = box12112_19_gram437_run0 :=
  box12112_19_gram437_run0_eq

private def box12112_19_gram437_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram437_run0 0 0 2 8 (-92719166090921) false).map Grid.toRows)
private def box12112_19_gram437_left : Option (Grid 12) := box12112_19_gram437_leftRows.map Grid.ofRows
private theorem box12112_19_gram437_left_eq : splitChild? row12112Orientation.signs box12112_19_gram437_run0 0 0 2 8 (-92719166090921) false = box12112_19_gram437_left := by decide +kernel

private def box12112_19_gram437_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram437_run0 0 0 2 8 (-92719166090921) true).map Grid.toRows)
private def box12112_19_gram437_right : Option (Grid 12) := box12112_19_gram437_rightRows.map Grid.ofRows
private theorem box12112_19_gram437_right_eq : splitChild? row12112Orientation.signs box12112_19_gram437_run0 0 0 2 8 (-92719166090921) true = box12112_19_gram437_right := by decide +kernel

private theorem box12112_19_gram438_run : box12112_19_gram437_left.bind (run row12112Orientation.signs 0 0x0) = box12112_19_gram437_left :=
  run_from_zero row12112Orientation.signs 0 box12112_19_gram437_left

private def box12112_19_gram438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram437_left 0 0 2 3 (72214868634466) false).map Grid.toRows)
private def box12112_19_gram438_left : Option (Grid 12) := box12112_19_gram438_leftRows.map Grid.ofRows
private theorem box12112_19_gram438_left_eq : splitChild? row12112Orientation.signs box12112_19_gram437_left 0 0 2 3 (72214868634466) false = box12112_19_gram438_left := by decide +kernel

private def box12112_19_gram438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram437_left 0 0 2 3 (72214868634466) true).map Grid.toRows)
private def box12112_19_gram438_right : Option (Grid 12) := box12112_19_gram438_rightRows.map Grid.ofRows
private theorem box12112_19_gram438_right_eq : splitChild? row12112Orientation.signs box12112_19_gram437_left 0 0 2 3 (72214868634466) true = box12112_19_gram438_right := by decide +kernel

private def box12112_19_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram438_left.bind (run row12112Orientation.signs 13 0x863272837263b162865265327683538286528152653251322130))).map Grid.toRows)
private def box12112_19_gram439_run0 : Option (Grid 12) := box12112_19_gram439_run0Rows.map Grid.ofRows
private theorem box12112_19_gram439_run0_eq : (box12112_19_gram438_left.bind (run row12112Orientation.signs 13 0x863272837263b162865265327683538286528152653251322130)) = box12112_19_gram439_run0 := by decide +kernel

private theorem box12112_19_gram439_run : box12112_19_gram438_left.bind (run row12112Orientation.signs 13 0x863272837263b162865265327683538286528152653251322130) = box12112_19_gram439_run0 :=
  box12112_19_gram439_run0_eq

private def box12112_19_gram439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram439_run0 0 0 3 6 (5276488015076) false).map Grid.toRows)
private def box12112_19_gram439_left : Option (Grid 12) := box12112_19_gram439_leftRows.map Grid.ofRows
private theorem box12112_19_gram439_left_eq : splitChild? row12112Orientation.signs box12112_19_gram439_run0 0 0 3 6 (5276488015076) false = box12112_19_gram439_left := by decide +kernel

private def box12112_19_gram439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram439_run0 0 0 3 6 (5276488015076) true).map Grid.toRows)
private def box12112_19_gram439_right : Option (Grid 12) := box12112_19_gram439_rightRows.map Grid.ofRows
private theorem box12112_19_gram439_right_eq : splitChild? row12112Orientation.signs box12112_19_gram439_run0 0 0 3 6 (5276488015076) true = box12112_19_gram439_right := by decide +kernel

private def box12112_19_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram439_left.bind (run row12112Orientation.signs 32 0x5386a8b5a285b873b563b2637263b37265325386a8b576b3b8738673b863b563b2637263b3726532538676b3b2637263b372653276b3b2637263b37276b3b2637263b37276b3b2637263b37276b3b2637263b37276b3b2637263b372538676b3b263b372b263b372b263b372b2636132))).map Grid.toRows)
private def box12112_19_gram440_run0 : Option (Grid 12) := box12112_19_gram440_run0Rows.map Grid.ofRows
private theorem box12112_19_gram440_run0_eq : (box12112_19_gram439_left.bind (run row12112Orientation.signs 32 0x5386a8b5a285b873b563b2637263b37265325386a8b576b3b8738673b863b563b2637263b3726532538676b3b2637263b372653276b3b2637263b37276b3b2637263b37276b3b2637263b37276b3b2637263b37276b3b2637263b372538676b3b263b372b263b372b263b372b2636132)) = box12112_19_gram440_run0 := by decide +kernel

private def box12112_19_gram440_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram440_run0.bind (run row12112Orientation.signs 24 0x5386a8b5a285b873b563b2637263b37265325386a8b576b3b8738673b863b563b2637263b3726532538676b3b2637263))).map Grid.toRows)
private def box12112_19_gram440_run32 : Option (Grid 12) := box12112_19_gram440_run32Rows.map Grid.ofRows
private theorem box12112_19_gram440_run32_eq : (box12112_19_gram440_run0.bind (run row12112Orientation.signs 24 0x5386a8b5a285b873b563b2637263b37265325386a8b576b3b8738673b863b563b2637263b3726532538676b3b2637263)) = box12112_19_gram440_run32 := by decide +kernel

private theorem box12112_19_gram440_run : box12112_19_gram439_left.bind (run row12112Orientation.signs 56 0x5386a8b5a285b873b563b2637263b37265325386a8b576b3b8738673b863b563b2637263b3726532538676b3b2637263b372653276b3b2637263b37276b3b2637263b37276b3b2637263b37276b3b2637263b37276b3b2637263b372538676b3b263b372b263b372b263b372b2636132) = box12112_19_gram440_run32 :=
  run_from_eq row12112Orientation.signs 32 24 0x5386a8b5a285b873b563b2637263b37265325386a8b576b3b8738673b863b563b2637263b3726532538676b3b2637263b372653276b3b2637263b37276b3b2637263b37276b3b2637263b37276b3b2637263b37276b3b2637263b372538676b3b263b372b263b372b263b372b2636132 box12112_19_gram440_run0_eq (box12112_19_gram440_run32_eq)

private def box12112_19_gram440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram440_run32 0 0 2 8 (-104195473702613) false).map Grid.toRows)
private def box12112_19_gram440_left : Option (Grid 12) := box12112_19_gram440_leftRows.map Grid.ofRows
private theorem box12112_19_gram440_left_eq : splitChild? row12112Orientation.signs box12112_19_gram440_run32 0 0 2 8 (-104195473702613) false = box12112_19_gram440_left := by decide +kernel

private def box12112_19_gram440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram440_run32 0 0 2 8 (-104195473702613) true).map Grid.toRows)
private def box12112_19_gram440_right : Option (Grid 12) := box12112_19_gram440_rightRows.map Grid.ofRows
private theorem box12112_19_gram440_right_eq : splitChild? row12112Orientation.signs box12112_19_gram440_run32 0 0 2 8 (-104195473702613) true = box12112_19_gram440_right := by decide +kernel

private def box12112_19_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram440_left.bind (run row12112Orientation.signs 29 0xb1a5a1949182815251bab1a5b563a182b3726532b132a251a8b5a285a1947283b873b863b563b2636582538291825182b372a152863281325132))).map Grid.toRows)
private def box12112_19_gram441_run0 : Option (Grid 12) := box12112_19_gram441_run0Rows.map Grid.ofRows
private theorem box12112_19_gram441_run0_eq : (box12112_19_gram440_left.bind (run row12112Orientation.signs 29 0xb1a5a1949182815251bab1a5b563a182b3726532b132a251a8b5a285a1947283b873b863b563b2636582538291825182b372a152863281325132)) = box12112_19_gram441_run0 := by decide +kernel

private theorem box12112_19_gram441_run : box12112_19_gram440_left.bind (run row12112Orientation.signs 29 0xb1a5a1949182815251bab1a5b563a182b3726532b132a251a8b5a285a1947283b873b863b563b2636582538291825182b372a152863281325132) = box12112_19_gram441_run0 :=
  box12112_19_gram441_run0_eq

def box12112_19_gram441 : Tree 12 := .close 29 0xb1a5a1949182815251bab1a5b563a182b3726532b132a251a8b5a285a1947283b873b863b563b2636582538291825182b372a152863281325132
private theorem box12112_19_gram441_checked : box12112_19_gram441.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram440_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram441_run (by decide +kernel)

private def box12112_19_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram440_right.bind (run row12112Orientation.signs 5 0x81948461918286328132))).map Grid.toRows)
private def box12112_19_gram442_run0 : Option (Grid 12) := box12112_19_gram442_run0Rows.map Grid.ofRows
private theorem box12112_19_gram442_run0_eq : (box12112_19_gram440_right.bind (run row12112Orientation.signs 5 0x81948461918286328132)) = box12112_19_gram442_run0 := by decide +kernel

private theorem box12112_19_gram442_run : box12112_19_gram440_right.bind (run row12112Orientation.signs 5 0x81948461918286328132) = box12112_19_gram442_run0 :=
  box12112_19_gram442_run0_eq

def box12112_19_gram442 : Tree 12 := .close 5 0x81948461918286328132
private theorem box12112_19_gram442_checked : box12112_19_gram442.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram440_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram442_run (by decide +kernel)

def box12112_19_gram440 : Tree 12 := .split 56 0x5386a8b5a285b873b563b2637263b37265325386a8b576b3b8738673b863b563b2637263b3726532538676b3b2637263b372653276b3b2637263b37276b3b2637263b37276b3b2637263b37276b3b2637263b37276b3b2637263b372538676b3b263b372b263b372b263b372b2636132 2 8 (-104195473702613) box12112_19_gram441 box12112_19_gram442
private theorem box12112_19_gram440_checked : box12112_19_gram440.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram439_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram440_run box12112_19_gram440_left_eq box12112_19_gram440_right_eq box12112_19_gram441_checked box12112_19_gram442_checked

private def box12112_19_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram439_right.bind (run row12112Orientation.signs 32 0x51bab1a5b563b372a152b132a25151baa2b8a8b5b1a5b873b563b2637263b372a152b832b13251baa2b8a8b576b3b873b563b2637263b372a152b132a2b8a8b576b3b873b563b2637263b372b83265325132538676b3b2637263b3726532538676b3b2637263b372653276b3b2637263b372538676b3b2637263b37276b37263b37276b3b263b372b263b3726532b2638632))).map Grid.toRows)
private def box12112_19_gram443_run0 : Option (Grid 12) := box12112_19_gram443_run0Rows.map Grid.ofRows
private theorem box12112_19_gram443_run0_eq : (box12112_19_gram439_right.bind (run row12112Orientation.signs 32 0x51bab1a5b563b372a152b132a25151baa2b8a8b5b1a5b873b563b2637263b372a152b832b13251baa2b8a8b576b3b873b563b2637263b372a152b132a2b8a8b576b3b873b563b2637263b372b83265325132538676b3b2637263b3726532538676b3b2637263b372653276b3b2637263b372538676b3b2637263b37276b37263b37276b3b263b372b263b3726532b2638632)) = box12112_19_gram443_run0 := by decide +kernel

private def box12112_19_gram443_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram443_run0.bind (run row12112Orientation.signs 32 0x51bab1a5b563b372a152b132a25151baa2b8a8b5b1a5b873b563b2637263b372a152b832b13251baa2b8a8b576b3b873b563b2637263b372a152b132a2b8a8b576b3b873b563b2637263b372b83265325132))).map Grid.toRows)
private def box12112_19_gram443_run32 : Option (Grid 12) := box12112_19_gram443_run32Rows.map Grid.ofRows
private theorem box12112_19_gram443_run32_eq : (box12112_19_gram443_run0.bind (run row12112Orientation.signs 32 0x51bab1a5b563b372a152b132a25151baa2b8a8b5b1a5b873b563b2637263b372a152b832b13251baa2b8a8b576b3b873b563b2637263b372a152b132a2b8a8b576b3b873b563b2637263b372b83265325132)) = box12112_19_gram443_run32 := by decide +kernel

private def box12112_19_gram443_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram443_run32.bind (run row12112Orientation.signs 9 0x51bab1a5b563b372a152b132a25151baa2b8))).map Grid.toRows)
private def box12112_19_gram443_run64 : Option (Grid 12) := box12112_19_gram443_run64Rows.map Grid.ofRows
private theorem box12112_19_gram443_run64_eq : (box12112_19_gram443_run32.bind (run row12112Orientation.signs 9 0x51bab1a5b563b372a152b132a25151baa2b8)) = box12112_19_gram443_run64 := by decide +kernel

private theorem box12112_19_gram443_run : box12112_19_gram439_right.bind (run row12112Orientation.signs 73 0x51bab1a5b563b372a152b132a25151baa2b8a8b5b1a5b873b563b2637263b372a152b832b13251baa2b8a8b576b3b873b563b2637263b372a152b132a2b8a8b576b3b873b563b2637263b372b83265325132538676b3b2637263b3726532538676b3b2637263b372653276b3b2637263b372538676b3b2637263b37276b37263b37276b3b263b372b263b3726532b2638632) = box12112_19_gram443_run64 :=
  run_from_eq row12112Orientation.signs 32 41 0x51bab1a5b563b372a152b132a25151baa2b8a8b5b1a5b873b563b2637263b372a152b832b13251baa2b8a8b576b3b873b563b2637263b372a152b132a2b8a8b576b3b873b563b2637263b372b83265325132538676b3b2637263b3726532538676b3b2637263b372653276b3b2637263b372538676b3b2637263b37276b37263b37276b3b263b372b263b3726532b2638632 box12112_19_gram443_run0_eq (run_from_eq row12112Orientation.signs 32 9 0x51bab1a5b563b372a152b132a25151baa2b8a8b5b1a5b873b563b2637263b372a152b832b13251baa2b8a8b576b3b873b563b2637263b372a152b132a2b8a8b576b3b873b563b2637263b372b83265325132 box12112_19_gram443_run32_eq (box12112_19_gram443_run64_eq))

private def box12112_19_gram443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram443_run64 0 0 2 8 (-104195473702613) false).map Grid.toRows)
private def box12112_19_gram443_left : Option (Grid 12) := box12112_19_gram443_leftRows.map Grid.ofRows
private theorem box12112_19_gram443_left_eq : splitChild? row12112Orientation.signs box12112_19_gram443_run64 0 0 2 8 (-104195473702613) false = box12112_19_gram443_left := by decide +kernel

private def box12112_19_gram443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram443_run64 0 0 2 8 (-104195473702613) true).map Grid.toRows)
private def box12112_19_gram443_right : Option (Grid 12) := box12112_19_gram443_rightRows.map Grid.ofRows
private theorem box12112_19_gram443_right_eq : splitChild? row12112Orientation.signs box12112_19_gram443_run64 0 0 2 8 (-104195473702613) true = box12112_19_gram443_right := by decide +kernel

private def box12112_19_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram443_left.bind (run row12112Orientation.signs 9 0xb1a5a194b5635382918251828152b1328132))).map Grid.toRows)
private def box12112_19_gram444_run0 : Option (Grid 12) := box12112_19_gram444_run0Rows.map Grid.ofRows
private theorem box12112_19_gram444_run0_eq : (box12112_19_gram443_left.bind (run row12112Orientation.signs 9 0xb1a5a194b5635382918251828152b1328132)) = box12112_19_gram444_run0 := by decide +kernel

private theorem box12112_19_gram444_run : box12112_19_gram443_left.bind (run row12112Orientation.signs 9 0xb1a5a194b5635382918251828152b1328132) = box12112_19_gram444_run0 :=
  box12112_19_gram444_run0_eq

def box12112_19_gram444 : Tree 12 := .close 9 0xb1a5a194b5635382918251828152b1328132
private theorem box12112_19_gram444_checked : box12112_19_gram444.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram443_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram444_run (by decide +kernel)

private def box12112_19_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram443_right.bind (run row12112Orientation.signs 6 0xb1a5a1949182518281528132))).map Grid.toRows)
private def box12112_19_gram445_run0 : Option (Grid 12) := box12112_19_gram445_run0Rows.map Grid.ofRows
private theorem box12112_19_gram445_run0_eq : (box12112_19_gram443_right.bind (run row12112Orientation.signs 6 0xb1a5a1949182518281528132)) = box12112_19_gram445_run0 := by decide +kernel

private theorem box12112_19_gram445_run : box12112_19_gram443_right.bind (run row12112Orientation.signs 6 0xb1a5a1949182518281528132) = box12112_19_gram445_run0 :=
  box12112_19_gram445_run0_eq

def box12112_19_gram445 : Tree 12 := .close 6 0xb1a5a1949182518281528132
private theorem box12112_19_gram445_checked : box12112_19_gram445.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram443_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram445_run (by decide +kernel)

def box12112_19_gram443 : Tree 12 := .split 73 0x51bab1a5b563b372a152b132a25151baa2b8a8b5b1a5b873b563b2637263b372a152b832b13251baa2b8a8b576b3b873b563b2637263b372a152b132a2b8a8b576b3b873b563b2637263b372b83265325132538676b3b2637263b3726532538676b3b2637263b372653276b3b2637263b372538676b3b2637263b37276b37263b37276b3b263b372b263b3726532b2638632 2 8 (-104195473702613) box12112_19_gram444 box12112_19_gram445
private theorem box12112_19_gram443_checked : box12112_19_gram443.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram439_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram443_run box12112_19_gram443_left_eq box12112_19_gram443_right_eq box12112_19_gram444_checked box12112_19_gram445_checked

def box12112_19_gram439 : Tree 12 := .split 13 0x863272837263b162865265327683538286528152653251322130 3 6 (5276488015076) box12112_19_gram440 box12112_19_gram443
private theorem box12112_19_gram439_checked : box12112_19_gram439.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram438_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram439_run box12112_19_gram439_left_eq box12112_19_gram439_right_eq box12112_19_gram440_checked box12112_19_gram443_checked

private def box12112_19_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram438_right.bind (run row12112Orientation.signs 6 0x927175217283513272302130))).map Grid.toRows)
private def box12112_19_gram446_run0 : Option (Grid 12) := box12112_19_gram446_run0Rows.map Grid.ofRows
private theorem box12112_19_gram446_run0_eq : (box12112_19_gram438_right.bind (run row12112Orientation.signs 6 0x927175217283513272302130)) = box12112_19_gram446_run0 := by decide +kernel

private theorem box12112_19_gram446_run : box12112_19_gram438_right.bind (run row12112Orientation.signs 6 0x927175217283513272302130) = box12112_19_gram446_run0 :=
  box12112_19_gram446_run0_eq

private def box12112_19_gram446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram446_run0 0 0 3 6 (5276488015076) false).map Grid.toRows)
private def box12112_19_gram446_left : Option (Grid 12) := box12112_19_gram446_leftRows.map Grid.ofRows
private theorem box12112_19_gram446_left_eq : splitChild? row12112Orientation.signs box12112_19_gram446_run0 0 0 3 6 (5276488015076) false = box12112_19_gram446_left := by decide +kernel

private def box12112_19_gram446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram446_run0 0 0 3 6 (5276488015076) true).map Grid.toRows)
private def box12112_19_gram446_right : Option (Grid 12) := box12112_19_gram446_rightRows.map Grid.ofRows
private theorem box12112_19_gram446_right_eq : splitChild? row12112Orientation.signs box12112_19_gram446_run0 0 0 3 6 (5276488015076) true = box12112_19_gram446_right := by decide +kernel

private def box12112_19_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram446_left.bind (run row12112Orientation.signs 5 0x72639362b16290626032))).map Grid.toRows)
private def box12112_19_gram447_run0 : Option (Grid 12) := box12112_19_gram447_run0Rows.map Grid.ofRows
private theorem box12112_19_gram447_run0_eq : (box12112_19_gram446_left.bind (run row12112Orientation.signs 5 0x72639362b16290626032)) = box12112_19_gram447_run0 := by decide +kernel

private theorem box12112_19_gram447_run : box12112_19_gram446_left.bind (run row12112Orientation.signs 5 0x72639362b16290626032) = box12112_19_gram447_run0 :=
  box12112_19_gram447_run0_eq

private def box12112_19_gram447_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram447_run0 0 0 2 8 (-104195473702613) false).map Grid.toRows)
private def box12112_19_gram447_left : Option (Grid 12) := box12112_19_gram447_leftRows.map Grid.ofRows
private theorem box12112_19_gram447_left_eq : splitChild? row12112Orientation.signs box12112_19_gram447_run0 0 0 2 8 (-104195473702613) false = box12112_19_gram447_left := by decide +kernel

private def box12112_19_gram447_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram447_run0 0 0 2 8 (-104195473702613) true).map Grid.toRows)
private def box12112_19_gram447_right : Option (Grid 12) := box12112_19_gram447_rightRows.map Grid.ofRows
private theorem box12112_19_gram447_right_eq : splitChild? row12112Orientation.signs box12112_19_gram447_run0 0 0 2 8 (-104195473702613) true = box12112_19_gram447_right := by decide +kernel

private def box12112_19_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram447_left.bind (run row12112Orientation.signs 6 0x907170637683918386328132))).map Grid.toRows)
private def box12112_19_gram448_run0 : Option (Grid 12) := box12112_19_gram448_run0Rows.map Grid.ofRows
private theorem box12112_19_gram448_run0_eq : (box12112_19_gram447_left.bind (run row12112Orientation.signs 6 0x907170637683918386328132)) = box12112_19_gram448_run0 := by decide +kernel

private theorem box12112_19_gram448_run : box12112_19_gram447_left.bind (run row12112Orientation.signs 6 0x907170637683918386328132) = box12112_19_gram448_run0 :=
  box12112_19_gram448_run0_eq

private def box12112_19_gram448_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram448_run0 0 0 2 3 (80273793336749) false).map Grid.toRows)
private def box12112_19_gram448_left : Option (Grid 12) := box12112_19_gram448_leftRows.map Grid.ofRows
private theorem box12112_19_gram448_left_eq : splitChild? row12112Orientation.signs box12112_19_gram448_run0 0 0 2 3 (80273793336749) false = box12112_19_gram448_left := by decide +kernel

private def box12112_19_gram448_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram448_run0 0 0 2 3 (80273793336749) true).map Grid.toRows)
private def box12112_19_gram448_right : Option (Grid 12) := box12112_19_gram448_rightRows.map Grid.ofRows
private theorem box12112_19_gram448_right_eq : splitChild? row12112Orientation.signs box12112_19_gram448_run0 0 0 2 3 (80273793336749) true = box12112_19_gram448_right := by decide +kernel

private def box12112_19_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram448_left.bind (run row12112Orientation.signs 22 0x21b7b1a5a1949183b563b263a9829382b3729271a251a1949183b263b37293626532713251327283b2635382))).map Grid.toRows)
private def box12112_19_gram449_run0 : Option (Grid 12) := box12112_19_gram449_run0Rows.map Grid.ofRows
private theorem box12112_19_gram449_run0_eq : (box12112_19_gram448_left.bind (run row12112Orientation.signs 22 0x21b7b1a5a1949183b563b263a9829382b3729271a251a1949183b263b37293626532713251327283b2635382)) = box12112_19_gram449_run0 := by decide +kernel

private theorem box12112_19_gram449_run : box12112_19_gram448_left.bind (run row12112Orientation.signs 22 0x21b7b1a5a1949183b563b263a9829382b3729271a251a1949183b263b37293626532713251327283b2635382) = box12112_19_gram449_run0 :=
  box12112_19_gram449_run0_eq

def box12112_19_gram449 : Tree 12 := .close 22 0x21b7b1a5a1949183b563b263a9829382b3729271a251a1949183b263b37293626532713251327283b2635382
private theorem box12112_19_gram449_checked : box12112_19_gram449.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram448_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram449_run (by decide +kernel)

private def box12112_19_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram448_right.bind (run row12112Orientation.signs 10 0x8296928692718690728390628652863260322130))).map Grid.toRows)
private def box12112_19_gram450_run0 : Option (Grid 12) := box12112_19_gram450_run0Rows.map Grid.ofRows
private theorem box12112_19_gram450_run0_eq : (box12112_19_gram448_right.bind (run row12112Orientation.signs 10 0x8296928692718690728390628652863260322130)) = box12112_19_gram450_run0 := by decide +kernel

private theorem box12112_19_gram450_run : box12112_19_gram448_right.bind (run row12112Orientation.signs 10 0x8296928692718690728390628652863260322130) = box12112_19_gram450_run0 :=
  box12112_19_gram450_run0_eq

def box12112_19_gram450 : Tree 12 := .close 10 0x8296928692718690728390628652863260322130
private theorem box12112_19_gram450_checked : box12112_19_gram450.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram448_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram450_run (by decide +kernel)

def box12112_19_gram448 : Tree 12 := .split 6 0x907170637683918386328132 2 3 (80273793336749) box12112_19_gram449 box12112_19_gram450
private theorem box12112_19_gram448_checked : box12112_19_gram448.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram447_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram448_run box12112_19_gram448_left_eq box12112_19_gram448_right_eq box12112_19_gram449_checked box12112_19_gram450_checked

private def box12112_19_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram447_right.bind (run row12112Orientation.signs 11 0xb263b372b263b372b263b372b263b372b26386527283))).map Grid.toRows)
private def box12112_19_gram451_run0 : Option (Grid 12) := box12112_19_gram451_run0Rows.map Grid.ofRows
private theorem box12112_19_gram451_run0_eq : (box12112_19_gram447_right.bind (run row12112Orientation.signs 11 0xb263b372b263b372b263b372b263b372b26386527283)) = box12112_19_gram451_run0 := by decide +kernel

private theorem box12112_19_gram451_run : box12112_19_gram447_right.bind (run row12112Orientation.signs 11 0xb263b372b263b372b263b372b263b372b26386527283) = box12112_19_gram451_run0 :=
  box12112_19_gram451_run0_eq

private def box12112_19_gram451_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram451_run0 0 0 2 3 (80273793336749) false).map Grid.toRows)
private def box12112_19_gram451_left : Option (Grid 12) := box12112_19_gram451_leftRows.map Grid.ofRows
private theorem box12112_19_gram451_left_eq : splitChild? row12112Orientation.signs box12112_19_gram451_run0 0 0 2 3 (80273793336749) false = box12112_19_gram451_left := by decide +kernel

private def box12112_19_gram451_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram451_run0 0 0 2 3 (80273793336749) true).map Grid.toRows)
private def box12112_19_gram451_right : Option (Grid 12) := box12112_19_gram451_rightRows.map Grid.ofRows
private theorem box12112_19_gram451_right_eq : splitChild? row12112Orientation.signs box12112_19_gram451_run0 0 0 2 3 (80273793336749) true = box12112_19_gram451_right := by decide +kernel

private def box12112_19_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram451_left.bind (run row12112Orientation.signs 15 0xb1a5a194b5636582538291825182b372b17286326532b132813271322130))).map Grid.toRows)
private def box12112_19_gram452_run0 : Option (Grid 12) := box12112_19_gram452_run0Rows.map Grid.ofRows
private theorem box12112_19_gram452_run0_eq : (box12112_19_gram451_left.bind (run row12112Orientation.signs 15 0xb1a5a194b5636582538291825182b372b17286326532b132813271322130)) = box12112_19_gram452_run0 := by decide +kernel

private theorem box12112_19_gram452_run : box12112_19_gram451_left.bind (run row12112Orientation.signs 15 0xb1a5a194b5636582538291825182b372b17286326532b132813271322130) = box12112_19_gram452_run0 :=
  box12112_19_gram452_run0_eq

def box12112_19_gram452 : Tree 12 := .close 15 0xb1a5a194b5636582538291825182b372b17286326532b132813271322130
private theorem box12112_19_gram452_checked : box12112_19_gram452.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram451_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram452_run (by decide +kernel)

private def box12112_19_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram451_right.bind (run row12112Orientation.signs 14 0x21b7b1a5a194728391837183b5636582538251828632813251322130))).map Grid.toRows)
private def box12112_19_gram453_run0 : Option (Grid 12) := box12112_19_gram453_run0Rows.map Grid.ofRows
private theorem box12112_19_gram453_run0_eq : (box12112_19_gram451_right.bind (run row12112Orientation.signs 14 0x21b7b1a5a194728391837183b5636582538251828632813251322130)) = box12112_19_gram453_run0 := by decide +kernel

private theorem box12112_19_gram453_run : box12112_19_gram451_right.bind (run row12112Orientation.signs 14 0x21b7b1a5a194728391837183b5636582538251828632813251322130) = box12112_19_gram453_run0 :=
  box12112_19_gram453_run0_eq

def box12112_19_gram453 : Tree 12 := .close 14 0x21b7b1a5a194728391837183b5636582538251828632813251322130
private theorem box12112_19_gram453_checked : box12112_19_gram453.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram451_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram453_run (by decide +kernel)

def box12112_19_gram451 : Tree 12 := .split 11 0xb263b372b263b372b263b372b263b372b26386527283 2 3 (80273793336749) box12112_19_gram452 box12112_19_gram453
private theorem box12112_19_gram451_checked : box12112_19_gram451.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram447_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram451_run box12112_19_gram451_left_eq box12112_19_gram451_right_eq box12112_19_gram452_checked box12112_19_gram453_checked

def box12112_19_gram447 : Tree 12 := .split 5 0x72639362b16290626032 2 8 (-104195473702613) box12112_19_gram448 box12112_19_gram451
private theorem box12112_19_gram447_checked : box12112_19_gram447.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram446_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram447_run box12112_19_gram447_left_eq box12112_19_gram447_right_eq box12112_19_gram448_checked box12112_19_gram451_checked

private def box12112_19_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram446_right.bind (run row12112Orientation.signs 6 0x9362b1629062865265326032))).map Grid.toRows)
private def box12112_19_gram454_run0 : Option (Grid 12) := box12112_19_gram454_run0Rows.map Grid.ofRows
private theorem box12112_19_gram454_run0_eq : (box12112_19_gram446_right.bind (run row12112Orientation.signs 6 0x9362b1629062865265326032)) = box12112_19_gram454_run0 := by decide +kernel

private theorem box12112_19_gram454_run : box12112_19_gram446_right.bind (run row12112Orientation.signs 6 0x9362b1629062865265326032) = box12112_19_gram454_run0 :=
  box12112_19_gram454_run0_eq

private def box12112_19_gram454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram454_run0 0 0 2 8 (-104195473702613) false).map Grid.toRows)
private def box12112_19_gram454_left : Option (Grid 12) := box12112_19_gram454_leftRows.map Grid.ofRows
private theorem box12112_19_gram454_left_eq : splitChild? row12112Orientation.signs box12112_19_gram454_run0 0 0 2 8 (-104195473702613) false = box12112_19_gram454_left := by decide +kernel

private def box12112_19_gram454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram454_run0 0 0 2 8 (-104195473702613) true).map Grid.toRows)
private def box12112_19_gram454_right : Option (Grid 12) := box12112_19_gram454_rightRows.map Grid.ofRows
private theorem box12112_19_gram454_right_eq : splitChild? row12112Orientation.signs box12112_19_gram454_run0 0 0 2 8 (-104195473702613) true = box12112_19_gram454_right := by decide +kernel

private def box12112_19_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram454_left.bind (run row12112Orientation.signs 10 0x8690907172857063752176837283918386328132))).map Grid.toRows)
private def box12112_19_gram455_run0 : Option (Grid 12) := box12112_19_gram455_run0Rows.map Grid.ofRows
private theorem box12112_19_gram455_run0_eq : (box12112_19_gram454_left.bind (run row12112Orientation.signs 10 0x8690907172857063752176837283918386328132)) = box12112_19_gram455_run0 := by decide +kernel

private theorem box12112_19_gram455_run : box12112_19_gram454_left.bind (run row12112Orientation.signs 10 0x8690907172857063752176837283918386328132) = box12112_19_gram455_run0 :=
  box12112_19_gram455_run0_eq

private def box12112_19_gram455_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram455_run0 0 0 2 3 (80273793336749) false).map Grid.toRows)
private def box12112_19_gram455_left : Option (Grid 12) := box12112_19_gram455_leftRows.map Grid.ofRows
private theorem box12112_19_gram455_left_eq : splitChild? row12112Orientation.signs box12112_19_gram455_run0 0 0 2 3 (80273793336749) false = box12112_19_gram455_left := by decide +kernel

private def box12112_19_gram455_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram455_run0 0 0 2 3 (80273793336749) true).map Grid.toRows)
private def box12112_19_gram455_right : Option (Grid 12) := box12112_19_gram455_rightRows.map Grid.ofRows
private theorem box12112_19_gram455_right_eq : splitChild? row12112Orientation.signs box12112_19_gram455_run0 0 0 2 3 (80273793336749) true = box12112_19_gram455_right := by decide +kernel

private def box12112_19_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram455_left.bind (run row12112Orientation.signs 16 0x21b7b1a5a1949183b563b263b37271325132b276768372836582538293628632))).map Grid.toRows)
private def box12112_19_gram456_run0 : Option (Grid 12) := box12112_19_gram456_run0Rows.map Grid.ofRows
private theorem box12112_19_gram456_run0_eq : (box12112_19_gram455_left.bind (run row12112Orientation.signs 16 0x21b7b1a5a1949183b563b263b37271325132b276768372836582538293628632)) = box12112_19_gram456_run0 := by decide +kernel

private theorem box12112_19_gram456_run : box12112_19_gram455_left.bind (run row12112Orientation.signs 16 0x21b7b1a5a1949183b563b263b37271325132b276768372836582538293628632) = box12112_19_gram456_run0 :=
  box12112_19_gram456_run0_eq

def box12112_19_gram456 : Tree 12 := .close 16 0x21b7b1a5a1949183b563b263b37271325132b276768372836582538293628632
private theorem box12112_19_gram456_checked : box12112_19_gram456.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram455_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram456_run (by decide +kernel)

private def box12112_19_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram455_right.bind (run row12112Orientation.signs 23 0x61946483849143218690918381639362906243918690421092869183425393829362863281326132603292712130))).map Grid.toRows)
private def box12112_19_gram457_run0 : Option (Grid 12) := box12112_19_gram457_run0Rows.map Grid.ofRows
private theorem box12112_19_gram457_run0_eq : (box12112_19_gram455_right.bind (run row12112Orientation.signs 23 0x61946483849143218690918381639362906243918690421092869183425393829362863281326132603292712130)) = box12112_19_gram457_run0 := by decide +kernel

private theorem box12112_19_gram457_run : box12112_19_gram455_right.bind (run row12112Orientation.signs 23 0x61946483849143218690918381639362906243918690421092869183425393829362863281326132603292712130) = box12112_19_gram457_run0 :=
  box12112_19_gram457_run0_eq

def box12112_19_gram457 : Tree 12 := .close 23 0x61946483849143218690918381639362906243918690421092869183425393829362863281326132603292712130
private theorem box12112_19_gram457_checked : box12112_19_gram457.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram455_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram457_run (by decide +kernel)

def box12112_19_gram455 : Tree 12 := .split 10 0x8690907172857063752176837283918386328132 2 3 (80273793336749) box12112_19_gram456 box12112_19_gram457
private theorem box12112_19_gram455_checked : box12112_19_gram455.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram454_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram455_run box12112_19_gram455_left_eq box12112_19_gram455_right_eq box12112_19_gram456_checked box12112_19_gram457_checked

private def box12112_19_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram454_right.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b3767632713272837285768375835382))).map Grid.toRows)
private def box12112_19_gram458_run0 : Option (Grid 12) := box12112_19_gram458_run0Rows.map Grid.ofRows
private theorem box12112_19_gram458_run0_eq : (box12112_19_gram454_right.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b3767632713272837285768375835382)) = box12112_19_gram458_run0 := by decide +kernel

private theorem box12112_19_gram458_run : box12112_19_gram454_right.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b3767632713272837285768375835382) = box12112_19_gram458_run0 :=
  box12112_19_gram458_run0_eq

private def box12112_19_gram458_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram458_run0 0 0 2 3 (80273793336749) false).map Grid.toRows)
private def box12112_19_gram458_left : Option (Grid 12) := box12112_19_gram458_leftRows.map Grid.ofRows
private theorem box12112_19_gram458_left_eq : splitChild? row12112Orientation.signs box12112_19_gram458_run0 0 0 2 3 (80273793336749) false = box12112_19_gram458_left := by decide +kernel

private def box12112_19_gram458_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram458_run0 0 0 2 3 (80273793336749) true).map Grid.toRows)
private def box12112_19_gram458_right : Option (Grid 12) := box12112_19_gram458_rightRows.map Grid.ofRows
private theorem box12112_19_gram458_right_eq : splitChild? row12112Orientation.signs box12112_19_gram458_run0 0 0 2 3 (80273793336749) true = box12112_19_gram458_right := by decide +kernel

private def box12112_19_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram458_left.bind (run row12112Orientation.signs 11 0xb1a5a194b56391825182b372b1726532b13281322130))).map Grid.toRows)
private def box12112_19_gram459_run0 : Option (Grid 12) := box12112_19_gram459_run0Rows.map Grid.ofRows
private theorem box12112_19_gram459_run0_eq : (box12112_19_gram458_left.bind (run row12112Orientation.signs 11 0xb1a5a194b56391825182b372b1726532b13281322130)) = box12112_19_gram459_run0 := by decide +kernel

private theorem box12112_19_gram459_run : box12112_19_gram458_left.bind (run row12112Orientation.signs 11 0xb1a5a194b56391825182b372b1726532b13281322130) = box12112_19_gram459_run0 :=
  box12112_19_gram459_run0_eq

def box12112_19_gram459 : Tree 12 := .close 11 0xb1a5a194b56391825182b372b1726532b13281322130
private theorem box12112_19_gram459_checked : box12112_19_gram459.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram458_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram459_run (by decide +kernel)

private def box12112_19_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram458_right.bind (run row12112Orientation.signs 16 0xb1a5a1949183b56353825182b372b17293626532b13281327132513292712130))).map Grid.toRows)
private def box12112_19_gram460_run0 : Option (Grid 12) := box12112_19_gram460_run0Rows.map Grid.ofRows
private theorem box12112_19_gram460_run0_eq : (box12112_19_gram458_right.bind (run row12112Orientation.signs 16 0xb1a5a1949183b56353825182b372b17293626532b13281327132513292712130)) = box12112_19_gram460_run0 := by decide +kernel

private theorem box12112_19_gram460_run : box12112_19_gram458_right.bind (run row12112Orientation.signs 16 0xb1a5a1949183b56353825182b372b17293626532b13281327132513292712130) = box12112_19_gram460_run0 :=
  box12112_19_gram460_run0_eq

def box12112_19_gram460 : Tree 12 := .close 16 0xb1a5a1949183b56353825182b372b17293626532b13281327132513292712130
private theorem box12112_19_gram460_checked : box12112_19_gram460.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram458_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram460_run (by decide +kernel)

def box12112_19_gram458 : Tree 12 := .split 13 0xb263b372b263b372b263b3767632713272837285768375835382 2 3 (80273793336749) box12112_19_gram459 box12112_19_gram460
private theorem box12112_19_gram458_checked : box12112_19_gram458.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram454_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram458_run box12112_19_gram458_left_eq box12112_19_gram458_right_eq box12112_19_gram459_checked box12112_19_gram460_checked

def box12112_19_gram454 : Tree 12 := .split 6 0x9362b1629062865265326032 2 8 (-104195473702613) box12112_19_gram455 box12112_19_gram458
private theorem box12112_19_gram454_checked : box12112_19_gram454.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram446_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram454_run box12112_19_gram454_left_eq box12112_19_gram454_right_eq box12112_19_gram455_checked box12112_19_gram458_checked

def box12112_19_gram446 : Tree 12 := .split 6 0x927175217283513272302130 3 6 (5276488015076) box12112_19_gram447 box12112_19_gram454
private theorem box12112_19_gram446_checked : box12112_19_gram446.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram438_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram446_run box12112_19_gram446_left_eq box12112_19_gram446_right_eq box12112_19_gram447_checked box12112_19_gram454_checked

def box12112_19_gram438 : Tree 12 := .split 0 0x0 2 3 (72214868634466) box12112_19_gram439 box12112_19_gram446
private theorem box12112_19_gram438_checked : box12112_19_gram438.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram437_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram438_run box12112_19_gram438_left_eq box12112_19_gram438_right_eq box12112_19_gram439_checked box12112_19_gram446_checked

private def box12112_19_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram437_right.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_19_gram461_run0 : Option (Grid 12) := box12112_19_gram461_run0Rows.map Grid.ofRows
private theorem box12112_19_gram461_run0_eq : (box12112_19_gram437_right.bind (run row12112Orientation.signs 1 0x8652)) = box12112_19_gram461_run0 := by decide +kernel

private theorem box12112_19_gram461_run : box12112_19_gram437_right.bind (run row12112Orientation.signs 1 0x8652) = box12112_19_gram461_run0 :=
  box12112_19_gram461_run0_eq

private def box12112_19_gram461_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram461_run0 0 0 2 3 (72214868634466) false).map Grid.toRows)
private def box12112_19_gram461_left : Option (Grid 12) := box12112_19_gram461_leftRows.map Grid.ofRows
private theorem box12112_19_gram461_left_eq : splitChild? row12112Orientation.signs box12112_19_gram461_run0 0 0 2 3 (72214868634466) false = box12112_19_gram461_left := by decide +kernel

private def box12112_19_gram461_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram461_run0 0 0 2 3 (72214868634466) true).map Grid.toRows)
private def box12112_19_gram461_right : Option (Grid 12) := box12112_19_gram461_rightRows.map Grid.ofRows
private theorem box12112_19_gram461_right_eq : splitChild? row12112Orientation.signs box12112_19_gram461_run0 0 0 2 3 (72214868634466) true = box12112_19_gram461_right := by decide +kernel

private def box12112_19_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram461_left.bind (run row12112Orientation.signs 10 0x8194918284618263816361828632813261322130))).map Grid.toRows)
private def box12112_19_gram462_run0 : Option (Grid 12) := box12112_19_gram462_run0Rows.map Grid.ofRows
private theorem box12112_19_gram462_run0_eq : (box12112_19_gram461_left.bind (run row12112Orientation.signs 10 0x8194918284618263816361828632813261322130)) = box12112_19_gram462_run0 := by decide +kernel

private theorem box12112_19_gram462_run : box12112_19_gram461_left.bind (run row12112Orientation.signs 10 0x8194918284618263816361828632813261322130) = box12112_19_gram462_run0 :=
  box12112_19_gram462_run0_eq

def box12112_19_gram462 : Tree 12 := .close 10 0x8194918284618263816361828632813261322130
private theorem box12112_19_gram462_checked : box12112_19_gram462.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram461_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram462_run (by decide +kernel)

private def box12112_19_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram461_right.bind (run row12112Orientation.signs 32 0xb387b873b832b387b873b263b832b387b873b263b832b387b873b832b263b387b873b863b387b873b863b387b873b863b372b263b372b276768386324210728372635382b1628652653251322130))).map Grid.toRows)
private def box12112_19_gram463_run0 : Option (Grid 12) := box12112_19_gram463_run0Rows.map Grid.ofRows
private theorem box12112_19_gram463_run0_eq : (box12112_19_gram461_right.bind (run row12112Orientation.signs 32 0xb387b873b832b387b873b263b832b387b873b263b832b387b873b832b263b387b873b863b387b873b863b387b873b863b372b263b372b276768386324210728372635382b1628652653251322130)) = box12112_19_gram463_run0 := by decide +kernel

private def box12112_19_gram463_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram463_run0.bind (run row12112Orientation.signs 7 0xb387b873b832b387b873b263b832))).map Grid.toRows)
private def box12112_19_gram463_run32 : Option (Grid 12) := box12112_19_gram463_run32Rows.map Grid.ofRows
private theorem box12112_19_gram463_run32_eq : (box12112_19_gram463_run0.bind (run row12112Orientation.signs 7 0xb387b873b832b387b873b263b832)) = box12112_19_gram463_run32 := by decide +kernel

private theorem box12112_19_gram463_run : box12112_19_gram461_right.bind (run row12112Orientation.signs 39 0xb387b873b832b387b873b263b832b387b873b263b832b387b873b832b263b387b873b863b387b873b863b387b873b863b372b263b372b276768386324210728372635382b1628652653251322130) = box12112_19_gram463_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0xb387b873b832b387b873b263b832b387b873b263b832b387b873b832b263b387b873b863b387b873b863b387b873b863b372b263b372b276768386324210728372635382b1628652653251322130 box12112_19_gram463_run0_eq (box12112_19_gram463_run32_eq)

private def box12112_19_gram463_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram463_run32 0 0 3 6 (5276488015076) false).map Grid.toRows)
private def box12112_19_gram463_left : Option (Grid 12) := box12112_19_gram463_leftRows.map Grid.ofRows
private theorem box12112_19_gram463_left_eq : splitChild? row12112Orientation.signs box12112_19_gram463_run32 0 0 3 6 (5276488015076) false = box12112_19_gram463_left := by decide +kernel

private def box12112_19_gram463_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram463_run32 0 0 3 6 (5276488015076) true).map Grid.toRows)
private def box12112_19_gram463_right : Option (Grid 12) := box12112_19_gram463_rightRows.map Grid.ofRows
private theorem box12112_19_gram463_right_eq : splitChild? row12112Orientation.signs box12112_19_gram463_run32 0 0 3 6 (5276488015076) true = box12112_19_gram463_right := by decide +kernel

private def box12112_19_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram463_left.bind (run row12112Orientation.signs 32 0xa2b8b3879286a8b5b8738673b863b563b2636532b387538676b3b8738673b8636532b387538676b3b8738673b8636532b38776b3b873b863b387b873b863b387b873b863b387b873b863))).map Grid.toRows)
private def box12112_19_gram464_run0 : Option (Grid 12) := box12112_19_gram464_run0Rows.map Grid.ofRows
private theorem box12112_19_gram464_run0_eq : (box12112_19_gram463_left.bind (run row12112Orientation.signs 32 0xa2b8b3879286a8b5b8738673b863b563b2636532b387538676b3b8738673b8636532b387538676b3b8738673b8636532b38776b3b873b863b387b873b863b387b873b863b387b873b863)) = box12112_19_gram464_run0 := by decide +kernel

private def box12112_19_gram464_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram464_run0.bind (run row12112Orientation.signs 5 0xa2b8b3879286a8b5b873))).map Grid.toRows)
private def box12112_19_gram464_run32 : Option (Grid 12) := box12112_19_gram464_run32Rows.map Grid.ofRows
private theorem box12112_19_gram464_run32_eq : (box12112_19_gram464_run0.bind (run row12112Orientation.signs 5 0xa2b8b3879286a8b5b873)) = box12112_19_gram464_run32 := by decide +kernel

private theorem box12112_19_gram464_run : box12112_19_gram463_left.bind (run row12112Orientation.signs 37 0xa2b8b3879286a8b5b8738673b863b563b2636532b387538676b3b8738673b8636532b387538676b3b8738673b8636532b38776b3b873b863b387b873b863b387b873b863b387b873b863) = box12112_19_gram464_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0xa2b8b3879286a8b5b8738673b863b563b2636532b387538676b3b8738673b8636532b387538676b3b8738673b8636532b38776b3b873b863b387b873b863b387b873b863b387b873b863 box12112_19_gram464_run0_eq (box12112_19_gram464_run32_eq)

private def box12112_19_gram464_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram464_run32 0 0 2 8 (-81242858479229) false).map Grid.toRows)
private def box12112_19_gram464_left : Option (Grid 12) := box12112_19_gram464_leftRows.map Grid.ofRows
private theorem box12112_19_gram464_left_eq : splitChild? row12112Orientation.signs box12112_19_gram464_run32 0 0 2 8 (-81242858479229) false = box12112_19_gram464_left := by decide +kernel

private def box12112_19_gram464_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram464_run32 0 0 2 8 (-81242858479229) true).map Grid.toRows)
private def box12112_19_gram464_right : Option (Grid 12) := box12112_19_gram464_rightRows.map Grid.ofRows
private theorem box12112_19_gram464_right_eq : splitChild? row12112Orientation.signs box12112_19_gram464_run32 0 0 2 8 (-81242858479229) true = box12112_19_gram464_right := by decide +kernel

private def box12112_19_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram464_left.bind (run row12112Orientation.signs 11 0x51bab1a5a194b5636582538291825182a152b1328132))).map Grid.toRows)
private def box12112_19_gram465_run0 : Option (Grid 12) := box12112_19_gram465_run0Rows.map Grid.ofRows
private theorem box12112_19_gram465_run0_eq : (box12112_19_gram464_left.bind (run row12112Orientation.signs 11 0x51bab1a5a194b5636582538291825182a152b1328132)) = box12112_19_gram465_run0 := by decide +kernel

private theorem box12112_19_gram465_run : box12112_19_gram464_left.bind (run row12112Orientation.signs 11 0x51bab1a5a194b5636582538291825182a152b1328132) = box12112_19_gram465_run0 :=
  box12112_19_gram465_run0_eq

def box12112_19_gram465 : Tree 12 := .close 11 0x51bab1a5a194b5636582538291825182a152b1328132
private theorem box12112_19_gram465_checked : box12112_19_gram465.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram464_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram465_run (by decide +kernel)

private def box12112_19_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram464_right.bind (run row12112Orientation.signs 22 0x8152814242b14251842151ba5496b1a542858465a194b563958265825382b18291825182a152863281329271))).map Grid.toRows)
private def box12112_19_gram466_run0 : Option (Grid 12) := box12112_19_gram466_run0Rows.map Grid.ofRows
private theorem box12112_19_gram466_run0_eq : (box12112_19_gram464_right.bind (run row12112Orientation.signs 22 0x8152814242b14251842151ba5496b1a542858465a194b563958265825382b18291825182a152863281329271)) = box12112_19_gram466_run0 := by decide +kernel

private theorem box12112_19_gram466_run : box12112_19_gram464_right.bind (run row12112Orientation.signs 22 0x8152814242b14251842151ba5496b1a542858465a194b563958265825382b18291825182a152863281329271) = box12112_19_gram466_run0 :=
  box12112_19_gram466_run0_eq

def box12112_19_gram466 : Tree 12 := .close 22 0x8152814242b14251842151ba5496b1a542858465a194b563958265825382b18291825182a152863281329271
private theorem box12112_19_gram466_checked : box12112_19_gram466.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram464_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram466_run (by decide +kernel)

def box12112_19_gram464 : Tree 12 := .split 37 0xa2b8b3879286a8b5b8738673b863b563b2636532b387538676b3b8738673b8636532b387538676b3b8738673b8636532b38776b3b873b863b387b873b863b387b873b863b387b873b863 2 8 (-81242858479229) box12112_19_gram465 box12112_19_gram466
private theorem box12112_19_gram464_checked : box12112_19_gram464.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram463_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram464_run box12112_19_gram464_left_eq box12112_19_gram464_right_eq box12112_19_gram465_checked box12112_19_gram466_checked

private def box12112_19_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram463_right.bind (run row12112Orientation.signs 32 0x324142a543b2425151baa2b8b38754969586a8b542a5b873b863b563b263a1526532b1325132a2b8b3875386a8b5b873b863b563b2636532b3875386b873b86386326532))).map Grid.toRows)
private def box12112_19_gram467_run0 : Option (Grid 12) := box12112_19_gram467_run0Rows.map Grid.ofRows
private theorem box12112_19_gram467_run0_eq : (box12112_19_gram463_right.bind (run row12112Orientation.signs 32 0x324142a543b2425151baa2b8b38754969586a8b542a5b873b863b563b263a1526532b1325132a2b8b3875386a8b5b873b863b563b2636532b3875386b873b86386326532)) = box12112_19_gram467_run0 := by decide +kernel

private def box12112_19_gram467_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram467_run0.bind (run row12112Orientation.signs 2 0x324142a5))).map Grid.toRows)
private def box12112_19_gram467_run32 : Option (Grid 12) := box12112_19_gram467_run32Rows.map Grid.ofRows
private theorem box12112_19_gram467_run32_eq : (box12112_19_gram467_run0.bind (run row12112Orientation.signs 2 0x324142a5)) = box12112_19_gram467_run32 := by decide +kernel

private theorem box12112_19_gram467_run : box12112_19_gram463_right.bind (run row12112Orientation.signs 34 0x324142a543b2425151baa2b8b38754969586a8b542a5b873b863b563b263a1526532b1325132a2b8b3875386a8b5b873b863b563b2636532b3875386b873b86386326532) = box12112_19_gram467_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0x324142a543b2425151baa2b8b38754969586a8b542a5b873b863b563b263a1526532b1325132a2b8b3875386a8b5b873b863b563b2636532b3875386b873b86386326532 box12112_19_gram467_run0_eq (box12112_19_gram467_run32_eq)

def box12112_19_gram467 : Tree 12 := .close 34 0x324142a543b2425151baa2b8b38754969586a8b542a5b873b863b563b263a1526532b1325132a2b8b3875386a8b5b873b863b563b2636532b3875386b873b86386326532
private theorem box12112_19_gram467_checked : box12112_19_gram467.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram463_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram467_run (by decide +kernel)

def box12112_19_gram463 : Tree 12 := .split 39 0xb387b873b832b387b873b263b832b387b873b263b832b387b873b832b263b387b873b863b387b873b863b387b873b863b372b263b372b276768386324210728372635382b1628652653251322130 3 6 (5276488015076) box12112_19_gram464 box12112_19_gram467
private theorem box12112_19_gram463_checked : box12112_19_gram463.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram461_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram463_run box12112_19_gram463_left_eq box12112_19_gram463_right_eq box12112_19_gram464_checked box12112_19_gram467_checked

def box12112_19_gram461 : Tree 12 := .split 1 0x8652 2 3 (72214868634466) box12112_19_gram462 box12112_19_gram463
private theorem box12112_19_gram461_checked : box12112_19_gram461.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram437_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram461_run box12112_19_gram461_left_eq box12112_19_gram461_right_eq box12112_19_gram462_checked box12112_19_gram463_checked

def box12112_19_gram437 : Tree 12 := .split 3 0x512050636532 2 8 (-92719166090921) box12112_19_gram438 box12112_19_gram461
theorem box12112_19_gram437_checked : box12112_19_gram437.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram401_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram437_run box12112_19_gram437_left_eq box12112_19_gram437_right_eq box12112_19_gram438_checked box12112_19_gram461_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
