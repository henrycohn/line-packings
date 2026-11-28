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
private def box12112_19_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram401_left.bind (run row12112Orientation.signs 4 0xb263726350636532))).map Grid.toRows)
private def box12112_19_gram402_run0 : Option (Grid 12) := box12112_19_gram402_run0Rows.map Grid.ofRows
private theorem box12112_19_gram402_run0_eq : (box12112_19_gram401_left.bind (run row12112Orientation.signs 4 0xb263726350636532)) = box12112_19_gram402_run0 := by decide +kernel

private theorem box12112_19_gram402_run : box12112_19_gram401_left.bind (run row12112Orientation.signs 4 0xb263726350636532) = box12112_19_gram402_run0 :=
  box12112_19_gram402_run0_eq

private def box12112_19_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram402_run0 0 0 2 8 (-92719166090921) false).map Grid.toRows)
private def box12112_19_gram402_left : Option (Grid 12) := box12112_19_gram402_leftRows.map Grid.ofRows
private theorem box12112_19_gram402_left_eq : splitChild? row12112Orientation.signs box12112_19_gram402_run0 0 0 2 8 (-92719166090921) false = box12112_19_gram402_left := by decide +kernel

private def box12112_19_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram402_run0 0 0 2 8 (-92719166090921) true).map Grid.toRows)
private def box12112_19_gram402_right : Option (Grid 12) := box12112_19_gram402_rightRows.map Grid.ofRows
private theorem box12112_19_gram402_right_eq : splitChild? row12112Orientation.signs box12112_19_gram402_run0 0 0 2 8 (-92719166090921) true = box12112_19_gram402_right := by decide +kernel

private def box12112_19_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram402_left.bind (run row12112Orientation.signs 1 0x5120))).map Grid.toRows)
private def box12112_19_gram403_run0 : Option (Grid 12) := box12112_19_gram403_run0Rows.map Grid.ofRows
private theorem box12112_19_gram403_run0_eq : (box12112_19_gram402_left.bind (run row12112Orientation.signs 1 0x5120)) = box12112_19_gram403_run0 := by decide +kernel

private theorem box12112_19_gram403_run : box12112_19_gram402_left.bind (run row12112Orientation.signs 1 0x5120) = box12112_19_gram403_run0 :=
  box12112_19_gram403_run0_eq

private def box12112_19_gram403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram403_run0 0 0 2 3 (72214868634466) false).map Grid.toRows)
private def box12112_19_gram403_left : Option (Grid 12) := box12112_19_gram403_leftRows.map Grid.ofRows
private theorem box12112_19_gram403_left_eq : splitChild? row12112Orientation.signs box12112_19_gram403_run0 0 0 2 3 (72214868634466) false = box12112_19_gram403_left := by decide +kernel

private def box12112_19_gram403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram403_run0 0 0 2 3 (72214868634466) true).map Grid.toRows)
private def box12112_19_gram403_right : Option (Grid 12) := box12112_19_gram403_rightRows.map Grid.ofRows
private theorem box12112_19_gram403_right_eq : splitChild? row12112Orientation.signs box12112_19_gram403_run0 0 0 2 3 (72214868634466) true = box12112_19_gram403_right := by decide +kernel

private def box12112_19_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram403_left.bind (run row12112Orientation.signs 6 0x728386528152653251322130))).map Grid.toRows)
private def box12112_19_gram404_run0 : Option (Grid 12) := box12112_19_gram404_run0Rows.map Grid.ofRows
private theorem box12112_19_gram404_run0_eq : (box12112_19_gram403_left.bind (run row12112Orientation.signs 6 0x728386528152653251322130)) = box12112_19_gram404_run0 := by decide +kernel

private theorem box12112_19_gram404_run : box12112_19_gram403_left.bind (run row12112Orientation.signs 6 0x728386528152653251322130) = box12112_19_gram404_run0 :=
  box12112_19_gram404_run0_eq

private def box12112_19_gram404_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram404_run0 0 0 3 6 (-18512424242896) false).map Grid.toRows)
private def box12112_19_gram404_left : Option (Grid 12) := box12112_19_gram404_leftRows.map Grid.ofRows
private theorem box12112_19_gram404_left_eq : splitChild? row12112Orientation.signs box12112_19_gram404_run0 0 0 3 6 (-18512424242896) false = box12112_19_gram404_left := by decide +kernel

private def box12112_19_gram404_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram404_run0 0 0 3 6 (-18512424242896) true).map Grid.toRows)
private def box12112_19_gram404_right : Option (Grid 12) := box12112_19_gram404_rightRows.map Grid.ofRows
private theorem box12112_19_gram404_right_eq : splitChild? row12112Orientation.signs box12112_19_gram404_run0 0 0 3 6 (-18512424242896) true = box12112_19_gram404_right := by decide +kernel

private def box12112_19_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram404_left.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b372b263b372b263b372b276b165768386326532))).map Grid.toRows)
private def box12112_19_gram405_run0 : Option (Grid 12) := box12112_19_gram405_run0Rows.map Grid.ofRows
private theorem box12112_19_gram405_run0_eq : (box12112_19_gram404_left.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b372b263b372b263b372b276b165768386326532)) = box12112_19_gram405_run0 := by decide +kernel

private theorem box12112_19_gram405_run : box12112_19_gram404_left.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b372b263b372b263b372b276b165768386326532) = box12112_19_gram405_run0 :=
  box12112_19_gram405_run0_eq

private def box12112_19_gram405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram405_run0 0 0 2 8 (-104195473702613) false).map Grid.toRows)
private def box12112_19_gram405_left : Option (Grid 12) := box12112_19_gram405_leftRows.map Grid.ofRows
private theorem box12112_19_gram405_left_eq : splitChild? row12112Orientation.signs box12112_19_gram405_run0 0 0 2 8 (-104195473702613) false = box12112_19_gram405_left := by decide +kernel

private def box12112_19_gram405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram405_run0 0 0 2 8 (-104195473702613) true).map Grid.toRows)
private def box12112_19_gram405_right : Option (Grid 12) := box12112_19_gram405_rightRows.map Grid.ofRows
private theorem box12112_19_gram405_right_eq : splitChild? row12112Orientation.signs box12112_19_gram405_run0 0 0 2 8 (-104195473702613) true = box12112_19_gram405_right := by decide +kernel

private def box12112_19_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram405_left.bind (run row12112Orientation.signs 27 0x107371b2703272b1b271b1a5b563b263b372b321b1a5a194b563b2639182b372713292867283b263658253825182b3728632b1328132))).map Grid.toRows)
private def box12112_19_gram406_run0 : Option (Grid 12) := box12112_19_gram406_run0Rows.map Grid.ofRows
private theorem box12112_19_gram406_run0_eq : (box12112_19_gram405_left.bind (run row12112Orientation.signs 27 0x107371b2703272b1b271b1a5b563b263b372b321b1a5a194b563b2639182b372713292867283b263658253825182b3728632b1328132)) = box12112_19_gram406_run0 := by decide +kernel

private theorem box12112_19_gram406_run : box12112_19_gram405_left.bind (run row12112Orientation.signs 27 0x107371b2703272b1b271b1a5b563b263b372b321b1a5a194b563b2639182b372713292867283b263658253825182b3728632b1328132) = box12112_19_gram406_run0 :=
  box12112_19_gram406_run0_eq

def box12112_19_gram406 : Tree 12 := .close 27 0x107371b2703272b1b271b1a5b563b263b372b321b1a5a194b563b2639182b372713292867283b263658253825182b3728632b1328132
private theorem box12112_19_gram406_checked : box12112_19_gram406.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram405_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram406_run (by decide +kernel)

private def box12112_19_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram405_right.bind (run row12112Orientation.signs 32 0xb1a5a1949182815251ba9286b1a58673b5636582a182b132a251b387a8b5a28576b3b8738673b563b2636582a182b832a251b387a8b5a28576b3b8738673b563b2636582a182b832a251b387a8b5a28576b3b8738673b563b2636582a182b832b387b263b832b387a8b576b3b873b263b832b387b8738673b863b563b2636582a251b387b873b863b38776b3b873b863b372b263b372a194728353829182518286328132))).map Grid.toRows)
private def box12112_19_gram407_run0 : Option (Grid 12) := box12112_19_gram407_run0Rows.map Grid.ofRows
private theorem box12112_19_gram407_run0_eq : (box12112_19_gram405_right.bind (run row12112Orientation.signs 32 0xb1a5a1949182815251ba9286b1a58673b5636582a182b132a251b387a8b5a28576b3b8738673b563b2636582a182b832a251b387a8b5a28576b3b8738673b563b2636582a182b832a251b387a8b5a28576b3b8738673b563b2636582a182b832b387b263b832b387a8b576b3b873b263b832b387b8738673b863b563b2636582a251b387b873b863b38776b3b873b863b372b263b372a194728353829182518286328132)) = box12112_19_gram407_run0 := by decide +kernel

private def box12112_19_gram407_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram407_run0.bind (run row12112Orientation.signs 32 0xb1a5a1949182815251ba9286b1a58673b5636582a182b132a251b387a8b5a28576b3b8738673b563b2636582a182b832a251b387a8b5a28576b3b8738673b563b2636582a182b832a251b387a8b5a28576b3b8738673b563b2636582a182b832b387b263))).map Grid.toRows)
private def box12112_19_gram407_run32 : Option (Grid 12) := box12112_19_gram407_run32Rows.map Grid.ofRows
private theorem box12112_19_gram407_run32_eq : (box12112_19_gram407_run0.bind (run row12112Orientation.signs 32 0xb1a5a1949182815251ba9286b1a58673b5636582a182b132a251b387a8b5a28576b3b8738673b563b2636582a182b832a251b387a8b5a28576b3b8738673b563b2636582a182b832a251b387a8b5a28576b3b8738673b563b2636582a182b832b387b263)) = box12112_19_gram407_run32 := by decide +kernel

private def box12112_19_gram407_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram407_run32.bind (run row12112Orientation.signs 18 0xb1a5a1949182815251ba9286b1a58673b5636582a182b132a251b387a8b5a28576b3b873))).map Grid.toRows)
private def box12112_19_gram407_run64 : Option (Grid 12) := box12112_19_gram407_run64Rows.map Grid.ofRows
private theorem box12112_19_gram407_run64_eq : (box12112_19_gram407_run32.bind (run row12112Orientation.signs 18 0xb1a5a1949182815251ba9286b1a58673b5636582a182b132a251b387a8b5a28576b3b873)) = box12112_19_gram407_run64 := by decide +kernel

private theorem box12112_19_gram407_run : box12112_19_gram405_right.bind (run row12112Orientation.signs 82 0xb1a5a1949182815251ba9286b1a58673b5636582a182b132a251b387a8b5a28576b3b8738673b563b2636582a182b832a251b387a8b5a28576b3b8738673b563b2636582a182b832a251b387a8b5a28576b3b8738673b563b2636582a182b832b387b263b832b387a8b576b3b873b263b832b387b8738673b863b563b2636582a251b387b873b863b38776b3b873b863b372b263b372a194728353829182518286328132) = box12112_19_gram407_run64 :=
  run_from_eq row12112Orientation.signs 32 50 0xb1a5a1949182815251ba9286b1a58673b5636582a182b132a251b387a8b5a28576b3b8738673b563b2636582a182b832a251b387a8b5a28576b3b8738673b563b2636582a182b832a251b387a8b5a28576b3b8738673b563b2636582a182b832b387b263b832b387a8b576b3b873b263b832b387b8738673b863b563b2636582a251b387b873b863b38776b3b873b863b372b263b372a194728353829182518286328132 box12112_19_gram407_run0_eq (run_from_eq row12112Orientation.signs 32 18 0xb1a5a1949182815251ba9286b1a58673b5636582a182b132a251b387a8b5a28576b3b8738673b563b2636582a182b832a251b387a8b5a28576b3b8738673b563b2636582a182b832a251b387a8b5a28576b3b8738673b563b2636582a182b832b387b263 box12112_19_gram407_run32_eq (box12112_19_gram407_run64_eq))

def box12112_19_gram407 : Tree 12 := .close 82 0xb1a5a1949182815251ba9286b1a58673b5636582a182b132a251b387a8b5a28576b3b8738673b563b2636582a182b832a251b387a8b5a28576b3b8738673b563b2636582a182b832a251b387a8b5a28576b3b8738673b563b2636582a182b832b387b263b832b387a8b576b3b873b263b832b387b8738673b863b563b2636582a251b387b873b863b38776b3b873b863b372b263b372a194728353829182518286328132
private theorem box12112_19_gram407_checked : box12112_19_gram407.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram405_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram407_run (by decide +kernel)

def box12112_19_gram405 : Tree 12 := .split 15 0xb263b372b263b372b263b372b263b372b263b372b276b165768386326532 2 8 (-104195473702613) box12112_19_gram406 box12112_19_gram407
private theorem box12112_19_gram405_checked : box12112_19_gram405.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram404_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram405_run box12112_19_gram405_left_eq box12112_19_gram405_right_eq box12112_19_gram406_checked box12112_19_gram407_checked

private def box12112_19_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram404_right.bind (run row12112Orientation.signs 11 0xb263b372b263b372b263b372b263b376b16576837632))).map Grid.toRows)
private def box12112_19_gram408_run0 : Option (Grid 12) := box12112_19_gram408_run0Rows.map Grid.ofRows
private theorem box12112_19_gram408_run0_eq : (box12112_19_gram404_right.bind (run row12112Orientation.signs 11 0xb263b372b263b372b263b372b263b376b16576837632)) = box12112_19_gram408_run0 := by decide +kernel

private theorem box12112_19_gram408_run : box12112_19_gram404_right.bind (run row12112Orientation.signs 11 0xb263b372b263b372b263b372b263b376b16576837632) = box12112_19_gram408_run0 :=
  box12112_19_gram408_run0_eq

private def box12112_19_gram408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram408_run0 0 0 2 8 (-104195473702613) false).map Grid.toRows)
private def box12112_19_gram408_left : Option (Grid 12) := box12112_19_gram408_leftRows.map Grid.ofRows
private theorem box12112_19_gram408_left_eq : splitChild? row12112Orientation.signs box12112_19_gram408_run0 0 0 2 8 (-104195473702613) false = box12112_19_gram408_left := by decide +kernel

private def box12112_19_gram408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram408_run0 0 0 2 8 (-104195473702613) true).map Grid.toRows)
private def box12112_19_gram408_right : Option (Grid 12) := box12112_19_gram408_rightRows.map Grid.ofRows
private theorem box12112_19_gram408_right_eq : splitChild? row12112Orientation.signs box12112_19_gram408_run0 0 0 2 8 (-104195473702613) true = box12112_19_gram408_right := by decide +kernel

private def box12112_19_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram408_left.bind (run row12112Orientation.signs 2 0xb3727283))).map Grid.toRows)
private def box12112_19_gram409_run0 : Option (Grid 12) := box12112_19_gram409_run0Rows.map Grid.ofRows
private theorem box12112_19_gram409_run0_eq : (box12112_19_gram408_left.bind (run row12112Orientation.signs 2 0xb3727283)) = box12112_19_gram409_run0 := by decide +kernel

private theorem box12112_19_gram409_run : box12112_19_gram408_left.bind (run row12112Orientation.signs 2 0xb3727283) = box12112_19_gram409_run0 :=
  box12112_19_gram409_run0_eq

private def box12112_19_gram409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram409_run0 0 0 2 3 (64155943932183) false).map Grid.toRows)
private def box12112_19_gram409_left : Option (Grid 12) := box12112_19_gram409_leftRows.map Grid.ofRows
private theorem box12112_19_gram409_left_eq : splitChild? row12112Orientation.signs box12112_19_gram409_run0 0 0 2 3 (64155943932183) false = box12112_19_gram409_left := by decide +kernel

private def box12112_19_gram409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram409_run0 0 0 2 3 (64155943932183) true).map Grid.toRows)
private def box12112_19_gram409_right : Option (Grid 12) := box12112_19_gram409_rightRows.map Grid.ofRows
private theorem box12112_19_gram409_right_eq : splitChild? row12112Orientation.signs box12112_19_gram409_run0 0 0 2 3 (64155943932183) true = box12112_19_gram409_right := by decide +kernel

private def box12112_19_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram409_left.bind (run row12112Orientation.signs 11 0xb1a5a194b56365825382918251828632b13281322130))).map Grid.toRows)
private def box12112_19_gram410_run0 : Option (Grid 12) := box12112_19_gram410_run0Rows.map Grid.ofRows
private theorem box12112_19_gram410_run0_eq : (box12112_19_gram409_left.bind (run row12112Orientation.signs 11 0xb1a5a194b56365825382918251828632b13281322130)) = box12112_19_gram410_run0 := by decide +kernel

private theorem box12112_19_gram410_run : box12112_19_gram409_left.bind (run row12112Orientation.signs 11 0xb1a5a194b56365825382918251828632b13281322130) = box12112_19_gram410_run0 :=
  box12112_19_gram410_run0_eq

def box12112_19_gram410 : Tree 12 := .close 11 0xb1a5a194b56365825382918251828632b13281322130
private theorem box12112_19_gram410_checked : box12112_19_gram410.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram409_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram410_run (by decide +kernel)

private def box12112_19_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram409_right.bind (run row12112Orientation.signs 14 0xb1a5a1949183b56365825382518293628632b1328132513292712130))).map Grid.toRows)
private def box12112_19_gram411_run0 : Option (Grid 12) := box12112_19_gram411_run0Rows.map Grid.ofRows
private theorem box12112_19_gram411_run0_eq : (box12112_19_gram409_right.bind (run row12112Orientation.signs 14 0xb1a5a1949183b56365825382518293628632b1328132513292712130)) = box12112_19_gram411_run0 := by decide +kernel

private theorem box12112_19_gram411_run : box12112_19_gram409_right.bind (run row12112Orientation.signs 14 0xb1a5a1949183b56365825382518293628632b1328132513292712130) = box12112_19_gram411_run0 :=
  box12112_19_gram411_run0_eq

def box12112_19_gram411 : Tree 12 := .close 14 0xb1a5a1949183b56365825382518293628632b1328132513292712130
private theorem box12112_19_gram411_checked : box12112_19_gram411.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram409_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram411_run (by decide +kernel)

def box12112_19_gram409 : Tree 12 := .split 2 0xb3727283 2 3 (64155943932183) box12112_19_gram410 box12112_19_gram411
private theorem box12112_19_gram409_checked : box12112_19_gram409.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram408_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram409_run box12112_19_gram409_left_eq box12112_19_gram409_right_eq box12112_19_gram410_checked box12112_19_gram411_checked

private def box12112_19_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram408_right.bind (run row12112Orientation.signs 24 0x825151bab1a5b563a182b132a251b387a8b5b873b863b563b2636532b387a194b873b863538291825182b37286328132))).map Grid.toRows)
private def box12112_19_gram412_run0 : Option (Grid 12) := box12112_19_gram412_run0Rows.map Grid.ofRows
private theorem box12112_19_gram412_run0_eq : (box12112_19_gram408_right.bind (run row12112Orientation.signs 24 0x825151bab1a5b563a182b132a251b387a8b5b873b863b563b2636532b387a194b873b863538291825182b37286328132)) = box12112_19_gram412_run0 := by decide +kernel

private theorem box12112_19_gram412_run : box12112_19_gram408_right.bind (run row12112Orientation.signs 24 0x825151bab1a5b563a182b132a251b387a8b5b873b863b563b2636532b387a194b873b863538291825182b37286328132) = box12112_19_gram412_run0 :=
  box12112_19_gram412_run0_eq

def box12112_19_gram412 : Tree 12 := .close 24 0x825151bab1a5b563a182b132a251b387a8b5b873b863b563b2636532b387a194b873b863538291825182b37286328132
private theorem box12112_19_gram412_checked : box12112_19_gram412.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram408_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram412_run (by decide +kernel)

def box12112_19_gram408 : Tree 12 := .split 11 0xb263b372b263b372b263b372b263b376b16576837632 2 8 (-104195473702613) box12112_19_gram409 box12112_19_gram412
private theorem box12112_19_gram408_checked : box12112_19_gram408.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram404_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram408_run box12112_19_gram408_left_eq box12112_19_gram408_right_eq box12112_19_gram409_checked box12112_19_gram412_checked

def box12112_19_gram404 : Tree 12 := .split 6 0x728386528152653251322130 3 6 (-18512424242896) box12112_19_gram405 box12112_19_gram408
private theorem box12112_19_gram404_checked : box12112_19_gram404.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram403_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram404_run box12112_19_gram404_left_eq box12112_19_gram404_right_eq box12112_19_gram405_checked box12112_19_gram408_checked

private def box12112_19_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram403_right.bind (run row12112Orientation.signs 3 0x927172832130))).map Grid.toRows)
private def box12112_19_gram413_run0 : Option (Grid 12) := box12112_19_gram413_run0Rows.map Grid.ofRows
private theorem box12112_19_gram413_run0_eq : (box12112_19_gram403_right.bind (run row12112Orientation.signs 3 0x927172832130)) = box12112_19_gram413_run0 := by decide +kernel

private theorem box12112_19_gram413_run : box12112_19_gram403_right.bind (run row12112Orientation.signs 3 0x927172832130) = box12112_19_gram413_run0 :=
  box12112_19_gram413_run0_eq

private def box12112_19_gram413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram413_run0 0 0 3 6 (-18512424242896) false).map Grid.toRows)
private def box12112_19_gram413_left : Option (Grid 12) := box12112_19_gram413_leftRows.map Grid.ofRows
private theorem box12112_19_gram413_left_eq : splitChild? row12112Orientation.signs box12112_19_gram413_run0 0 0 3 6 (-18512424242896) false = box12112_19_gram413_left := by decide +kernel

private def box12112_19_gram413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram413_run0 0 0 3 6 (-18512424242896) true).map Grid.toRows)
private def box12112_19_gram413_right : Option (Grid 12) := box12112_19_gram413_rightRows.map Grid.ofRows
private theorem box12112_19_gram413_right_eq : splitChild? row12112Orientation.signs box12112_19_gram413_run0 0 0 3 6 (-18512424242896) true = box12112_19_gram413_right := by decide +kernel

private def box12112_19_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram413_left.bind (run row12112Orientation.signs 5 0x72639362863261326032))).map Grid.toRows)
private def box12112_19_gram414_run0 : Option (Grid 12) := box12112_19_gram414_run0Rows.map Grid.ofRows
private theorem box12112_19_gram414_run0_eq : (box12112_19_gram413_left.bind (run row12112Orientation.signs 5 0x72639362863261326032)) = box12112_19_gram414_run0 := by decide +kernel

private theorem box12112_19_gram414_run : box12112_19_gram413_left.bind (run row12112Orientation.signs 5 0x72639362863261326032) = box12112_19_gram414_run0 :=
  box12112_19_gram414_run0_eq

private def box12112_19_gram414_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram414_run0 0 0 2 8 (-104195473702613) false).map Grid.toRows)
private def box12112_19_gram414_left : Option (Grid 12) := box12112_19_gram414_leftRows.map Grid.ofRows
private theorem box12112_19_gram414_left_eq : splitChild? row12112Orientation.signs box12112_19_gram414_run0 0 0 2 8 (-104195473702613) false = box12112_19_gram414_left := by decide +kernel

private def box12112_19_gram414_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram414_run0 0 0 2 8 (-104195473702613) true).map Grid.toRows)
private def box12112_19_gram414_right : Option (Grid 12) := box12112_19_gram414_rightRows.map Grid.ofRows
private theorem box12112_19_gram414_right_eq : splitChild? row12112Orientation.signs box12112_19_gram414_run0 0 0 2 8 (-104195473702613) true = box12112_19_gram414_right := by decide +kernel

private def box12112_19_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram414_left.bind (run row12112Orientation.signs 8 0x82968632829692717283918386328132))).map Grid.toRows)
private def box12112_19_gram415_run0 : Option (Grid 12) := box12112_19_gram415_run0Rows.map Grid.ofRows
private theorem box12112_19_gram415_run0_eq : (box12112_19_gram414_left.bind (run row12112Orientation.signs 8 0x82968632829692717283918386328132)) = box12112_19_gram415_run0 := by decide +kernel

private theorem box12112_19_gram415_run : box12112_19_gram414_left.bind (run row12112Orientation.signs 8 0x82968632829692717283918386328132) = box12112_19_gram415_run0 :=
  box12112_19_gram415_run0_eq

def box12112_19_gram415 : Tree 12 := .close 8 0x82968632829692717283918386328132
private theorem box12112_19_gram415_checked : box12112_19_gram415.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram414_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram415_run (by decide +kernel)

private def box12112_19_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram414_right.bind (run row12112Orientation.signs 30 0x864186908490619890868491869091829082905280329271907190319286806395829182863281329271928686738173763271327032503272835382))).map Grid.toRows)
private def box12112_19_gram416_run0 : Option (Grid 12) := box12112_19_gram416_run0Rows.map Grid.ofRows
private theorem box12112_19_gram416_run0_eq : (box12112_19_gram414_right.bind (run row12112Orientation.signs 30 0x864186908490619890868491869091829082905280329271907190319286806395829182863281329271928686738173763271327032503272835382)) = box12112_19_gram416_run0 := by decide +kernel

private theorem box12112_19_gram416_run : box12112_19_gram414_right.bind (run row12112Orientation.signs 30 0x864186908490619890868491869091829082905280329271907190319286806395829182863281329271928686738173763271327032503272835382) = box12112_19_gram416_run0 :=
  box12112_19_gram416_run0_eq

def box12112_19_gram416 : Tree 12 := .close 30 0x864186908490619890868491869091829082905280329271907190319286806395829182863281329271928686738173763271327032503272835382
private theorem box12112_19_gram416_checked : box12112_19_gram416.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram414_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram416_run (by decide +kernel)

def box12112_19_gram414 : Tree 12 := .split 5 0x72639362863261326032 2 8 (-104195473702613) box12112_19_gram415 box12112_19_gram416
private theorem box12112_19_gram414_checked : box12112_19_gram414.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram413_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram414_run box12112_19_gram414_left_eq box12112_19_gram414_right_eq box12112_19_gram415_checked box12112_19_gram416_checked

private def box12112_19_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram413_right.bind (run row12112Orientation.signs 3 0x726393626032))).map Grid.toRows)
private def box12112_19_gram417_run0 : Option (Grid 12) := box12112_19_gram417_run0Rows.map Grid.ofRows
private theorem box12112_19_gram417_run0_eq : (box12112_19_gram413_right.bind (run row12112Orientation.signs 3 0x726393626032)) = box12112_19_gram417_run0 := by decide +kernel

private theorem box12112_19_gram417_run : box12112_19_gram413_right.bind (run row12112Orientation.signs 3 0x726393626032) = box12112_19_gram417_run0 :=
  box12112_19_gram417_run0_eq

private def box12112_19_gram417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram417_run0 0 0 2 8 (-104195473702613) false).map Grid.toRows)
private def box12112_19_gram417_left : Option (Grid 12) := box12112_19_gram417_leftRows.map Grid.ofRows
private theorem box12112_19_gram417_left_eq : splitChild? row12112Orientation.signs box12112_19_gram417_run0 0 0 2 8 (-104195473702613) false = box12112_19_gram417_left := by decide +kernel

private def box12112_19_gram417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram417_run0 0 0 2 8 (-104195473702613) true).map Grid.toRows)
private def box12112_19_gram417_right : Option (Grid 12) := box12112_19_gram417_rightRows.map Grid.ofRows
private theorem box12112_19_gram417_right_eq : splitChild? row12112Orientation.signs box12112_19_gram417_run0 0 0 2 8 (-104195473702613) true = box12112_19_gram417_right := by decide +kernel

private def box12112_19_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram417_left.bind (run row12112Orientation.signs 8 0x90717063903176837283918386328132))).map Grid.toRows)
private def box12112_19_gram418_run0 : Option (Grid 12) := box12112_19_gram418_run0Rows.map Grid.ofRows
private theorem box12112_19_gram418_run0_eq : (box12112_19_gram417_left.bind (run row12112Orientation.signs 8 0x90717063903176837283918386328132)) = box12112_19_gram418_run0 := by decide +kernel

private theorem box12112_19_gram418_run : box12112_19_gram417_left.bind (run row12112Orientation.signs 8 0x90717063903176837283918386328132) = box12112_19_gram418_run0 :=
  box12112_19_gram418_run0_eq

private def box12112_19_gram418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram418_run0 0 0 2 3 (80273793336749) false).map Grid.toRows)
private def box12112_19_gram418_left : Option (Grid 12) := box12112_19_gram418_leftRows.map Grid.ofRows
private theorem box12112_19_gram418_left_eq : splitChild? row12112Orientation.signs box12112_19_gram418_run0 0 0 2 3 (80273793336749) false = box12112_19_gram418_left := by decide +kernel

private def box12112_19_gram418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram418_run0 0 0 2 3 (80273793336749) true).map Grid.toRows)
private def box12112_19_gram418_right : Option (Grid 12) := box12112_19_gram418_rightRows.map Grid.ofRows
private theorem box12112_19_gram418_right_eq : splitChild? row12112Orientation.signs box12112_19_gram418_run0 0 0 2 3 (80273793336749) true = box12112_19_gram418_right := by decide +kernel

private def box12112_19_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram418_left.bind (run row12112Orientation.signs 32 0x805484615461869061989065806395825182653281329271907186907283918371837063538295629362906286528152863265328132613251326032503292712130))).map Grid.toRows)
private def box12112_19_gram419_run0 : Option (Grid 12) := box12112_19_gram419_run0Rows.map Grid.ofRows
private theorem box12112_19_gram419_run0_eq : (box12112_19_gram418_left.bind (run row12112Orientation.signs 32 0x805484615461869061989065806395825182653281329271907186907283918371837063538295629362906286528152863265328132613251326032503292712130)) = box12112_19_gram419_run0 := by decide +kernel

private def box12112_19_gram419_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram419_run0.bind (run row12112Orientation.signs 1 0x8054))).map Grid.toRows)
private def box12112_19_gram419_run32 : Option (Grid 12) := box12112_19_gram419_run32Rows.map Grid.ofRows
private theorem box12112_19_gram419_run32_eq : (box12112_19_gram419_run0.bind (run row12112Orientation.signs 1 0x8054)) = box12112_19_gram419_run32 := by decide +kernel

private theorem box12112_19_gram419_run : box12112_19_gram418_left.bind (run row12112Orientation.signs 33 0x805484615461869061989065806395825182653281329271907186907283918371837063538295629362906286528152863265328132613251326032503292712130) = box12112_19_gram419_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x805484615461869061989065806395825182653281329271907186907283918371837063538295629362906286528152863265328132613251326032503292712130 box12112_19_gram419_run0_eq (box12112_19_gram419_run32_eq)

def box12112_19_gram419 : Tree 12 := .close 33 0x805484615461869061989065806395825182653281329271907186907283918371837063538295629362906286528152863265328132613251326032503292712130
private theorem box12112_19_gram419_checked : box12112_19_gram419.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram418_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram419_run (by decide +kernel)

private def box12112_19_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram418_right.bind (run row12112Orientation.signs 3 0x829686329271))).map Grid.toRows)
private def box12112_19_gram420_run0 : Option (Grid 12) := box12112_19_gram420_run0Rows.map Grid.ofRows
private theorem box12112_19_gram420_run0_eq : (box12112_19_gram418_right.bind (run row12112Orientation.signs 3 0x829686329271)) = box12112_19_gram420_run0 := by decide +kernel

private theorem box12112_19_gram420_run : box12112_19_gram418_right.bind (run row12112Orientation.signs 3 0x829686329271) = box12112_19_gram420_run0 :=
  box12112_19_gram420_run0_eq

def box12112_19_gram420 : Tree 12 := .close 3 0x829686329271
private theorem box12112_19_gram420_checked : box12112_19_gram420.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram418_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram420_run (by decide +kernel)

def box12112_19_gram418 : Tree 12 := .split 8 0x90717063903176837283918386328132 2 3 (80273793336749) box12112_19_gram419 box12112_19_gram420
private theorem box12112_19_gram418_checked : box12112_19_gram418.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram417_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram418_run box12112_19_gram418_left_eq box12112_19_gram418_right_eq box12112_19_gram419_checked box12112_19_gram420_checked

private def box12112_19_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram417_right.bind (run row12112Orientation.signs 29 0xb263b372b263b372b263b372b263b372b263b372a194b2639182b3729286b27676836582518286328132b1658173865265327132513272835382))).map Grid.toRows)
private def box12112_19_gram421_run0 : Option (Grid 12) := box12112_19_gram421_run0Rows.map Grid.ofRows
private theorem box12112_19_gram421_run0_eq : (box12112_19_gram417_right.bind (run row12112Orientation.signs 29 0xb263b372b263b372b263b372b263b372b263b372a194b2639182b3729286b27676836582518286328132b1658173865265327132513272835382)) = box12112_19_gram421_run0 := by decide +kernel

private theorem box12112_19_gram421_run : box12112_19_gram417_right.bind (run row12112Orientation.signs 29 0xb263b372b263b372b263b372b263b372b263b372a194b2639182b3729286b27676836582518286328132b1658173865265327132513272835382) = box12112_19_gram421_run0 :=
  box12112_19_gram421_run0_eq

private def box12112_19_gram421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram421_run0 0 0 2 3 (80273793336749) false).map Grid.toRows)
private def box12112_19_gram421_left : Option (Grid 12) := box12112_19_gram421_leftRows.map Grid.ofRows
private theorem box12112_19_gram421_left_eq : splitChild? row12112Orientation.signs box12112_19_gram421_run0 0 0 2 3 (80273793336749) false = box12112_19_gram421_left := by decide +kernel

private def box12112_19_gram421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram421_run0 0 0 2 3 (80273793336749) true).map Grid.toRows)
private def box12112_19_gram421_right : Option (Grid 12) := box12112_19_gram421_rightRows.map Grid.ofRows
private theorem box12112_19_gram421_right_eq : splitChild? row12112Orientation.signs box12112_19_gram421_run0 0 0 2 3 (80273793336749) true = box12112_19_gram421_right := by decide +kernel

private def box12112_19_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram421_left.bind (run row12112Orientation.signs 13 0x21b7b1a5a19472837183b563b263538291825182b37265328132))).map Grid.toRows)
private def box12112_19_gram422_run0 : Option (Grid 12) := box12112_19_gram422_run0Rows.map Grid.ofRows
private theorem box12112_19_gram422_run0_eq : (box12112_19_gram421_left.bind (run row12112Orientation.signs 13 0x21b7b1a5a19472837183b563b263538291825182b37265328132)) = box12112_19_gram422_run0 := by decide +kernel

private theorem box12112_19_gram422_run : box12112_19_gram421_left.bind (run row12112Orientation.signs 13 0x21b7b1a5a19472837183b563b263538291825182b37265328132) = box12112_19_gram422_run0 :=
  box12112_19_gram422_run0_eq

def box12112_19_gram422 : Tree 12 := .close 13 0x21b7b1a5a19472837183b563b263538291825182b37265328132
private theorem box12112_19_gram422_checked : box12112_19_gram422.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram421_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram422_run (by decide +kernel)

private def box12112_19_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram421_right.bind (run row12112Orientation.signs 29 0xb762763272b1b271326163216198b1a5a194728391837183b563b263a982938253825182b372b1729362863265328132613251329271a2512130))).map Grid.toRows)
private def box12112_19_gram423_run0 : Option (Grid 12) := box12112_19_gram423_run0Rows.map Grid.ofRows
private theorem box12112_19_gram423_run0_eq : (box12112_19_gram421_right.bind (run row12112Orientation.signs 29 0xb762763272b1b271326163216198b1a5a194728391837183b563b263a982938253825182b372b1729362863265328132613251329271a2512130)) = box12112_19_gram423_run0 := by decide +kernel

private theorem box12112_19_gram423_run : box12112_19_gram421_right.bind (run row12112Orientation.signs 29 0xb762763272b1b271326163216198b1a5a194728391837183b563b263a982938253825182b372b1729362863265328132613251329271a2512130) = box12112_19_gram423_run0 :=
  box12112_19_gram423_run0_eq

def box12112_19_gram423 : Tree 12 := .close 29 0xb762763272b1b271326163216198b1a5a194728391837183b563b263a982938253825182b372b1729362863265328132613251329271a2512130
private theorem box12112_19_gram423_checked : box12112_19_gram423.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram421_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram423_run (by decide +kernel)

def box12112_19_gram421 : Tree 12 := .split 29 0xb263b372b263b372b263b372b263b372b263b372a194b2639182b3729286b27676836582518286328132b1658173865265327132513272835382 2 3 (80273793336749) box12112_19_gram422 box12112_19_gram423
private theorem box12112_19_gram421_checked : box12112_19_gram421.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram417_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram421_run box12112_19_gram421_left_eq box12112_19_gram421_right_eq box12112_19_gram422_checked box12112_19_gram423_checked

def box12112_19_gram417 : Tree 12 := .split 3 0x726393626032 2 8 (-104195473702613) box12112_19_gram418 box12112_19_gram421
private theorem box12112_19_gram417_checked : box12112_19_gram417.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram413_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram417_run box12112_19_gram417_left_eq box12112_19_gram417_right_eq box12112_19_gram418_checked box12112_19_gram421_checked

def box12112_19_gram413 : Tree 12 := .split 3 0x927172832130 3 6 (-18512424242896) box12112_19_gram414 box12112_19_gram417
private theorem box12112_19_gram413_checked : box12112_19_gram413.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram403_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram413_run box12112_19_gram413_left_eq box12112_19_gram413_right_eq box12112_19_gram414_checked box12112_19_gram417_checked

def box12112_19_gram403 : Tree 12 := .split 1 0x5120 2 3 (72214868634466) box12112_19_gram404 box12112_19_gram413
private theorem box12112_19_gram403_checked : box12112_19_gram403.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram402_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram403_run box12112_19_gram403_left_eq box12112_19_gram403_right_eq box12112_19_gram404_checked box12112_19_gram413_checked

private def box12112_19_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram402_right.bind (run row12112Orientation.signs 1 0x5120))).map Grid.toRows)
private def box12112_19_gram424_run0 : Option (Grid 12) := box12112_19_gram424_run0Rows.map Grid.ofRows
private theorem box12112_19_gram424_run0_eq : (box12112_19_gram402_right.bind (run row12112Orientation.signs 1 0x5120)) = box12112_19_gram424_run0 := by decide +kernel

private theorem box12112_19_gram424_run : box12112_19_gram402_right.bind (run row12112Orientation.signs 1 0x5120) = box12112_19_gram424_run0 :=
  box12112_19_gram424_run0_eq

private def box12112_19_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram424_run0 0 0 2 3 (72214868634466) false).map Grid.toRows)
private def box12112_19_gram424_left : Option (Grid 12) := box12112_19_gram424_leftRows.map Grid.ofRows
private theorem box12112_19_gram424_left_eq : splitChild? row12112Orientation.signs box12112_19_gram424_run0 0 0 2 3 (72214868634466) false = box12112_19_gram424_left := by decide +kernel

private def box12112_19_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram424_run0 0 0 2 3 (72214868634466) true).map Grid.toRows)
private def box12112_19_gram424_right : Option (Grid 12) := box12112_19_gram424_rightRows.map Grid.ofRows
private theorem box12112_19_gram424_right_eq : splitChild? row12112Orientation.signs box12112_19_gram424_run0 0 0 2 3 (72214868634466) true = box12112_19_gram424_right := by decide +kernel

private def box12112_19_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram424_left.bind (run row12112Orientation.signs 32 0xb1a5a194b56391825182b5326532b13281325132b3875386928686b382b3b873b273b263b832b387b873b263b8326532b3875386b873b863b263b387b873b8636532b387b873b863b3725386b276768386327283b162865265322130))).map Grid.toRows)
private def box12112_19_gram425_run0 : Option (Grid 12) := box12112_19_gram425_run0Rows.map Grid.ofRows
private theorem box12112_19_gram425_run0_eq : (box12112_19_gram424_left.bind (run row12112Orientation.signs 32 0xb1a5a194b56391825182b5326532b13281325132b3875386928686b382b3b873b273b263b832b387b873b263b8326532b3875386b873b863b263b387b873b8636532b387b873b863b3725386b276768386327283b162865265322130)) = box12112_19_gram425_run0 := by decide +kernel

private def box12112_19_gram425_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram425_run0.bind (run row12112Orientation.signs 14 0xb1a5a194b56391825182b5326532b13281325132b3875386928686b3))).map Grid.toRows)
private def box12112_19_gram425_run32 : Option (Grid 12) := box12112_19_gram425_run32Rows.map Grid.ofRows
private theorem box12112_19_gram425_run32_eq : (box12112_19_gram425_run0.bind (run row12112Orientation.signs 14 0xb1a5a194b56391825182b5326532b13281325132b3875386928686b3)) = box12112_19_gram425_run32 := by decide +kernel

private theorem box12112_19_gram425_run : box12112_19_gram424_left.bind (run row12112Orientation.signs 46 0xb1a5a194b56391825182b5326532b13281325132b3875386928686b382b3b873b273b263b832b387b873b263b8326532b3875386b873b863b263b387b873b8636532b387b873b863b3725386b276768386327283b162865265322130) = box12112_19_gram425_run32 :=
  run_from_eq row12112Orientation.signs 32 14 0xb1a5a194b56391825182b5326532b13281325132b3875386928686b382b3b873b273b263b832b387b873b263b8326532b3875386b873b863b263b387b873b8636532b387b873b863b3725386b276768386327283b162865265322130 box12112_19_gram425_run0_eq (box12112_19_gram425_run32_eq)

def box12112_19_gram425 : Tree 12 := .close 46 0xb1a5a194b56391825182b5326532b13281325132b3875386928686b382b3b873b273b263b832b387b873b263b8326532b3875386b873b863b263b387b873b8636532b387b873b863b3725386b276768386327283b162865265322130
private theorem box12112_19_gram425_checked : box12112_19_gram425.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram424_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram425_run (by decide +kernel)

private def box12112_19_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram424_right.bind (run row12112Orientation.signs 7 0x86328673763242107283b1622130))).map Grid.toRows)
private def box12112_19_gram426_run0 : Option (Grid 12) := box12112_19_gram426_run0Rows.map Grid.ofRows
private theorem box12112_19_gram426_run0_eq : (box12112_19_gram424_right.bind (run row12112Orientation.signs 7 0x86328673763242107283b1622130)) = box12112_19_gram426_run0 := by decide +kernel

private theorem box12112_19_gram426_run : box12112_19_gram424_right.bind (run row12112Orientation.signs 7 0x86328673763242107283b1622130) = box12112_19_gram426_run0 :=
  box12112_19_gram426_run0_eq

private def box12112_19_gram426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram426_run0 0 0 3 6 (-18512424242896) false).map Grid.toRows)
private def box12112_19_gram426_left : Option (Grid 12) := box12112_19_gram426_leftRows.map Grid.ofRows
private theorem box12112_19_gram426_left_eq : splitChild? row12112Orientation.signs box12112_19_gram426_run0 0 0 3 6 (-18512424242896) false = box12112_19_gram426_left := by decide +kernel

private def box12112_19_gram426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram426_run0 0 0 3 6 (-18512424242896) true).map Grid.toRows)
private def box12112_19_gram426_right : Option (Grid 12) := box12112_19_gram426_rightRows.map Grid.ofRows
private theorem box12112_19_gram426_right_eq : splitChild? row12112Orientation.signs box12112_19_gram426_run0 0 0 3 6 (-18512424242896) true = box12112_19_gram426_right := by decide +kernel

private def box12112_19_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram426_left.bind (run row12112Orientation.signs 2 0xb2767683))).map Grid.toRows)
private def box12112_19_gram427_run0 : Option (Grid 12) := box12112_19_gram427_run0Rows.map Grid.ofRows
private theorem box12112_19_gram427_run0_eq : (box12112_19_gram426_left.bind (run row12112Orientation.signs 2 0xb2767683)) = box12112_19_gram427_run0 := by decide +kernel

private theorem box12112_19_gram427_run : box12112_19_gram426_left.bind (run row12112Orientation.signs 2 0xb2767683) = box12112_19_gram427_run0 :=
  box12112_19_gram427_run0_eq

private def box12112_19_gram427_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram427_run0 0 0 2 8 (-81242858479229) false).map Grid.toRows)
private def box12112_19_gram427_left : Option (Grid 12) := box12112_19_gram427_leftRows.map Grid.ofRows
private theorem box12112_19_gram427_left_eq : splitChild? row12112Orientation.signs box12112_19_gram427_run0 0 0 2 8 (-81242858479229) false = box12112_19_gram427_left := by decide +kernel

private def box12112_19_gram427_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram427_run0 0 0 2 8 (-81242858479229) true).map Grid.toRows)
private def box12112_19_gram427_right : Option (Grid 12) := box12112_19_gram427_rightRows.map Grid.ofRows
private theorem box12112_19_gram427_right_eq : splitChild? row12112Orientation.signs box12112_19_gram427_run0 0 0 2 8 (-81242858479229) true = box12112_19_gram427_right := by decide +kernel

private def box12112_19_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram427_left.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b372b263b37292867283b26365828632))).map Grid.toRows)
private def box12112_19_gram428_run0 : Option (Grid 12) := box12112_19_gram428_run0Rows.map Grid.ofRows
private theorem box12112_19_gram428_run0_eq : (box12112_19_gram427_left.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b372b263b37292867283b26365828632)) = box12112_19_gram428_run0 := by decide +kernel

private theorem box12112_19_gram428_run : box12112_19_gram427_left.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b372b263b37292867283b26365828632) = box12112_19_gram428_run0 :=
  box12112_19_gram428_run0_eq

private def box12112_19_gram428_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram428_run0 0 0 2 3 (80273793336749) false).map Grid.toRows)
private def box12112_19_gram428_left : Option (Grid 12) := box12112_19_gram428_leftRows.map Grid.ofRows
private theorem box12112_19_gram428_left_eq : splitChild? row12112Orientation.signs box12112_19_gram428_run0 0 0 2 3 (80273793336749) false = box12112_19_gram428_left := by decide +kernel

private def box12112_19_gram428_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram428_run0 0 0 2 3 (80273793336749) true).map Grid.toRows)
private def box12112_19_gram428_right : Option (Grid 12) := box12112_19_gram428_rightRows.map Grid.ofRows
private theorem box12112_19_gram428_right_eq : splitChild? row12112Orientation.signs box12112_19_gram428_run0 0 0 2 3 (80273793336749) true = box12112_19_gram428_right := by decide +kernel

private def box12112_19_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram428_left.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472837183b563b2636582538291825182b372863265328132))).map Grid.toRows)
private def box12112_19_gram429_run0 : Option (Grid 12) := box12112_19_gram429_run0Rows.map Grid.ofRows
private theorem box12112_19_gram429_run0_eq : (box12112_19_gram428_left.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472837183b563b2636582538291825182b372863265328132)) = box12112_19_gram429_run0 := by decide +kernel

private theorem box12112_19_gram429_run : box12112_19_gram428_left.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472837183b563b2636582538291825182b372863265328132) = box12112_19_gram429_run0 :=
  box12112_19_gram429_run0_eq

def box12112_19_gram429 : Tree 12 := .close 15 0x21b7b1a5a19472837183b563b2636582538291825182b372863265328132
private theorem box12112_19_gram429_checked : box12112_19_gram429.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram428_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram429_run (by decide +kernel)

private def box12112_19_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram428_right.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472837183b563b263538291825182b3726532813251322130))).map Grid.toRows)
private def box12112_19_gram430_run0 : Option (Grid 12) := box12112_19_gram430_run0Rows.map Grid.ofRows
private theorem box12112_19_gram430_run0_eq : (box12112_19_gram428_right.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472837183b563b263538291825182b3726532813251322130)) = box12112_19_gram430_run0 := by decide +kernel

private theorem box12112_19_gram430_run : box12112_19_gram428_right.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472837183b563b263538291825182b3726532813251322130) = box12112_19_gram430_run0 :=
  box12112_19_gram430_run0_eq

def box12112_19_gram430 : Tree 12 := .close 15 0x21b7b1a5a19472837183b563b263538291825182b3726532813251322130
private theorem box12112_19_gram430_checked : box12112_19_gram430.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram428_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram430_run (by decide +kernel)

def box12112_19_gram428 : Tree 12 := .split 13 0xb263b372b263b372b263b372b263b37292867283b26365828632 2 3 (80273793336749) box12112_19_gram429 box12112_19_gram430
private theorem box12112_19_gram428_checked : box12112_19_gram428.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram427_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram428_run box12112_19_gram428_left_eq box12112_19_gram428_right_eq box12112_19_gram429_checked box12112_19_gram430_checked

private def box12112_19_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram427_right.bind (run row12112Orientation.signs 5 0x81949182842142858132))).map Grid.toRows)
private def box12112_19_gram431_run0 : Option (Grid 12) := box12112_19_gram431_run0Rows.map Grid.ofRows
private theorem box12112_19_gram431_run0_eq : (box12112_19_gram427_right.bind (run row12112Orientation.signs 5 0x81949182842142858132)) = box12112_19_gram431_run0 := by decide +kernel

private theorem box12112_19_gram431_run : box12112_19_gram427_right.bind (run row12112Orientation.signs 5 0x81949182842142858132) = box12112_19_gram431_run0 :=
  box12112_19_gram431_run0_eq

def box12112_19_gram431 : Tree 12 := .close 5 0x81949182842142858132
private theorem box12112_19_gram431_checked : box12112_19_gram431.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram427_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram431_run (by decide +kernel)

def box12112_19_gram427 : Tree 12 := .split 2 0xb2767683 2 8 (-81242858479229) box12112_19_gram428 box12112_19_gram431
private theorem box12112_19_gram427_checked : box12112_19_gram427.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram426_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram427_run box12112_19_gram427_left_eq box12112_19_gram427_right_eq box12112_19_gram428_checked box12112_19_gram431_checked

private def box12112_19_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram426_right.bind (run row12112Orientation.signs 4 0xb376768386326132))).map Grid.toRows)
private def box12112_19_gram432_run0 : Option (Grid 12) := box12112_19_gram432_run0Rows.map Grid.ofRows
private theorem box12112_19_gram432_run0_eq : (box12112_19_gram426_right.bind (run row12112Orientation.signs 4 0xb376768386326132)) = box12112_19_gram432_run0 := by decide +kernel

private theorem box12112_19_gram432_run : box12112_19_gram426_right.bind (run row12112Orientation.signs 4 0xb376768386326132) = box12112_19_gram432_run0 :=
  box12112_19_gram432_run0_eq

private def box12112_19_gram432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram432_run0 0 0 2 8 (-81242858479229) false).map Grid.toRows)
private def box12112_19_gram432_left : Option (Grid 12) := box12112_19_gram432_leftRows.map Grid.ofRows
private theorem box12112_19_gram432_left_eq : splitChild? row12112Orientation.signs box12112_19_gram432_run0 0 0 2 8 (-81242858479229) false = box12112_19_gram432_left := by decide +kernel

private def box12112_19_gram432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram432_run0 0 0 2 8 (-81242858479229) true).map Grid.toRows)
private def box12112_19_gram432_right : Option (Grid 12) := box12112_19_gram432_rightRows.map Grid.ofRows
private theorem box12112_19_gram432_right_eq : splitChild? row12112Orientation.signs box12112_19_gram432_run0 0 0 2 8 (-81242858479229) true = box12112_19_gram432_right := by decide +kernel

private def box12112_19_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram432_left.bind (run row12112Orientation.signs 23 0xb387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b863b387b873b863))).map Grid.toRows)
private def box12112_19_gram433_run0 : Option (Grid 12) := box12112_19_gram433_run0Rows.map Grid.ofRows
private theorem box12112_19_gram433_run0_eq : (box12112_19_gram432_left.bind (run row12112Orientation.signs 23 0xb387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b863b387b873b863)) = box12112_19_gram433_run0 := by decide +kernel

private theorem box12112_19_gram433_run : box12112_19_gram432_left.bind (run row12112Orientation.signs 23 0xb387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b863b387b873b863) = box12112_19_gram433_run0 :=
  box12112_19_gram433_run0_eq

private def box12112_19_gram433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram433_run0 0 0 2 3 (80273793336749) false).map Grid.toRows)
private def box12112_19_gram433_left : Option (Grid 12) := box12112_19_gram433_leftRows.map Grid.ofRows
private theorem box12112_19_gram433_left_eq : splitChild? row12112Orientation.signs box12112_19_gram433_run0 0 0 2 3 (80273793336749) false = box12112_19_gram433_left := by decide +kernel

private def box12112_19_gram433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram433_run0 0 0 2 3 (80273793336749) true).map Grid.toRows)
private def box12112_19_gram433_right : Option (Grid 12) := box12112_19_gram433_rightRows.map Grid.ofRows
private theorem box12112_19_gram433_right_eq : splitChild? row12112Orientation.signs box12112_19_gram433_run0 0 0 2 3 (80273793336749) true = box12112_19_gram433_right := by decide +kernel

private def box12112_19_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram433_left.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472837183b563b26365825382918251828632653281322130))).map Grid.toRows)
private def box12112_19_gram434_run0 : Option (Grid 12) := box12112_19_gram434_run0Rows.map Grid.ofRows
private theorem box12112_19_gram434_run0_eq : (box12112_19_gram433_left.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472837183b563b26365825382918251828632653281322130)) = box12112_19_gram434_run0 := by decide +kernel

private theorem box12112_19_gram434_run : box12112_19_gram433_left.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472837183b563b26365825382918251828632653281322130) = box12112_19_gram434_run0 :=
  box12112_19_gram434_run0_eq

def box12112_19_gram434 : Tree 12 := .close 15 0x21b7b1a5a19472837183b563b26365825382918251828632653281322130
private theorem box12112_19_gram434_checked : box12112_19_gram434.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram433_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram434_run (by decide +kernel)

private def box12112_19_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram433_right.bind (run row12112Orientation.signs 16 0x21b7b1a5a19472837183b563b263658253829182518286326532813251322130))).map Grid.toRows)
private def box12112_19_gram435_run0 : Option (Grid 12) := box12112_19_gram435_run0Rows.map Grid.ofRows
private theorem box12112_19_gram435_run0_eq : (box12112_19_gram433_right.bind (run row12112Orientation.signs 16 0x21b7b1a5a19472837183b563b263658253829182518286326532813251322130)) = box12112_19_gram435_run0 := by decide +kernel

private theorem box12112_19_gram435_run : box12112_19_gram433_right.bind (run row12112Orientation.signs 16 0x21b7b1a5a19472837183b563b263658253829182518286326532813251322130) = box12112_19_gram435_run0 :=
  box12112_19_gram435_run0_eq

def box12112_19_gram435 : Tree 12 := .close 16 0x21b7b1a5a19472837183b563b263658253829182518286326532813251322130
private theorem box12112_19_gram435_checked : box12112_19_gram435.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram433_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram435_run (by decide +kernel)

def box12112_19_gram433 : Tree 12 := .split 23 0xb387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b863b387b873b863 2 3 (80273793336749) box12112_19_gram434 box12112_19_gram435
private theorem box12112_19_gram433_checked : box12112_19_gram433.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram432_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram433_run box12112_19_gram433_left_eq box12112_19_gram433_right_eq box12112_19_gram434_checked box12112_19_gram435_checked

private def box12112_19_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram432_right.bind (run row12112Orientation.signs 9 0x619491846483918243818421428586328132))).map Grid.toRows)
private def box12112_19_gram436_run0 : Option (Grid 12) := box12112_19_gram436_run0Rows.map Grid.ofRows
private theorem box12112_19_gram436_run0_eq : (box12112_19_gram432_right.bind (run row12112Orientation.signs 9 0x619491846483918243818421428586328132)) = box12112_19_gram436_run0 := by decide +kernel

private theorem box12112_19_gram436_run : box12112_19_gram432_right.bind (run row12112Orientation.signs 9 0x619491846483918243818421428586328132) = box12112_19_gram436_run0 :=
  box12112_19_gram436_run0_eq

def box12112_19_gram436 : Tree 12 := .close 9 0x619491846483918243818421428586328132
private theorem box12112_19_gram436_checked : box12112_19_gram436.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram432_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram436_run (by decide +kernel)

def box12112_19_gram432 : Tree 12 := .split 4 0xb376768386326132 2 8 (-81242858479229) box12112_19_gram433 box12112_19_gram436
private theorem box12112_19_gram432_checked : box12112_19_gram432.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram426_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram432_run box12112_19_gram432_left_eq box12112_19_gram432_right_eq box12112_19_gram433_checked box12112_19_gram436_checked

def box12112_19_gram426 : Tree 12 := .split 7 0x86328673763242107283b1622130 3 6 (-18512424242896) box12112_19_gram427 box12112_19_gram432
private theorem box12112_19_gram426_checked : box12112_19_gram426.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram424_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram426_run box12112_19_gram426_left_eq box12112_19_gram426_right_eq box12112_19_gram427_checked box12112_19_gram432_checked

def box12112_19_gram424 : Tree 12 := .split 1 0x5120 2 3 (72214868634466) box12112_19_gram425 box12112_19_gram426
private theorem box12112_19_gram424_checked : box12112_19_gram424.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram402_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram424_run box12112_19_gram424_left_eq box12112_19_gram424_right_eq box12112_19_gram425_checked box12112_19_gram426_checked

def box12112_19_gram402 : Tree 12 := .split 4 0xb263726350636532 2 8 (-92719166090921) box12112_19_gram403 box12112_19_gram424
theorem box12112_19_gram402_checked : box12112_19_gram402.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram401_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram402_run box12112_19_gram402_left_eq box12112_19_gram402_right_eq box12112_19_gram403_checked box12112_19_gram424_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
