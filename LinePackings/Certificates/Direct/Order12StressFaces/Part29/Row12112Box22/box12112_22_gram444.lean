module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.Bounds

/-! # Gram checks for row 12112 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_22_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram443_left.bind (run row12112Orientation.signs 6 0x5120b2637263506365326032))).map Grid.toRows)
private def box12112_22_gram444_run0 : Option (Grid 12) := box12112_22_gram444_run0Rows.map Grid.ofRows
private theorem box12112_22_gram444_run0_eq : (box12112_22_gram443_left.bind (run row12112Orientation.signs 6 0x5120b2637263506365326032)) = box12112_22_gram444_run0 := by decide +kernel

private theorem box12112_22_gram444_run : box12112_22_gram443_left.bind (run row12112Orientation.signs 6 0x5120b2637263506365326032) = box12112_22_gram444_run0 :=
  box12112_22_gram444_run0_eq

private def box12112_22_gram444_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram444_run0 0 0 2 8 (-93948630028777) false).map Grid.toRows)
private def box12112_22_gram444_left : Option (Grid 12) := box12112_22_gram444_leftRows.map Grid.ofRows
private theorem box12112_22_gram444_left_eq : splitChild? row12112Orientation.signs box12112_22_gram444_run0 0 0 2 8 (-93948630028777) false = box12112_22_gram444_left := by decide +kernel

private def box12112_22_gram444_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram444_run0 0 0 2 8 (-93948630028777) true).map Grid.toRows)
private def box12112_22_gram444_right : Option (Grid 12) := box12112_22_gram444_rightRows.map Grid.ofRows
private theorem box12112_22_gram444_right_eq : splitChild? row12112Orientation.signs box12112_22_gram444_run0 0 0 2 8 (-93948630028777) true = box12112_22_gram444_right := by decide +kernel

private theorem box12112_22_gram445_run : box12112_22_gram444_left.bind (run row12112Orientation.signs 0 0x0) = box12112_22_gram444_left :=
  run_from_zero row12112Orientation.signs 0 box12112_22_gram444_left

private def box12112_22_gram445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram444_left 0 0 2 3 (73543157803229) false).map Grid.toRows)
private def box12112_22_gram445_left : Option (Grid 12) := box12112_22_gram445_leftRows.map Grid.ofRows
private theorem box12112_22_gram445_left_eq : splitChild? row12112Orientation.signs box12112_22_gram444_left 0 0 2 3 (73543157803229) false = box12112_22_gram445_left := by decide +kernel

private def box12112_22_gram445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram444_left 0 0 2 3 (73543157803229) true).map Grid.toRows)
private def box12112_22_gram445_right : Option (Grid 12) := box12112_22_gram445_rightRows.map Grid.ofRows
private theorem box12112_22_gram445_right_eq : splitChild? row12112Orientation.signs box12112_22_gram444_left 0 0 2 3 (73543157803229) true = box12112_22_gram445_right := by decide +kernel

private def box12112_22_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram445_left.bind (run row12112Orientation.signs 7 0x8673817376327132513272832130))).map Grid.toRows)
private def box12112_22_gram446_run0 : Option (Grid 12) := box12112_22_gram446_run0Rows.map Grid.ofRows
private theorem box12112_22_gram446_run0_eq : (box12112_22_gram445_left.bind (run row12112Orientation.signs 7 0x8673817376327132513272832130)) = box12112_22_gram446_run0 := by decide +kernel

private theorem box12112_22_gram446_run : box12112_22_gram445_left.bind (run row12112Orientation.signs 7 0x8673817376327132513272832130) = box12112_22_gram446_run0 :=
  box12112_22_gram446_run0_eq

private def box12112_22_gram446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram446_run0 0 0 3 6 (-17129694464417) false).map Grid.toRows)
private def box12112_22_gram446_left : Option (Grid 12) := box12112_22_gram446_leftRows.map Grid.ofRows
private theorem box12112_22_gram446_left_eq : splitChild? row12112Orientation.signs box12112_22_gram446_run0 0 0 3 6 (-17129694464417) false = box12112_22_gram446_left := by decide +kernel

private def box12112_22_gram446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram446_run0 0 0 3 6 (-17129694464417) true).map Grid.toRows)
private def box12112_22_gram446_right : Option (Grid 12) := box12112_22_gram446_rightRows.map Grid.ofRows
private theorem box12112_22_gram446_right_eq : splitChild? row12112Orientation.signs box12112_22_gram446_run0 0 0 3 6 (-17129694464417) true = box12112_22_gram446_right := by decide +kernel

private def box12112_22_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram446_left.bind (run row12112Orientation.signs 4 0xb376b16576838632))).map Grid.toRows)
private def box12112_22_gram447_run0 : Option (Grid 12) := box12112_22_gram447_run0Rows.map Grid.ofRows
private theorem box12112_22_gram447_run0_eq : (box12112_22_gram446_left.bind (run row12112Orientation.signs 4 0xb376b16576838632)) = box12112_22_gram447_run0 := by decide +kernel

private theorem box12112_22_gram447_run : box12112_22_gram446_left.bind (run row12112Orientation.signs 4 0xb376b16576838632) = box12112_22_gram447_run0 :=
  box12112_22_gram447_run0_eq

private def box12112_22_gram447_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram447_run0 0 0 2 8 (-105357406632723) false).map Grid.toRows)
private def box12112_22_gram447_left : Option (Grid 12) := box12112_22_gram447_leftRows.map Grid.ofRows
private theorem box12112_22_gram447_left_eq : splitChild? row12112Orientation.signs box12112_22_gram447_run0 0 0 2 8 (-105357406632723) false = box12112_22_gram447_left := by decide +kernel

private def box12112_22_gram447_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram447_run0 0 0 2 8 (-105357406632723) true).map Grid.toRows)
private def box12112_22_gram447_right : Option (Grid 12) := box12112_22_gram447_rightRows.map Grid.ofRows
private theorem box12112_22_gram447_right_eq : splitChild? row12112Orientation.signs box12112_22_gram447_run0 0 0 2 8 (-105357406632723) true = box12112_22_gram447_right := by decide +kernel

private def box12112_22_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram447_left.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b372b263b372a251a194b2639182b37292867283b2636582518286328132))).map Grid.toRows)
private def box12112_22_gram448_run0 : Option (Grid 12) := box12112_22_gram448_run0Rows.map Grid.ofRows
private theorem box12112_22_gram448_run0_eq : (box12112_22_gram447_left.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b372b263b372a251a194b2639182b37292867283b2636582518286328132)) = box12112_22_gram448_run0 := by decide +kernel

private theorem box12112_22_gram448_run : box12112_22_gram447_left.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b372b263b372a251a194b2639182b37292867283b2636582518286328132) = box12112_22_gram448_run0 :=
  box12112_22_gram448_run0_eq

private def box12112_22_gram448_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram448_run0 0 0 2 3 (65535293236874) false).map Grid.toRows)
private def box12112_22_gram448_left : Option (Grid 12) := box12112_22_gram448_leftRows.map Grid.ofRows
private theorem box12112_22_gram448_left_eq : splitChild? row12112Orientation.signs box12112_22_gram448_run0 0 0 2 3 (65535293236874) false = box12112_22_gram448_left := by decide +kernel

private def box12112_22_gram448_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram448_run0 0 0 2 3 (65535293236874) true).map Grid.toRows)
private def box12112_22_gram448_right : Option (Grid 12) := box12112_22_gram448_rightRows.map Grid.ofRows
private theorem box12112_22_gram448_right_eq : splitChild? row12112Orientation.signs box12112_22_gram448_run0 0 0 2 3 (65535293236874) true = box12112_22_gram448_right := by decide +kernel

private def box12112_22_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram448_left.bind (run row12112Orientation.signs 16 0xb1a5a194b5636582538291825182b372b17286326532b1328132713251322130))).map Grid.toRows)
private def box12112_22_gram449_run0 : Option (Grid 12) := box12112_22_gram449_run0Rows.map Grid.ofRows
private theorem box12112_22_gram449_run0_eq : (box12112_22_gram448_left.bind (run row12112Orientation.signs 16 0xb1a5a194b5636582538291825182b372b17286326532b1328132713251322130)) = box12112_22_gram449_run0 := by decide +kernel

private theorem box12112_22_gram449_run : box12112_22_gram448_left.bind (run row12112Orientation.signs 16 0xb1a5a194b5636582538291825182b372b17286326532b1328132713251322130) = box12112_22_gram449_run0 :=
  box12112_22_gram449_run0_eq

def box12112_22_gram449 : Tree 12 := .close 16 0xb1a5a194b5636582538291825182b372b17286326532b1328132713251322130
private theorem box12112_22_gram449_checked : box12112_22_gram449.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram448_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram449_run (by decide +kernel)

private def box12112_22_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram448_right.bind (run row12112Orientation.signs 19 0x21b7b1a5a19472837183b563b263a982538291825182b3726532813251329271a251a8212130))).map Grid.toRows)
private def box12112_22_gram450_run0 : Option (Grid 12) := box12112_22_gram450_run0Rows.map Grid.ofRows
private theorem box12112_22_gram450_run0_eq : (box12112_22_gram448_right.bind (run row12112Orientation.signs 19 0x21b7b1a5a19472837183b563b263a982538291825182b3726532813251329271a251a8212130)) = box12112_22_gram450_run0 := by decide +kernel

private theorem box12112_22_gram450_run : box12112_22_gram448_right.bind (run row12112Orientation.signs 19 0x21b7b1a5a19472837183b563b263a982538291825182b3726532813251329271a251a8212130) = box12112_22_gram450_run0 :=
  box12112_22_gram450_run0_eq

def box12112_22_gram450 : Tree 12 := .close 19 0x21b7b1a5a19472837183b563b263a982538291825182b3726532813251329271a251a8212130
private theorem box12112_22_gram450_checked : box12112_22_gram450.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram448_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram450_run (by decide +kernel)

def box12112_22_gram448 : Tree 12 := .split 22 0xb263b372b263b372b263b372b263b372b263b372a251a194b2639182b37292867283b2636582518286328132 2 3 (65535293236874) box12112_22_gram449 box12112_22_gram450
private theorem box12112_22_gram448_checked : box12112_22_gram448.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram447_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram448_run box12112_22_gram448_left_eq box12112_22_gram448_right_eq box12112_22_gram449_checked box12112_22_gram450_checked

private def box12112_22_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram447_right.bind (run row12112Orientation.signs 10 0xb263b372b263b372b263b372b263b372b2637283))).map Grid.toRows)
private def box12112_22_gram451_run0 : Option (Grid 12) := box12112_22_gram451_run0Rows.map Grid.ofRows
private theorem box12112_22_gram451_run0_eq : (box12112_22_gram447_right.bind (run row12112Orientation.signs 10 0xb263b372b263b372b263b372b263b372b2637283)) = box12112_22_gram451_run0 := by decide +kernel

private theorem box12112_22_gram451_run : box12112_22_gram447_right.bind (run row12112Orientation.signs 10 0xb263b372b263b372b263b372b263b372b2637283) = box12112_22_gram451_run0 :=
  box12112_22_gram451_run0_eq

private def box12112_22_gram451_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram451_run0 0 0 2 3 (65535293236874) false).map Grid.toRows)
private def box12112_22_gram451_left : Option (Grid 12) := box12112_22_gram451_leftRows.map Grid.ofRows
private theorem box12112_22_gram451_left_eq : splitChild? row12112Orientation.signs box12112_22_gram451_run0 0 0 2 3 (65535293236874) false = box12112_22_gram451_left := by decide +kernel

private def box12112_22_gram451_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram451_run0 0 0 2 3 (65535293236874) true).map Grid.toRows)
private def box12112_22_gram451_right : Option (Grid 12) := box12112_22_gram451_rightRows.map Grid.ofRows
private theorem box12112_22_gram451_right_eq : splitChild? row12112Orientation.signs box12112_22_gram451_run0 0 0 2 3 (65535293236874) true = box12112_22_gram451_right := by decide +kernel

private def box12112_22_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram451_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a19472837183b5636582538291825182b372863281322130))).map Grid.toRows)
private def box12112_22_gram452_run0 : Option (Grid 12) := box12112_22_gram452_run0Rows.map Grid.ofRows
private theorem box12112_22_gram452_run0_eq : (box12112_22_gram451_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a19472837183b5636582538291825182b372863281322130)) = box12112_22_gram452_run0 := by decide +kernel

private theorem box12112_22_gram452_run : box12112_22_gram451_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a19472837183b5636582538291825182b372863281322130) = box12112_22_gram452_run0 :=
  box12112_22_gram452_run0_eq

def box12112_22_gram452 : Tree 12 := .close 14 0x21b7b1a5a19472837183b5636582538291825182b372863281322130
private theorem box12112_22_gram452_checked : box12112_22_gram452.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram451_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram452_run (by decide +kernel)

private def box12112_22_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram451_right.bind (run row12112Orientation.signs 16 0x21b7b1a5a19472837183b5636582538291825182b37286326532813251322130))).map Grid.toRows)
private def box12112_22_gram453_run0 : Option (Grid 12) := box12112_22_gram453_run0Rows.map Grid.ofRows
private theorem box12112_22_gram453_run0_eq : (box12112_22_gram451_right.bind (run row12112Orientation.signs 16 0x21b7b1a5a19472837183b5636582538291825182b37286326532813251322130)) = box12112_22_gram453_run0 := by decide +kernel

private theorem box12112_22_gram453_run : box12112_22_gram451_right.bind (run row12112Orientation.signs 16 0x21b7b1a5a19472837183b5636582538291825182b37286326532813251322130) = box12112_22_gram453_run0 :=
  box12112_22_gram453_run0_eq

def box12112_22_gram453 : Tree 12 := .close 16 0x21b7b1a5a19472837183b5636582538291825182b37286326532813251322130
private theorem box12112_22_gram453_checked : box12112_22_gram453.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram451_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram453_run (by decide +kernel)

def box12112_22_gram451 : Tree 12 := .split 10 0xb263b372b263b372b263b372b263b372b2637283 2 3 (65535293236874) box12112_22_gram452 box12112_22_gram453
private theorem box12112_22_gram451_checked : box12112_22_gram451.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram447_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram451_run box12112_22_gram451_left_eq box12112_22_gram451_right_eq box12112_22_gram452_checked box12112_22_gram453_checked

def box12112_22_gram447 : Tree 12 := .split 4 0xb376b16576838632 2 8 (-105357406632723) box12112_22_gram448 box12112_22_gram451
private theorem box12112_22_gram447_checked : box12112_22_gram447.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram446_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram447_run box12112_22_gram447_left_eq box12112_22_gram447_right_eq box12112_22_gram448_checked box12112_22_gram451_checked

private def box12112_22_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram446_right.bind (run row12112Orientation.signs 5 0xb27676838632b1658673))).map Grid.toRows)
private def box12112_22_gram454_run0 : Option (Grid 12) := box12112_22_gram454_run0Rows.map Grid.ofRows
private theorem box12112_22_gram454_run0_eq : (box12112_22_gram446_right.bind (run row12112Orientation.signs 5 0xb27676838632b1658673)) = box12112_22_gram454_run0 := by decide +kernel

private theorem box12112_22_gram454_run : box12112_22_gram446_right.bind (run row12112Orientation.signs 5 0xb27676838632b1658673) = box12112_22_gram454_run0 :=
  box12112_22_gram454_run0_eq

private def box12112_22_gram454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram454_run0 0 0 2 8 (-105357406632723) false).map Grid.toRows)
private def box12112_22_gram454_left : Option (Grid 12) := box12112_22_gram454_leftRows.map Grid.ofRows
private theorem box12112_22_gram454_left_eq : splitChild? row12112Orientation.signs box12112_22_gram454_run0 0 0 2 8 (-105357406632723) false = box12112_22_gram454_left := by decide +kernel

private def box12112_22_gram454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram454_run0 0 0 2 8 (-105357406632723) true).map Grid.toRows)
private def box12112_22_gram454_right : Option (Grid 12) := box12112_22_gram454_rightRows.map Grid.ofRows
private theorem box12112_22_gram454_right_eq : splitChild? row12112Orientation.signs box12112_22_gram454_run0 0 0 2 8 (-105357406632723) true = box12112_22_gram454_right := by decide +kernel

private def box12112_22_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram454_left.bind (run row12112Orientation.signs 5 0xb263b372b263b3727283))).map Grid.toRows)
private def box12112_22_gram455_run0 : Option (Grid 12) := box12112_22_gram455_run0Rows.map Grid.ofRows
private theorem box12112_22_gram455_run0_eq : (box12112_22_gram454_left.bind (run row12112Orientation.signs 5 0xb263b372b263b3727283)) = box12112_22_gram455_run0 := by decide +kernel

private theorem box12112_22_gram455_run : box12112_22_gram454_left.bind (run row12112Orientation.signs 5 0xb263b372b263b3727283) = box12112_22_gram455_run0 :=
  box12112_22_gram455_run0_eq

private def box12112_22_gram455_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram455_run0 0 0 2 3 (65535293236874) false).map Grid.toRows)
private def box12112_22_gram455_left : Option (Grid 12) := box12112_22_gram455_leftRows.map Grid.ofRows
private theorem box12112_22_gram455_left_eq : splitChild? row12112Orientation.signs box12112_22_gram455_run0 0 0 2 3 (65535293236874) false = box12112_22_gram455_left := by decide +kernel

private def box12112_22_gram455_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram455_run0 0 0 2 3 (65535293236874) true).map Grid.toRows)
private def box12112_22_gram455_right : Option (Grid 12) := box12112_22_gram455_rightRows.map Grid.ofRows
private theorem box12112_22_gram455_right_eq : splitChild? row12112Orientation.signs box12112_22_gram455_run0 0 0 2 3 (65535293236874) true = box12112_22_gram455_right := by decide +kernel

private def box12112_22_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram455_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a1947283b563b263658291825182b3728632813271322130))).map Grid.toRows)
private def box12112_22_gram456_run0 : Option (Grid 12) := box12112_22_gram456_run0Rows.map Grid.ofRows
private theorem box12112_22_gram456_run0_eq : (box12112_22_gram455_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a1947283b563b263658291825182b3728632813271322130)) = box12112_22_gram456_run0 := by decide +kernel

private theorem box12112_22_gram456_run : box12112_22_gram455_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a1947283b563b263658291825182b3728632813271322130) = box12112_22_gram456_run0 :=
  box12112_22_gram456_run0_eq

def box12112_22_gram456 : Tree 12 := .close 14 0x21b7b1a5a1947283b563b263658291825182b3728632813271322130
private theorem box12112_22_gram456_checked : box12112_22_gram456.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram455_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram456_run (by decide +kernel)

private def box12112_22_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram455_right.bind (run row12112Orientation.signs 18 0x21b7b1a5a194728391837183b563b263658253825182b372936286328132513292712130))).map Grid.toRows)
private def box12112_22_gram457_run0 : Option (Grid 12) := box12112_22_gram457_run0Rows.map Grid.ofRows
private theorem box12112_22_gram457_run0_eq : (box12112_22_gram455_right.bind (run row12112Orientation.signs 18 0x21b7b1a5a194728391837183b563b263658253825182b372936286328132513292712130)) = box12112_22_gram457_run0 := by decide +kernel

private theorem box12112_22_gram457_run : box12112_22_gram455_right.bind (run row12112Orientation.signs 18 0x21b7b1a5a194728391837183b563b263658253825182b372936286328132513292712130) = box12112_22_gram457_run0 :=
  box12112_22_gram457_run0_eq

def box12112_22_gram457 : Tree 12 := .close 18 0x21b7b1a5a194728391837183b563b263658253825182b372936286328132513292712130
private theorem box12112_22_gram457_checked : box12112_22_gram457.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram455_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram457_run (by decide +kernel)

def box12112_22_gram455 : Tree 12 := .split 5 0xb263b372b263b3727283 2 3 (65535293236874) box12112_22_gram456 box12112_22_gram457
private theorem box12112_22_gram455_checked : box12112_22_gram455.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram454_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram455_run box12112_22_gram455_left_eq box12112_22_gram455_right_eq box12112_22_gram456_checked box12112_22_gram457_checked

private def box12112_22_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram454_right.bind (run row12112Orientation.signs 27 0xb387b873b263b832b387b873b263b387b873b387b873b863b387b873b863b387b873b863b387b873b863b3727283b2635382b3728632))).map Grid.toRows)
private def box12112_22_gram458_run0 : Option (Grid 12) := box12112_22_gram458_run0Rows.map Grid.ofRows
private theorem box12112_22_gram458_run0_eq : (box12112_22_gram454_right.bind (run row12112Orientation.signs 27 0xb387b873b263b832b387b873b263b387b873b387b873b863b387b873b863b387b873b863b387b873b863b3727283b2635382b3728632)) = box12112_22_gram458_run0 := by decide +kernel

private theorem box12112_22_gram458_run : box12112_22_gram454_right.bind (run row12112Orientation.signs 27 0xb387b873b263b832b387b873b263b387b873b387b873b863b387b873b863b387b873b863b387b873b863b3727283b2635382b3728632) = box12112_22_gram458_run0 :=
  box12112_22_gram458_run0_eq

private def box12112_22_gram458_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram458_run0 0 0 2 3 (65535293236874) false).map Grid.toRows)
private def box12112_22_gram458_left : Option (Grid 12) := box12112_22_gram458_leftRows.map Grid.ofRows
private theorem box12112_22_gram458_left_eq : splitChild? row12112Orientation.signs box12112_22_gram458_run0 0 0 2 3 (65535293236874) false = box12112_22_gram458_left := by decide +kernel

private def box12112_22_gram458_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram458_run0 0 0 2 3 (65535293236874) true).map Grid.toRows)
private def box12112_22_gram458_right : Option (Grid 12) := box12112_22_gram458_rightRows.map Grid.ofRows
private theorem box12112_22_gram458_right_eq : splitChild? row12112Orientation.signs box12112_22_gram458_run0 0 0 2 3 (65535293236874) true = box12112_22_gram458_right := by decide +kernel

private def box12112_22_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram458_left.bind (run row12112Orientation.signs 9 0xb1a5a194b563918251826532b13281322130))).map Grid.toRows)
private def box12112_22_gram459_run0 : Option (Grid 12) := box12112_22_gram459_run0Rows.map Grid.ofRows
private theorem box12112_22_gram459_run0_eq : (box12112_22_gram458_left.bind (run row12112Orientation.signs 9 0xb1a5a194b563918251826532b13281322130)) = box12112_22_gram459_run0 := by decide +kernel

private theorem box12112_22_gram459_run : box12112_22_gram458_left.bind (run row12112Orientation.signs 9 0xb1a5a194b563918251826532b13281322130) = box12112_22_gram459_run0 :=
  box12112_22_gram459_run0_eq

def box12112_22_gram459 : Tree 12 := .close 9 0xb1a5a194b563918251826532b13281322130
private theorem box12112_22_gram459_checked : box12112_22_gram459.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram458_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram459_run (by decide +kernel)

private def box12112_22_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram458_right.bind (run row12112Orientation.signs 13 0xb1a5a194b563658253829182518286326532b132813251322130))).map Grid.toRows)
private def box12112_22_gram460_run0 : Option (Grid 12) := box12112_22_gram460_run0Rows.map Grid.ofRows
private theorem box12112_22_gram460_run0_eq : (box12112_22_gram458_right.bind (run row12112Orientation.signs 13 0xb1a5a194b563658253829182518286326532b132813251322130)) = box12112_22_gram460_run0 := by decide +kernel

private theorem box12112_22_gram460_run : box12112_22_gram458_right.bind (run row12112Orientation.signs 13 0xb1a5a194b563658253829182518286326532b132813251322130) = box12112_22_gram460_run0 :=
  box12112_22_gram460_run0_eq

def box12112_22_gram460 : Tree 12 := .close 13 0xb1a5a194b563658253829182518286326532b132813251322130
private theorem box12112_22_gram460_checked : box12112_22_gram460.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram458_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram460_run (by decide +kernel)

def box12112_22_gram458 : Tree 12 := .split 27 0xb387b873b263b832b387b873b263b387b873b387b873b863b387b873b863b387b873b863b387b873b863b3727283b2635382b3728632 2 3 (65535293236874) box12112_22_gram459 box12112_22_gram460
private theorem box12112_22_gram458_checked : box12112_22_gram458.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram454_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram458_run box12112_22_gram458_left_eq box12112_22_gram458_right_eq box12112_22_gram459_checked box12112_22_gram460_checked

def box12112_22_gram454 : Tree 12 := .split 5 0xb27676838632b1658673 2 8 (-105357406632723) box12112_22_gram455 box12112_22_gram458
private theorem box12112_22_gram454_checked : box12112_22_gram454.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram446_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram454_run box12112_22_gram454_left_eq box12112_22_gram454_right_eq box12112_22_gram455_checked box12112_22_gram458_checked

def box12112_22_gram446 : Tree 12 := .split 7 0x8673817376327132513272832130 3 6 (-17129694464417) box12112_22_gram447 box12112_22_gram454
private theorem box12112_22_gram446_checked : box12112_22_gram446.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram445_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram446_run box12112_22_gram446_left_eq box12112_22_gram446_right_eq box12112_22_gram447_checked box12112_22_gram454_checked

private def box12112_22_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram445_right.bind (run row12112Orientation.signs 3 0x927172832130))).map Grid.toRows)
private def box12112_22_gram461_run0 : Option (Grid 12) := box12112_22_gram461_run0Rows.map Grid.ofRows
private theorem box12112_22_gram461_run0_eq : (box12112_22_gram445_right.bind (run row12112Orientation.signs 3 0x927172832130)) = box12112_22_gram461_run0 := by decide +kernel

private theorem box12112_22_gram461_run : box12112_22_gram445_right.bind (run row12112Orientation.signs 3 0x927172832130) = box12112_22_gram461_run0 :=
  box12112_22_gram461_run0_eq

private def box12112_22_gram461_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram461_run0 0 0 3 6 (-17129694464417) false).map Grid.toRows)
private def box12112_22_gram461_left : Option (Grid 12) := box12112_22_gram461_leftRows.map Grid.ofRows
private theorem box12112_22_gram461_left_eq : splitChild? row12112Orientation.signs box12112_22_gram461_run0 0 0 3 6 (-17129694464417) false = box12112_22_gram461_left := by decide +kernel

private def box12112_22_gram461_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram461_run0 0 0 3 6 (-17129694464417) true).map Grid.toRows)
private def box12112_22_gram461_right : Option (Grid 12) := box12112_22_gram461_rightRows.map Grid.ofRows
private theorem box12112_22_gram461_right_eq : splitChild? row12112Orientation.signs box12112_22_gram461_run0 0 0 3 6 (-17129694464417) true = box12112_22_gram461_right := by decide +kernel

private def box12112_22_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram461_left.bind (run row12112Orientation.signs 7 0x9021867372639362863261326032))).map Grid.toRows)
private def box12112_22_gram462_run0 : Option (Grid 12) := box12112_22_gram462_run0Rows.map Grid.ofRows
private theorem box12112_22_gram462_run0_eq : (box12112_22_gram461_left.bind (run row12112Orientation.signs 7 0x9021867372639362863261326032)) = box12112_22_gram462_run0 := by decide +kernel

private theorem box12112_22_gram462_run : box12112_22_gram461_left.bind (run row12112Orientation.signs 7 0x9021867372639362863261326032) = box12112_22_gram462_run0 :=
  box12112_22_gram462_run0_eq

private def box12112_22_gram462_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram462_run0 0 0 2 8 (-105357406632723) false).map Grid.toRows)
private def box12112_22_gram462_left : Option (Grid 12) := box12112_22_gram462_leftRows.map Grid.ofRows
private theorem box12112_22_gram462_left_eq : splitChild? row12112Orientation.signs box12112_22_gram462_run0 0 0 2 8 (-105357406632723) false = box12112_22_gram462_left := by decide +kernel

private def box12112_22_gram462_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram462_run0 0 0 2 8 (-105357406632723) true).map Grid.toRows)
private def box12112_22_gram462_right : Option (Grid 12) := box12112_22_gram462_rightRows.map Grid.ofRows
private theorem box12112_22_gram462_right_eq : splitChild? row12112Orientation.signs box12112_22_gram462_run0 0 0 2 8 (-105357406632723) true = box12112_22_gram462_right := by decide +kernel

private def box12112_22_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram462_left.bind (run row12112Orientation.signs 7 0x8296927192867283918386328132))).map Grid.toRows)
private def box12112_22_gram463_run0 : Option (Grid 12) := box12112_22_gram463_run0Rows.map Grid.ofRows
private theorem box12112_22_gram463_run0_eq : (box12112_22_gram462_left.bind (run row12112Orientation.signs 7 0x8296927192867283918386328132)) = box12112_22_gram463_run0 := by decide +kernel

private theorem box12112_22_gram463_run : box12112_22_gram462_left.bind (run row12112Orientation.signs 7 0x8296927192867283918386328132) = box12112_22_gram463_run0 :=
  box12112_22_gram463_run0_eq

def box12112_22_gram463 : Tree 12 := .close 7 0x8296927192867283918386328132
private theorem box12112_22_gram463_checked : box12112_22_gram463.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram462_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram463_run (by decide +kernel)

private def box12112_22_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram462_right.bind (run row12112Orientation.signs 32 0x864161988196918681638491869061989086869291829082905280329271907192868063958291828632813292719286867381527632713251327032503272839183538250828132))).map Grid.toRows)
private def box12112_22_gram464_run0 : Option (Grid 12) := box12112_22_gram464_run0Rows.map Grid.ofRows
private theorem box12112_22_gram464_run0_eq : (box12112_22_gram462_right.bind (run row12112Orientation.signs 32 0x864161988196918681638491869061989086869291829082905280329271907192868063958291828632813292719286867381527632713251327032503272839183538250828132)) = box12112_22_gram464_run0 := by decide +kernel

private def box12112_22_gram464_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram464_run0.bind (run row12112Orientation.signs 4 0x8641619881969186))).map Grid.toRows)
private def box12112_22_gram464_run32 : Option (Grid 12) := box12112_22_gram464_run32Rows.map Grid.ofRows
private theorem box12112_22_gram464_run32_eq : (box12112_22_gram464_run0.bind (run row12112Orientation.signs 4 0x8641619881969186)) = box12112_22_gram464_run32 := by decide +kernel

private theorem box12112_22_gram464_run : box12112_22_gram462_right.bind (run row12112Orientation.signs 36 0x864161988196918681638491869061989086869291829082905280329271907192868063958291828632813292719286867381527632713251327032503272839183538250828132) = box12112_22_gram464_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x864161988196918681638491869061989086869291829082905280329271907192868063958291828632813292719286867381527632713251327032503272839183538250828132 box12112_22_gram464_run0_eq (box12112_22_gram464_run32_eq)

def box12112_22_gram464 : Tree 12 := .close 36 0x864161988196918681638491869061989086869291829082905280329271907192868063958291828632813292719286867381527632713251327032503272839183538250828132
private theorem box12112_22_gram464_checked : box12112_22_gram464.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram462_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram464_run (by decide +kernel)

def box12112_22_gram462 : Tree 12 := .split 7 0x9021867372639362863261326032 2 8 (-105357406632723) box12112_22_gram463 box12112_22_gram464
private theorem box12112_22_gram462_checked : box12112_22_gram462.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram461_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram462_run box12112_22_gram462_left_eq box12112_22_gram462_right_eq box12112_22_gram463_checked box12112_22_gram464_checked

private def box12112_22_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram461_right.bind (run row12112Orientation.signs 3 0x726393626032))).map Grid.toRows)
private def box12112_22_gram465_run0 : Option (Grid 12) := box12112_22_gram465_run0Rows.map Grid.ofRows
private theorem box12112_22_gram465_run0_eq : (box12112_22_gram461_right.bind (run row12112Orientation.signs 3 0x726393626032)) = box12112_22_gram465_run0 := by decide +kernel

private theorem box12112_22_gram465_run : box12112_22_gram461_right.bind (run row12112Orientation.signs 3 0x726393626032) = box12112_22_gram465_run0 :=
  box12112_22_gram465_run0_eq

private def box12112_22_gram465_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram465_run0 0 0 2 8 (-105357406632723) false).map Grid.toRows)
private def box12112_22_gram465_left : Option (Grid 12) := box12112_22_gram465_leftRows.map Grid.ofRows
private theorem box12112_22_gram465_left_eq : splitChild? row12112Orientation.signs box12112_22_gram465_run0 0 0 2 8 (-105357406632723) false = box12112_22_gram465_left := by decide +kernel

private def box12112_22_gram465_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram465_run0 0 0 2 8 (-105357406632723) true).map Grid.toRows)
private def box12112_22_gram465_right : Option (Grid 12) := box12112_22_gram465_rightRows.map Grid.ofRows
private theorem box12112_22_gram465_right_eq : splitChild? row12112Orientation.signs box12112_22_gram465_run0 0 0 2 8 (-105357406632723) true = box12112_22_gram465_right := by decide +kernel

private def box12112_22_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram465_left.bind (run row12112Orientation.signs 7 0x9071706390317683918386328132))).map Grid.toRows)
private def box12112_22_gram466_run0 : Option (Grid 12) := box12112_22_gram466_run0Rows.map Grid.ofRows
private theorem box12112_22_gram466_run0_eq : (box12112_22_gram465_left.bind (run row12112Orientation.signs 7 0x9071706390317683918386328132)) = box12112_22_gram466_run0 := by decide +kernel

private theorem box12112_22_gram466_run : box12112_22_gram465_left.bind (run row12112Orientation.signs 7 0x9071706390317683918386328132) = box12112_22_gram466_run0 :=
  box12112_22_gram466_run0_eq

private def box12112_22_gram466_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram466_run0 0 0 2 3 (81551022369584) false).map Grid.toRows)
private def box12112_22_gram466_left : Option (Grid 12) := box12112_22_gram466_leftRows.map Grid.ofRows
private theorem box12112_22_gram466_left_eq : splitChild? row12112Orientation.signs box12112_22_gram466_run0 0 0 2 3 (81551022369584) false = box12112_22_gram466_left := by decide +kernel

private def box12112_22_gram466_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram466_run0 0 0 2 3 (81551022369584) true).map Grid.toRows)
private def box12112_22_gram466_right : Option (Grid 12) := box12112_22_gram466_rightRows.map Grid.ofRows
private theorem box12112_22_gram466_right_eq : splitChild? row12112Orientation.signs box12112_22_gram466_run0 0 0 2 3 (81551022369584) true = box12112_22_gram466_right := by decide +kernel

private def box12112_22_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram466_left.bind (run row12112Orientation.signs 22 0x9862863286908296928692719071903186907283918371839362906286528152863265328132513260322130))).map Grid.toRows)
private def box12112_22_gram467_run0 : Option (Grid 12) := box12112_22_gram467_run0Rows.map Grid.ofRows
private theorem box12112_22_gram467_run0_eq : (box12112_22_gram466_left.bind (run row12112Orientation.signs 22 0x9862863286908296928692719071903186907283918371839362906286528152863265328132513260322130)) = box12112_22_gram467_run0 := by decide +kernel

private theorem box12112_22_gram467_run : box12112_22_gram466_left.bind (run row12112Orientation.signs 22 0x9862863286908296928692719071903186907283918371839362906286528152863265328132513260322130) = box12112_22_gram467_run0 :=
  box12112_22_gram467_run0_eq

def box12112_22_gram467 : Tree 12 := .close 22 0x9862863286908296928692719071903186907283918371839362906286528152863265328132513260322130
private theorem box12112_22_gram467_checked : box12112_22_gram467.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram466_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram467_run (by decide +kernel)

private def box12112_22_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram466_right.bind (run row12112Orientation.signs 4 0x8296863292712130))).map Grid.toRows)
private def box12112_22_gram468_run0 : Option (Grid 12) := box12112_22_gram468_run0Rows.map Grid.ofRows
private theorem box12112_22_gram468_run0_eq : (box12112_22_gram466_right.bind (run row12112Orientation.signs 4 0x8296863292712130)) = box12112_22_gram468_run0 := by decide +kernel

private theorem box12112_22_gram468_run : box12112_22_gram466_right.bind (run row12112Orientation.signs 4 0x8296863292712130) = box12112_22_gram468_run0 :=
  box12112_22_gram468_run0_eq

def box12112_22_gram468 : Tree 12 := .close 4 0x8296863292712130
private theorem box12112_22_gram468_checked : box12112_22_gram468.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram466_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram468_run (by decide +kernel)

def box12112_22_gram466 : Tree 12 := .split 7 0x9071706390317683918386328132 2 3 (81551022369584) box12112_22_gram467 box12112_22_gram468
private theorem box12112_22_gram466_checked : box12112_22_gram466.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram465_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram466_run box12112_22_gram466_left_eq box12112_22_gram466_right_eq box12112_22_gram467_checked box12112_22_gram468_checked

private def box12112_22_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram465_right.bind (run row12112Orientation.signs 14 0xb263b372b2639286b376b16576838632865281526532513272835382))).map Grid.toRows)
private def box12112_22_gram469_run0 : Option (Grid 12) := box12112_22_gram469_run0Rows.map Grid.ofRows
private theorem box12112_22_gram469_run0_eq : (box12112_22_gram465_right.bind (run row12112Orientation.signs 14 0xb263b372b2639286b376b16576838632865281526532513272835382)) = box12112_22_gram469_run0 := by decide +kernel

private theorem box12112_22_gram469_run : box12112_22_gram465_right.bind (run row12112Orientation.signs 14 0xb263b372b2639286b376b16576838632865281526532513272835382) = box12112_22_gram469_run0 :=
  box12112_22_gram469_run0_eq

private def box12112_22_gram469_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram469_run0 0 0 2 3 (81551022369584) false).map Grid.toRows)
private def box12112_22_gram469_left : Option (Grid 12) := box12112_22_gram469_leftRows.map Grid.ofRows
private theorem box12112_22_gram469_left_eq : splitChild? row12112Orientation.signs box12112_22_gram469_run0 0 0 2 3 (81551022369584) false = box12112_22_gram469_left := by decide +kernel

private def box12112_22_gram469_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram469_run0 0 0 2 3 (81551022369584) true).map Grid.toRows)
private def box12112_22_gram469_right : Option (Grid 12) := box12112_22_gram469_rightRows.map Grid.ofRows
private theorem box12112_22_gram469_right_eq : splitChild? row12112Orientation.signs box12112_22_gram469_run0 0 0 2 3 (81551022369584) true = box12112_22_gram469_right := by decide +kernel

private def box12112_22_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram469_left.bind (run row12112Orientation.signs 24 0xb1a5a194b563a9829182b372b172653271329271a2519286a1947283b263538291825182b37286328132713251322130))).map Grid.toRows)
private def box12112_22_gram470_run0 : Option (Grid 12) := box12112_22_gram470_run0Rows.map Grid.ofRows
private theorem box12112_22_gram470_run0_eq : (box12112_22_gram469_left.bind (run row12112Orientation.signs 24 0xb1a5a194b563a9829182b372b172653271329271a2519286a1947283b263538291825182b37286328132713251322130)) = box12112_22_gram470_run0 := by decide +kernel

private theorem box12112_22_gram470_run : box12112_22_gram469_left.bind (run row12112Orientation.signs 24 0xb1a5a194b563a9829182b372b172653271329271a2519286a1947283b263538291825182b37286328132713251322130) = box12112_22_gram470_run0 :=
  box12112_22_gram470_run0_eq

def box12112_22_gram470 : Tree 12 := .close 24 0xb1a5a194b563a9829182b372b172653271329271a2519286a1947283b263538291825182b37286328132713251322130
private theorem box12112_22_gram470_checked : box12112_22_gram470.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram469_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram470_run (by decide +kernel)

private def box12112_22_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram469_right.bind (run row12112Orientation.signs 32 0xb1a5a1949183b563b1635163a953658293825382b372b17295629362a35286326532613292613261a25163216198a3b79286a19472839183b2635182b37286328132613251322130))).map Grid.toRows)
private def box12112_22_gram471_run0 : Option (Grid 12) := box12112_22_gram471_run0Rows.map Grid.ofRows
private theorem box12112_22_gram471_run0_eq : (box12112_22_gram469_right.bind (run row12112Orientation.signs 32 0xb1a5a1949183b563b1635163a953658293825382b372b17295629362a35286326532613292613261a25163216198a3b79286a19472839183b2635182b37286328132613251322130)) = box12112_22_gram471_run0 := by decide +kernel

private def box12112_22_gram471_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram471_run0.bind (run row12112Orientation.signs 4 0xb1a5a1949183b563))).map Grid.toRows)
private def box12112_22_gram471_run32 : Option (Grid 12) := box12112_22_gram471_run32Rows.map Grid.ofRows
private theorem box12112_22_gram471_run32_eq : (box12112_22_gram471_run0.bind (run row12112Orientation.signs 4 0xb1a5a1949183b563)) = box12112_22_gram471_run32 := by decide +kernel

private theorem box12112_22_gram471_run : box12112_22_gram469_right.bind (run row12112Orientation.signs 36 0xb1a5a1949183b563b1635163a953658293825382b372b17295629362a35286326532613292613261a25163216198a3b79286a19472839183b2635182b37286328132613251322130) = box12112_22_gram471_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0xb1a5a1949183b563b1635163a953658293825382b372b17295629362a35286326532613292613261a25163216198a3b79286a19472839183b2635182b37286328132613251322130 box12112_22_gram471_run0_eq (box12112_22_gram471_run32_eq)

def box12112_22_gram471 : Tree 12 := .close 36 0xb1a5a1949183b563b1635163a953658293825382b372b17295629362a35286326532613292613261a25163216198a3b79286a19472839183b2635182b37286328132613251322130
private theorem box12112_22_gram471_checked : box12112_22_gram471.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram469_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram471_run (by decide +kernel)

def box12112_22_gram469 : Tree 12 := .split 14 0xb263b372b2639286b376b16576838632865281526532513272835382 2 3 (81551022369584) box12112_22_gram470 box12112_22_gram471
private theorem box12112_22_gram469_checked : box12112_22_gram469.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram465_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram469_run box12112_22_gram469_left_eq box12112_22_gram469_right_eq box12112_22_gram470_checked box12112_22_gram471_checked

def box12112_22_gram465 : Tree 12 := .split 3 0x726393626032 2 8 (-105357406632723) box12112_22_gram466 box12112_22_gram469
private theorem box12112_22_gram465_checked : box12112_22_gram465.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram461_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram465_run box12112_22_gram465_left_eq box12112_22_gram465_right_eq box12112_22_gram466_checked box12112_22_gram469_checked

def box12112_22_gram461 : Tree 12 := .split 3 0x927172832130 3 6 (-17129694464417) box12112_22_gram462 box12112_22_gram465
private theorem box12112_22_gram461_checked : box12112_22_gram461.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram445_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram461_run box12112_22_gram461_left_eq box12112_22_gram461_right_eq box12112_22_gram462_checked box12112_22_gram465_checked

def box12112_22_gram445 : Tree 12 := .split 0 0x0 2 3 (73543157803229) box12112_22_gram446 box12112_22_gram461
private theorem box12112_22_gram445_checked : box12112_22_gram445.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram444_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram445_run box12112_22_gram445_left_eq box12112_22_gram445_right_eq box12112_22_gram446_checked box12112_22_gram461_checked

private theorem box12112_22_gram472_run : box12112_22_gram444_right.bind (run row12112Orientation.signs 0 0x0) = box12112_22_gram444_right :=
  run_from_zero row12112Orientation.signs 0 box12112_22_gram444_right

private def box12112_22_gram472_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram444_right 0 0 2 3 (73543157803229) false).map Grid.toRows)
private def box12112_22_gram472_left : Option (Grid 12) := box12112_22_gram472_leftRows.map Grid.ofRows
private theorem box12112_22_gram472_left_eq : splitChild? row12112Orientation.signs box12112_22_gram444_right 0 0 2 3 (73543157803229) false = box12112_22_gram472_left := by decide +kernel

private def box12112_22_gram472_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram444_right 0 0 2 3 (73543157803229) true).map Grid.toRows)
private def box12112_22_gram472_right : Option (Grid 12) := box12112_22_gram472_rightRows.map Grid.ofRows
private theorem box12112_22_gram472_right_eq : splitChild? row12112Orientation.signs box12112_22_gram444_right 0 0 2 3 (73543157803229) true = box12112_22_gram472_right := by decide +kernel

private def box12112_22_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram472_left.bind (run row12112Orientation.signs 32 0xb1a5a194b5636582538291825182b1328132b387928686b382b3b873b263b387b873b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b372b276b1657683863272838652653251322130))).map Grid.toRows)
private def box12112_22_gram473_run0 : Option (Grid 12) := box12112_22_gram473_run0Rows.map Grid.ofRows
private theorem box12112_22_gram473_run0_eq : (box12112_22_gram472_left.bind (run row12112Orientation.signs 32 0xb1a5a194b5636582538291825182b1328132b387928686b382b3b873b263b387b873b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b372b276b1657683863272838652653251322130)) = box12112_22_gram473_run0 := by decide +kernel

private def box12112_22_gram473_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram473_run0.bind (run row12112Orientation.signs 22 0xb1a5a194b5636582538291825182b1328132b387928686b382b3b873b263b387b873b832b387b873b263b832))).map Grid.toRows)
private def box12112_22_gram473_run32 : Option (Grid 12) := box12112_22_gram473_run32Rows.map Grid.ofRows
private theorem box12112_22_gram473_run32_eq : (box12112_22_gram473_run0.bind (run row12112Orientation.signs 22 0xb1a5a194b5636582538291825182b1328132b387928686b382b3b873b263b387b873b832b387b873b263b832)) = box12112_22_gram473_run32 := by decide +kernel

private theorem box12112_22_gram473_run : box12112_22_gram472_left.bind (run row12112Orientation.signs 54 0xb1a5a194b5636582538291825182b1328132b387928686b382b3b873b263b387b873b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b372b276b1657683863272838652653251322130) = box12112_22_gram473_run32 :=
  run_from_eq row12112Orientation.signs 32 22 0xb1a5a194b5636582538291825182b1328132b387928686b382b3b873b263b387b873b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b372b276b1657683863272838652653251322130 box12112_22_gram473_run0_eq (box12112_22_gram473_run32_eq)

def box12112_22_gram473 : Tree 12 := .close 54 0xb1a5a194b5636582538291825182b1328132b387928686b382b3b873b263b387b873b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b372b276b1657683863272838652653251322130
private theorem box12112_22_gram473_checked : box12112_22_gram473.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram472_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram473_run (by decide +kernel)

private def box12112_22_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram472_right.bind (run row12112Orientation.signs 5 0x42107283865251322130))).map Grid.toRows)
private def box12112_22_gram474_run0 : Option (Grid 12) := box12112_22_gram474_run0Rows.map Grid.ofRows
private theorem box12112_22_gram474_run0_eq : (box12112_22_gram472_right.bind (run row12112Orientation.signs 5 0x42107283865251322130)) = box12112_22_gram474_run0 := by decide +kernel

private theorem box12112_22_gram474_run : box12112_22_gram472_right.bind (run row12112Orientation.signs 5 0x42107283865251322130) = box12112_22_gram474_run0 :=
  box12112_22_gram474_run0_eq

private def box12112_22_gram474_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram474_run0 0 0 3 6 (-17129694464417) false).map Grid.toRows)
private def box12112_22_gram474_left : Option (Grid 12) := box12112_22_gram474_leftRows.map Grid.ofRows
private theorem box12112_22_gram474_left_eq : splitChild? row12112Orientation.signs box12112_22_gram474_run0 0 0 3 6 (-17129694464417) false = box12112_22_gram474_left := by decide +kernel

private def box12112_22_gram474_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram474_run0 0 0 3 6 (-17129694464417) true).map Grid.toRows)
private def box12112_22_gram474_right : Option (Grid 12) := box12112_22_gram474_rightRows.map Grid.ofRows
private theorem box12112_22_gram474_right_eq : splitChild? row12112Orientation.signs box12112_22_gram474_run0 0 0 3 6 (-17129694464417) true = box12112_22_gram474_right := by decide +kernel

private def box12112_22_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram474_left.bind (run row12112Orientation.signs 1 0xb165))).map Grid.toRows)
private def box12112_22_gram475_run0 : Option (Grid 12) := box12112_22_gram475_run0Rows.map Grid.ofRows
private theorem box12112_22_gram475_run0_eq : (box12112_22_gram474_left.bind (run row12112Orientation.signs 1 0xb165)) = box12112_22_gram475_run0 := by decide +kernel

private theorem box12112_22_gram475_run : box12112_22_gram474_left.bind (run row12112Orientation.signs 1 0xb165) = box12112_22_gram475_run0 :=
  box12112_22_gram475_run0_eq

private def box12112_22_gram475_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram475_run0 0 0 2 8 (-82539853424831) false).map Grid.toRows)
private def box12112_22_gram475_left : Option (Grid 12) := box12112_22_gram475_leftRows.map Grid.ofRows
private theorem box12112_22_gram475_left_eq : splitChild? row12112Orientation.signs box12112_22_gram475_run0 0 0 2 8 (-82539853424831) false = box12112_22_gram475_left := by decide +kernel

private def box12112_22_gram475_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram475_run0 0 0 2 8 (-82539853424831) true).map Grid.toRows)
private def box12112_22_gram475_right : Option (Grid 12) := box12112_22_gram475_rightRows.map Grid.ofRows
private theorem box12112_22_gram475_right_eq : splitChild? row12112Orientation.signs box12112_22_gram475_run0 0 0 2 8 (-82539853424831) true = box12112_22_gram475_right := by decide +kernel

private def box12112_22_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram475_left.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b372b263b372b263b3729286b276768372838632))).map Grid.toRows)
private def box12112_22_gram476_run0 : Option (Grid 12) := box12112_22_gram476_run0Rows.map Grid.ofRows
private theorem box12112_22_gram476_run0_eq : (box12112_22_gram475_left.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b372b263b372b263b3729286b276768372838632)) = box12112_22_gram476_run0 := by decide +kernel

private theorem box12112_22_gram476_run : box12112_22_gram475_left.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b372b263b372b263b3729286b276768372838632) = box12112_22_gram476_run0 :=
  box12112_22_gram476_run0_eq

private def box12112_22_gram476_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram476_run0 0 0 2 3 (81551022369584) false).map Grid.toRows)
private def box12112_22_gram476_left : Option (Grid 12) := box12112_22_gram476_leftRows.map Grid.ofRows
private theorem box12112_22_gram476_left_eq : splitChild? row12112Orientation.signs box12112_22_gram476_run0 0 0 2 3 (81551022369584) false = box12112_22_gram476_left := by decide +kernel

private def box12112_22_gram476_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram476_run0 0 0 2 3 (81551022369584) true).map Grid.toRows)
private def box12112_22_gram476_right : Option (Grid 12) := box12112_22_gram476_rightRows.map Grid.ofRows
private theorem box12112_22_gram476_right_eq : splitChild? row12112Orientation.signs box12112_22_gram476_run0 0 0 2 3 (81551022369584) true = box12112_22_gram476_right := by decide +kernel

private def box12112_22_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram476_left.bind (run row12112Orientation.signs 17 0x21b7b1a5a19472837183b563b2636582538291825182b37286326532813251322130))).map Grid.toRows)
private def box12112_22_gram477_run0 : Option (Grid 12) := box12112_22_gram477_run0Rows.map Grid.ofRows
private theorem box12112_22_gram477_run0_eq : (box12112_22_gram476_left.bind (run row12112Orientation.signs 17 0x21b7b1a5a19472837183b563b2636582538291825182b37286326532813251322130)) = box12112_22_gram477_run0 := by decide +kernel

private theorem box12112_22_gram477_run : box12112_22_gram476_left.bind (run row12112Orientation.signs 17 0x21b7b1a5a19472837183b563b2636582538291825182b37286326532813251322130) = box12112_22_gram477_run0 :=
  box12112_22_gram477_run0_eq

def box12112_22_gram477 : Tree 12 := .close 17 0x21b7b1a5a19472837183b563b2636582538291825182b37286326532813251322130
private theorem box12112_22_gram477_checked : box12112_22_gram477.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram476_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram477_run (by decide +kernel)

private def box12112_22_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram476_right.bind (run row12112Orientation.signs 11 0x81646483849143818461619891828632813261322130))).map Grid.toRows)
private def box12112_22_gram478_run0 : Option (Grid 12) := box12112_22_gram478_run0Rows.map Grid.ofRows
private theorem box12112_22_gram478_run0_eq : (box12112_22_gram476_right.bind (run row12112Orientation.signs 11 0x81646483849143818461619891828632813261322130)) = box12112_22_gram478_run0 := by decide +kernel

private theorem box12112_22_gram478_run : box12112_22_gram476_right.bind (run row12112Orientation.signs 11 0x81646483849143818461619891828632813261322130) = box12112_22_gram478_run0 :=
  box12112_22_gram478_run0_eq

def box12112_22_gram478 : Tree 12 := .close 11 0x81646483849143818461619891828632813261322130
private theorem box12112_22_gram478_checked : box12112_22_gram478.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram476_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram478_run (by decide +kernel)

def box12112_22_gram476 : Tree 12 := .split 17 0xb263b372b263b372b263b372b263b372b263b372b263b3729286b276768372838632 2 3 (81551022369584) box12112_22_gram477 box12112_22_gram478
private theorem box12112_22_gram476_checked : box12112_22_gram476.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram475_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram476_run box12112_22_gram476_left_eq box12112_22_gram476_right_eq box12112_22_gram477_checked box12112_22_gram478_checked

private def box12112_22_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram475_right.bind (run row12112Orientation.signs 5 0x81949182842142858132))).map Grid.toRows)
private def box12112_22_gram479_run0 : Option (Grid 12) := box12112_22_gram479_run0Rows.map Grid.ofRows
private theorem box12112_22_gram479_run0_eq : (box12112_22_gram475_right.bind (run row12112Orientation.signs 5 0x81949182842142858132)) = box12112_22_gram479_run0 := by decide +kernel

private theorem box12112_22_gram479_run : box12112_22_gram475_right.bind (run row12112Orientation.signs 5 0x81949182842142858132) = box12112_22_gram479_run0 :=
  box12112_22_gram479_run0_eq

def box12112_22_gram479 : Tree 12 := .close 5 0x81949182842142858132
private theorem box12112_22_gram479_checked : box12112_22_gram479.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram475_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram479_run (by decide +kernel)

def box12112_22_gram475 : Tree 12 := .split 1 0xb165 2 8 (-82539853424831) box12112_22_gram476 box12112_22_gram479
private theorem box12112_22_gram475_checked : box12112_22_gram475.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram474_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram475_run box12112_22_gram475_left_eq box12112_22_gram475_right_eq box12112_22_gram476_checked box12112_22_gram479_checked

private def box12112_22_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram474_right.bind (run row12112Orientation.signs 5 0xb376b165768376326132))).map Grid.toRows)
private def box12112_22_gram480_run0 : Option (Grid 12) := box12112_22_gram480_run0Rows.map Grid.ofRows
private theorem box12112_22_gram480_run0_eq : (box12112_22_gram474_right.bind (run row12112Orientation.signs 5 0xb376b165768376326132)) = box12112_22_gram480_run0 := by decide +kernel

private theorem box12112_22_gram480_run : box12112_22_gram474_right.bind (run row12112Orientation.signs 5 0xb376b165768376326132) = box12112_22_gram480_run0 :=
  box12112_22_gram480_run0_eq

private def box12112_22_gram480_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram480_run0 0 0 2 8 (-82539853424831) false).map Grid.toRows)
private def box12112_22_gram480_left : Option (Grid 12) := box12112_22_gram480_leftRows.map Grid.ofRows
private theorem box12112_22_gram480_left_eq : splitChild? row12112Orientation.signs box12112_22_gram480_run0 0 0 2 8 (-82539853424831) false = box12112_22_gram480_left := by decide +kernel

private def box12112_22_gram480_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram480_run0 0 0 2 8 (-82539853424831) true).map Grid.toRows)
private def box12112_22_gram480_right : Option (Grid 12) := box12112_22_gram480_rightRows.map Grid.ofRows
private theorem box12112_22_gram480_right_eq : splitChild? row12112Orientation.signs box12112_22_gram480_run0 0 0 2 8 (-82539853424831) true = box12112_22_gram480_right := by decide +kernel

private def box12112_22_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram480_left.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b372b263b372b263b3727283b263))).map Grid.toRows)
private def box12112_22_gram481_run0 : Option (Grid 12) := box12112_22_gram481_run0Rows.map Grid.ofRows
private theorem box12112_22_gram481_run0_eq : (box12112_22_gram480_left.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b372b263b372b263b3727283b263)) = box12112_22_gram481_run0 := by decide +kernel

private theorem box12112_22_gram481_run : box12112_22_gram480_left.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b372b263b372b263b3727283b263) = box12112_22_gram481_run0 :=
  box12112_22_gram481_run0_eq

private def box12112_22_gram481_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram481_run0 0 0 2 3 (81551022369584) false).map Grid.toRows)
private def box12112_22_gram481_left : Option (Grid 12) := box12112_22_gram481_leftRows.map Grid.ofRows
private theorem box12112_22_gram481_left_eq : splitChild? row12112Orientation.signs box12112_22_gram481_run0 0 0 2 3 (81551022369584) false = box12112_22_gram481_left := by decide +kernel

private def box12112_22_gram481_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram481_run0 0 0 2 3 (81551022369584) true).map Grid.toRows)
private def box12112_22_gram481_right : Option (Grid 12) := box12112_22_gram481_rightRows.map Grid.ofRows
private theorem box12112_22_gram481_right_eq : splitChild? row12112Orientation.signs box12112_22_gram481_run0 0 0 2 3 (81551022369584) true = box12112_22_gram481_right := by decide +kernel

private def box12112_22_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram481_left.bind (run row12112Orientation.signs 17 0x21b7b1a5a19472837183b563b2636582538291825182b37286326532813251322130))).map Grid.toRows)
private def box12112_22_gram482_run0 : Option (Grid 12) := box12112_22_gram482_run0Rows.map Grid.ofRows
private theorem box12112_22_gram482_run0_eq : (box12112_22_gram481_left.bind (run row12112Orientation.signs 17 0x21b7b1a5a19472837183b563b2636582538291825182b37286326532813251322130)) = box12112_22_gram482_run0 := by decide +kernel

private theorem box12112_22_gram482_run : box12112_22_gram481_left.bind (run row12112Orientation.signs 17 0x21b7b1a5a19472837183b563b2636582538291825182b37286326532813251322130) = box12112_22_gram482_run0 :=
  box12112_22_gram482_run0_eq

def box12112_22_gram482 : Tree 12 := .close 17 0x21b7b1a5a19472837183b563b2636582538291825182b37286326532813251322130
private theorem box12112_22_gram482_checked : box12112_22_gram482.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram481_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram482_run (by decide +kernel)

private def box12112_22_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram481_right.bind (run row12112Orientation.signs 8 0x91849182846192868632813261322130))).map Grid.toRows)
private def box12112_22_gram483_run0 : Option (Grid 12) := box12112_22_gram483_run0Rows.map Grid.ofRows
private theorem box12112_22_gram483_run0_eq : (box12112_22_gram481_right.bind (run row12112Orientation.signs 8 0x91849182846192868632813261322130)) = box12112_22_gram483_run0 := by decide +kernel

private theorem box12112_22_gram483_run : box12112_22_gram481_right.bind (run row12112Orientation.signs 8 0x91849182846192868632813261322130) = box12112_22_gram483_run0 :=
  box12112_22_gram483_run0_eq

def box12112_22_gram483 : Tree 12 := .close 8 0x91849182846192868632813261322130
private theorem box12112_22_gram483_checked : box12112_22_gram483.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram481_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram483_run (by decide +kernel)

def box12112_22_gram481 : Tree 12 := .split 12 0xb263b372b263b372b263b372b263b372b263b3727283b263 2 3 (81551022369584) box12112_22_gram482 box12112_22_gram483
private theorem box12112_22_gram481_checked : box12112_22_gram481.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram480_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram481_run box12112_22_gram481_left_eq box12112_22_gram481_right_eq box12112_22_gram482_checked box12112_22_gram483_checked

private def box12112_22_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram480_right.bind (run row12112Orientation.signs 9 0x619491846483918243818421428586328132))).map Grid.toRows)
private def box12112_22_gram484_run0 : Option (Grid 12) := box12112_22_gram484_run0Rows.map Grid.ofRows
private theorem box12112_22_gram484_run0_eq : (box12112_22_gram480_right.bind (run row12112Orientation.signs 9 0x619491846483918243818421428586328132)) = box12112_22_gram484_run0 := by decide +kernel

private theorem box12112_22_gram484_run : box12112_22_gram480_right.bind (run row12112Orientation.signs 9 0x619491846483918243818421428586328132) = box12112_22_gram484_run0 :=
  box12112_22_gram484_run0_eq

def box12112_22_gram484 : Tree 12 := .close 9 0x619491846483918243818421428586328132
private theorem box12112_22_gram484_checked : box12112_22_gram484.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram480_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram484_run (by decide +kernel)

def box12112_22_gram480 : Tree 12 := .split 5 0xb376b165768376326132 2 8 (-82539853424831) box12112_22_gram481 box12112_22_gram484
private theorem box12112_22_gram480_checked : box12112_22_gram480.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram474_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram480_run box12112_22_gram480_left_eq box12112_22_gram480_right_eq box12112_22_gram481_checked box12112_22_gram484_checked

def box12112_22_gram474 : Tree 12 := .split 5 0x42107283865251322130 3 6 (-17129694464417) box12112_22_gram475 box12112_22_gram480
private theorem box12112_22_gram474_checked : box12112_22_gram474.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram472_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram474_run box12112_22_gram474_left_eq box12112_22_gram474_right_eq box12112_22_gram475_checked box12112_22_gram480_checked

def box12112_22_gram472 : Tree 12 := .split 0 0x0 2 3 (73543157803229) box12112_22_gram473 box12112_22_gram474
private theorem box12112_22_gram472_checked : box12112_22_gram472.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram444_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram472_run box12112_22_gram472_left_eq box12112_22_gram472_right_eq box12112_22_gram473_checked box12112_22_gram474_checked

def box12112_22_gram444 : Tree 12 := .split 6 0x5120b2637263506365326032 2 8 (-93948630028777) box12112_22_gram445 box12112_22_gram472
theorem box12112_22_gram444_checked : box12112_22_gram444.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram443_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram444_run box12112_22_gram444_left_eq box12112_22_gram444_right_eq box12112_22_gram445_checked box12112_22_gram472_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
