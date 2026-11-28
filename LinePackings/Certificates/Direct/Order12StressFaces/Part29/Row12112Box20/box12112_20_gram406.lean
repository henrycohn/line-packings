module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box20.Bounds

/-! # Gram checks for row 12112 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_20_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram405_left.bind (run row12112Orientation.signs 3 0x865265322130))).map Grid.toRows)
private def box12112_20_gram406_run0 : Option (Grid 12) := box12112_20_gram406_run0Rows.map Grid.ofRows
private theorem box12112_20_gram406_run0_eq : (box12112_20_gram405_left.bind (run row12112Orientation.signs 3 0x865265322130)) = box12112_20_gram406_run0 := by decide +kernel

private theorem box12112_20_gram406_run : box12112_20_gram405_left.bind (run row12112Orientation.signs 3 0x865265322130) = box12112_20_gram406_run0 :=
  box12112_20_gram406_run0_eq

private def box12112_20_gram406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram406_run0 0 0 3 6 (-6172800511338) false).map Grid.toRows)
private def box12112_20_gram406_left : Option (Grid 12) := box12112_20_gram406_leftRows.map Grid.ofRows
private theorem box12112_20_gram406_left_eq : splitChild? row12112Orientation.signs box12112_20_gram406_run0 0 0 3 6 (-6172800511338) false = box12112_20_gram406_left := by decide +kernel

private def box12112_20_gram406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram406_run0 0 0 3 6 (-6172800511338) true).map Grid.toRows)
private def box12112_20_gram406_right : Option (Grid 12) := box12112_20_gram406_rightRows.map Grid.ofRows
private theorem box12112_20_gram406_right_eq : splitChild? row12112Orientation.signs box12112_20_gram406_run0 0 0 3 6 (-6172800511338) true = box12112_20_gram406_right := by decide +kernel

private def box12112_20_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram406_left.bind (run row12112Orientation.signs 3 0xb26372636132))).map Grid.toRows)
private def box12112_20_gram407_run0 : Option (Grid 12) := box12112_20_gram407_run0Rows.map Grid.ofRows
private theorem box12112_20_gram407_run0_eq : (box12112_20_gram406_left.bind (run row12112Orientation.signs 3 0xb26372636132)) = box12112_20_gram407_run0 := by decide +kernel

private theorem box12112_20_gram407_run : box12112_20_gram406_left.bind (run row12112Orientation.signs 3 0xb26372636132) = box12112_20_gram407_run0 :=
  box12112_20_gram407_run0_eq

private def box12112_20_gram407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram407_run0 0 0 2 8 (-93128684350647) false).map Grid.toRows)
private def box12112_20_gram407_left : Option (Grid 12) := box12112_20_gram407_leftRows.map Grid.ofRows
private theorem box12112_20_gram407_left_eq : splitChild? row12112Orientation.signs box12112_20_gram407_run0 0 0 2 8 (-93128684350647) false = box12112_20_gram407_left := by decide +kernel

private def box12112_20_gram407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram407_run0 0 0 2 8 (-93128684350647) true).map Grid.toRows)
private def box12112_20_gram407_right : Option (Grid 12) := box12112_20_gram407_rightRows.map Grid.ofRows
private theorem box12112_20_gram407_right_eq : splitChild? row12112Orientation.signs box12112_20_gram407_run0 0 0 2 8 (-93128684350647) true = box12112_20_gram407_right := by decide +kernel

private def box12112_20_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram407_left.bind (run row12112Orientation.signs 32 0xb387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b387b873b863b372b263b372b263b372b263b372b173b263b3725183b263b3728132b2767683728381638632))).map Grid.toRows)
private def box12112_20_gram408_run0 : Option (Grid 12) := box12112_20_gram408_run0Rows.map Grid.ofRows
private theorem box12112_20_gram408_run0_eq : (box12112_20_gram407_left.bind (run row12112Orientation.signs 32 0xb387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b387b873b863b372b263b372b263b372b263b372b173b263b3725183b263b3728132b2767683728381638632)) = box12112_20_gram408_run0 := by decide +kernel

private def box12112_20_gram408_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram408_run0.bind (run row12112Orientation.signs 8 0xb387b873b263b832b387b873b263b832))).map Grid.toRows)
private def box12112_20_gram408_run32 : Option (Grid 12) := box12112_20_gram408_run32Rows.map Grid.ofRows
private theorem box12112_20_gram408_run32_eq : (box12112_20_gram408_run0.bind (run row12112Orientation.signs 8 0xb387b873b263b832b387b873b263b832)) = box12112_20_gram408_run32 := by decide +kernel

private theorem box12112_20_gram408_run : box12112_20_gram407_left.bind (run row12112Orientation.signs 40 0xb387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b387b873b863b372b263b372b263b372b263b372b173b263b3725183b263b3728132b2767683728381638632) = box12112_20_gram408_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0xb387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b387b873b863b372b263b372b263b372b263b372b173b263b3725183b263b3728132b2767683728381638632 box12112_20_gram408_run0_eq (box12112_20_gram408_run32_eq)

private def box12112_20_gram408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram408_run32 0 0 2 3 (40489558483667) false).map Grid.toRows)
private def box12112_20_gram408_left : Option (Grid 12) := box12112_20_gram408_leftRows.map Grid.ofRows
private theorem box12112_20_gram408_left_eq : splitChild? row12112Orientation.signs box12112_20_gram408_run32 0 0 2 3 (40489558483667) false = box12112_20_gram408_left := by decide +kernel

private def box12112_20_gram408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram408_run32 0 0 2 3 (40489558483667) true).map Grid.toRows)
private def box12112_20_gram408_right : Option (Grid 12) := box12112_20_gram408_rightRows.map Grid.ofRows
private theorem box12112_20_gram408_right_eq : splitChild? row12112Orientation.signs box12112_20_gram408_run32 0 0 2 3 (40489558483667) true = box12112_20_gram408_right := by decide +kernel

private def box12112_20_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram408_left.bind (run row12112Orientation.signs 18 0xb1a5b5636532b1325132213032b7b3875386b263b8326532b38753867283b873b8328632))).map Grid.toRows)
private def box12112_20_gram409_run0 : Option (Grid 12) := box12112_20_gram409_run0Rows.map Grid.ofRows
private theorem box12112_20_gram409_run0_eq : (box12112_20_gram408_left.bind (run row12112Orientation.signs 18 0xb1a5b5636532b1325132213032b7b3875386b263b8326532b38753867283b873b8328632)) = box12112_20_gram409_run0 := by decide +kernel

private theorem box12112_20_gram409_run : box12112_20_gram408_left.bind (run row12112Orientation.signs 18 0xb1a5b5636532b1325132213032b7b3875386b263b8326532b38753867283b873b8328632) = box12112_20_gram409_run0 :=
  box12112_20_gram409_run0_eq

def box12112_20_gram409 : Tree 12 := .close 18 0xb1a5b5636532b1325132213032b7b3875386b263b8326532b38753867283b873b8328632
private theorem box12112_20_gram409_checked : box12112_20_gram409.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram408_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram409_run (by decide +kernel)

private def box12112_20_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram408_right.bind (run row12112Orientation.signs 32 0x825151baa1b8a8b5b1a582b3b873b2638163a152b832b532b1325132a2b8b3875386a8b586b3b873b263b832b5326532b387538686b3b873b263b8326532b3875386b873b263b832b387b873b263b8326532b3875386b873b263b832b387b873b263b832b387b873b263b8326532b387b873b263b832813261322130))).map Grid.toRows)
private def box12112_20_gram410_run0 : Option (Grid 12) := box12112_20_gram410_run0Rows.map Grid.ofRows
private theorem box12112_20_gram410_run0_eq : (box12112_20_gram408_right.bind (run row12112Orientation.signs 32 0x825151baa1b8a8b5b1a582b3b873b2638163a152b832b532b1325132a2b8b3875386a8b586b3b873b263b832b5326532b387538686b3b873b263b8326532b3875386b873b263b832b387b873b263b8326532b3875386b873b263b832b387b873b263b832b387b873b263b8326532b387b873b263b832813261322130)) = box12112_20_gram410_run0 := by decide +kernel

private def box12112_20_gram410_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram410_run0.bind (run row12112Orientation.signs 30 0x825151baa1b8a8b5b1a582b3b873b2638163a152b832b532b1325132a2b8b3875386a8b586b3b873b263b832b5326532b387538686b3b873b263b832))).map Grid.toRows)
private def box12112_20_gram410_run32 : Option (Grid 12) := box12112_20_gram410_run32Rows.map Grid.ofRows
private theorem box12112_20_gram410_run32_eq : (box12112_20_gram410_run0.bind (run row12112Orientation.signs 30 0x825151baa1b8a8b5b1a582b3b873b2638163a152b832b532b1325132a2b8b3875386a8b586b3b873b263b832b5326532b387538686b3b873b263b832)) = box12112_20_gram410_run32 := by decide +kernel

private theorem box12112_20_gram410_run : box12112_20_gram408_right.bind (run row12112Orientation.signs 62 0x825151baa1b8a8b5b1a582b3b873b2638163a152b832b532b1325132a2b8b3875386a8b586b3b873b263b832b5326532b387538686b3b873b263b8326532b3875386b873b263b832b387b873b263b8326532b3875386b873b263b832b387b873b263b832b387b873b263b8326532b387b873b263b832813261322130) = box12112_20_gram410_run32 :=
  run_from_eq row12112Orientation.signs 32 30 0x825151baa1b8a8b5b1a582b3b873b2638163a152b832b532b1325132a2b8b3875386a8b586b3b873b263b832b5326532b387538686b3b873b263b8326532b3875386b873b263b832b387b873b263b8326532b3875386b873b263b832b387b873b263b832b387b873b263b8326532b387b873b263b832813261322130 box12112_20_gram410_run0_eq (box12112_20_gram410_run32_eq)

def box12112_20_gram410 : Tree 12 := .close 62 0x825151baa1b8a8b5b1a582b3b873b2638163a152b832b532b1325132a2b8b3875386a8b586b3b873b263b832b5326532b387538686b3b873b263b8326532b3875386b873b263b832b387b873b263b8326532b3875386b873b263b832b387b873b263b832b387b873b263b8326532b387b873b263b832813261322130
private theorem box12112_20_gram410_checked : box12112_20_gram410.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram408_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram410_run (by decide +kernel)

def box12112_20_gram408 : Tree 12 := .split 40 0xb387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b387b873b863b372b263b372b263b372b263b372b173b263b3725183b263b3728132b2767683728381638632 2 3 (40489558483667) box12112_20_gram409 box12112_20_gram410
private theorem box12112_20_gram408_checked : box12112_20_gram408.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram407_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram408_run box12112_20_gram408_left_eq box12112_20_gram408_right_eq box12112_20_gram409_checked box12112_20_gram410_checked

private def box12112_20_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram407_right.bind (run row12112Orientation.signs 6 0x63b77683863263b776838632))).map Grid.toRows)
private def box12112_20_gram411_run0 : Option (Grid 12) := box12112_20_gram411_run0Rows.map Grid.ofRows
private theorem box12112_20_gram411_run0_eq : (box12112_20_gram407_right.bind (run row12112Orientation.signs 6 0x63b77683863263b776838632)) = box12112_20_gram411_run0 := by decide +kernel

private theorem box12112_20_gram411_run : box12112_20_gram407_right.bind (run row12112Orientation.signs 6 0x63b77683863263b776838632) = box12112_20_gram411_run0 :=
  box12112_20_gram411_run0_eq

def box12112_20_gram411 : Tree 12 := .close 6 0x63b77683863263b776838632
private theorem box12112_20_gram411_checked : box12112_20_gram411.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram407_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram411_run (by decide +kernel)

def box12112_20_gram407 : Tree 12 := .split 3 0xb26372636132 2 8 (-93128684350647) box12112_20_gram408 box12112_20_gram411
private theorem box12112_20_gram407_checked : box12112_20_gram407.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram406_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram407_run box12112_20_gram407_left_eq box12112_20_gram407_right_eq box12112_20_gram408_checked box12112_20_gram411_checked

private def box12112_20_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram406_right.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5b873b5638163a152b8326532b1328132613251322130a2b832b8b387a8b582b3b873b563b263b387b832b873b2635163b3875386b873b8636532b3875386b873b8636532b3875386b873b173b863b37676838263816386325162865265326132))).map Grid.toRows)
private def box12112_20_gram412_run0 : Option (Grid 12) := box12112_20_gram412_run0Rows.map Grid.ofRows
private theorem box12112_20_gram412_run0_eq : (box12112_20_gram406_right.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5b873b5638163a152b8326532b1328132613251322130a2b832b8b387a8b582b3b873b563b263b387b832b873b2635163b3875386b873b8636532b3875386b873b8636532b3875386b873b173b863b37676838263816386325162865265326132)) = box12112_20_gram412_run0 := by decide +kernel

private def box12112_20_gram412_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram412_run0.bind (run row12112Orientation.signs 20 0x51baa1b8a8b5b1a5b873b5638163a152b8326532b1328132613251322130a2b832b8b387a8b582b3))).map Grid.toRows)
private def box12112_20_gram412_run32 : Option (Grid 12) := box12112_20_gram412_run32Rows.map Grid.ofRows
private theorem box12112_20_gram412_run32_eq : (box12112_20_gram412_run0.bind (run row12112Orientation.signs 20 0x51baa1b8a8b5b1a5b873b5638163a152b8326532b1328132613251322130a2b832b8b387a8b582b3)) = box12112_20_gram412_run32 := by decide +kernel

private theorem box12112_20_gram412_run : box12112_20_gram406_right.bind (run row12112Orientation.signs 52 0x51baa1b8a8b5b1a5b873b5638163a152b8326532b1328132613251322130a2b832b8b387a8b582b3b873b563b263b387b832b873b2635163b3875386b873b8636532b3875386b873b8636532b3875386b873b173b863b37676838263816386325162865265326132) = box12112_20_gram412_run32 :=
  run_from_eq row12112Orientation.signs 32 20 0x51baa1b8a8b5b1a5b873b5638163a152b8326532b1328132613251322130a2b832b8b387a8b582b3b873b563b263b387b832b873b2635163b3875386b873b8636532b3875386b873b8636532b3875386b873b173b863b37676838263816386325162865265326132 box12112_20_gram412_run0_eq (box12112_20_gram412_run32_eq)

def box12112_20_gram412 : Tree 12 := .close 52 0x51baa1b8a8b5b1a5b873b5638163a152b8326532b1328132613251322130a2b832b8b387a8b582b3b873b563b263b387b832b873b2635163b3875386b873b8636532b3875386b873b8636532b3875386b873b173b863b37676838263816386325162865265326132
private theorem box12112_20_gram412_checked : box12112_20_gram412.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram406_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram412_run (by decide +kernel)

def box12112_20_gram406 : Tree 12 := .split 3 0x865265322130 3 6 (-6172800511338) box12112_20_gram407 box12112_20_gram412
theorem box12112_20_gram406_checked : box12112_20_gram406.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram405_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram406_run box12112_20_gram406_left_eq box12112_20_gram406_right_eq box12112_20_gram407_checked box12112_20_gram412_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
