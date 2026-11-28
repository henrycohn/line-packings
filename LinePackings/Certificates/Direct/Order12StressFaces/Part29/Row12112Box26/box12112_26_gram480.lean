module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.Bounds

/-! # Gram checks for row 12112 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_26_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram479_left.bind (run row12112Orientation.signs 3 0x865265322130))).map Grid.toRows)
private def box12112_26_gram480_run0 : Option (Grid 12) := box12112_26_gram480_run0Rows.map Grid.ofRows
private theorem box12112_26_gram480_run0_eq : (box12112_26_gram479_left.bind (run row12112Orientation.signs 3 0x865265322130)) = box12112_26_gram480_run0 := by decide +kernel

private theorem box12112_26_gram480_run : box12112_26_gram479_left.bind (run row12112Orientation.signs 3 0x865265322130) = box12112_26_gram480_run0 :=
  box12112_26_gram480_run0_eq

private def box12112_26_gram480_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram480_run0 0 0 3 6 (-3476440849032) false).map Grid.toRows)
private def box12112_26_gram480_left : Option (Grid 12) := box12112_26_gram480_leftRows.map Grid.ofRows
private theorem box12112_26_gram480_left_eq : splitChild? row12112Orientation.signs box12112_26_gram480_run0 0 0 3 6 (-3476440849032) false = box12112_26_gram480_left := by decide +kernel

private def box12112_26_gram480_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram480_run0 0 0 3 6 (-3476440849032) true).map Grid.toRows)
private def box12112_26_gram480_right : Option (Grid 12) := box12112_26_gram480_rightRows.map Grid.ofRows
private theorem box12112_26_gram480_right_eq : splitChild? row12112Orientation.signs box12112_26_gram480_run0 0 0 3 6 (-3476440849032) true = box12112_26_gram480_right := by decide +kernel

private def box12112_26_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram480_left.bind (run row12112Orientation.signs 2 0x72636132))).map Grid.toRows)
private def box12112_26_gram481_run0 : Option (Grid 12) := box12112_26_gram481_run0Rows.map Grid.ofRows
private theorem box12112_26_gram481_run0_eq : (box12112_26_gram480_left.bind (run row12112Orientation.signs 2 0x72636132)) = box12112_26_gram481_run0 := by decide +kernel

private theorem box12112_26_gram481_run : box12112_26_gram480_left.bind (run row12112Orientation.signs 2 0x72636132) = box12112_26_gram481_run0 :=
  box12112_26_gram481_run0_eq

private def box12112_26_gram481_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram481_run0 0 0 2 8 (-95592158019745) false).map Grid.toRows)
private def box12112_26_gram481_left : Option (Grid 12) := box12112_26_gram481_leftRows.map Grid.ofRows
private theorem box12112_26_gram481_left_eq : splitChild? row12112Orientation.signs box12112_26_gram481_run0 0 0 2 8 (-95592158019745) false = box12112_26_gram481_left := by decide +kernel

private def box12112_26_gram481_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram481_run0 0 0 2 8 (-95592158019745) true).map Grid.toRows)
private def box12112_26_gram481_right : Option (Grid 12) := box12112_26_gram481_rightRows.map Grid.ofRows
private theorem box12112_26_gram481_right_eq : splitChild? row12112Orientation.signs box12112_26_gram481_run0 0 0 2 8 (-95592158019745) true = box12112_26_gram481_right := by decide +kernel

private theorem box12112_26_gram482_run : box12112_26_gram481_left.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram481_left :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram481_left

private def box12112_26_gram482_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram481_left 0 0 2 3 (43561436595945) false).map Grid.toRows)
private def box12112_26_gram482_left : Option (Grid 12) := box12112_26_gram482_leftRows.map Grid.ofRows
private theorem box12112_26_gram482_left_eq : splitChild? row12112Orientation.signs box12112_26_gram481_left 0 0 2 3 (43561436595945) false = box12112_26_gram482_left := by decide +kernel

private def box12112_26_gram482_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram481_left 0 0 2 3 (43561436595945) true).map Grid.toRows)
private def box12112_26_gram482_right : Option (Grid 12) := box12112_26_gram482_rightRows.map Grid.ofRows
private theorem box12112_26_gram482_right_eq : splitChild? row12112Orientation.signs box12112_26_gram481_left 0 0 2 3 (43561436595945) true = box12112_26_gram482_right := by decide +kernel

private def box12112_26_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram482_left.bind (run row12112Orientation.signs 32 0x51baa1b8a187a8b5b873b563b1325132a7b8b3875386a8b5b873b563b263b8326532b3875386b873b2635163b8326532b387b873b173b863b263b37281325386b27676837283b26381635162863265322130))).map Grid.toRows)
private def box12112_26_gram483_run0 : Option (Grid 12) := box12112_26_gram483_run0Rows.map Grid.ofRows
private theorem box12112_26_gram483_run0_eq : (box12112_26_gram482_left.bind (run row12112Orientation.signs 32 0x51baa1b8a187a8b5b873b563b1325132a7b8b3875386a8b5b873b563b263b8326532b3875386b873b2635163b8326532b387b873b173b863b263b37281325386b27676837283b26381635162863265322130)) = box12112_26_gram483_run0 := by decide +kernel

private def box12112_26_gram483_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram483_run0.bind (run row12112Orientation.signs 9 0x51baa1b8a187a8b5b873b563b1325132a7b8))).map Grid.toRows)
private def box12112_26_gram483_run32 : Option (Grid 12) := box12112_26_gram483_run32Rows.map Grid.ofRows
private theorem box12112_26_gram483_run32_eq : (box12112_26_gram483_run0.bind (run row12112Orientation.signs 9 0x51baa1b8a187a8b5b873b563b1325132a7b8)) = box12112_26_gram483_run32 := by decide +kernel

private theorem box12112_26_gram483_run : box12112_26_gram482_left.bind (run row12112Orientation.signs 41 0x51baa1b8a187a8b5b873b563b1325132a7b8b3875386a8b5b873b563b263b8326532b3875386b873b2635163b8326532b387b873b173b863b263b37281325386b27676837283b26381635162863265322130) = box12112_26_gram483_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0x51baa1b8a187a8b5b873b563b1325132a7b8b3875386a8b5b873b563b263b8326532b3875386b873b2635163b8326532b387b873b173b863b263b37281325386b27676837283b26381635162863265322130 box12112_26_gram483_run0_eq (box12112_26_gram483_run32_eq)

def box12112_26_gram483 : Tree 12 := .close 41 0x51baa1b8a187a8b5b873b563b1325132a7b8b3875386a8b5b873b563b263b8326532b3875386b873b2635163b8326532b387b873b173b863b263b37281325386b27676837283b26381635162863265322130
private theorem box12112_26_gram483_checked : box12112_26_gram483.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram482_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram483_run (by decide +kernel)

private def box12112_26_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram482_right.bind (run row12112Orientation.signs 11 0xb263b3729286b276b165768372835162863261322130))).map Grid.toRows)
private def box12112_26_gram484_run0 : Option (Grid 12) := box12112_26_gram484_run0Rows.map Grid.ofRows
private theorem box12112_26_gram484_run0_eq : (box12112_26_gram482_right.bind (run row12112Orientation.signs 11 0xb263b3729286b276b165768372835162863261322130)) = box12112_26_gram484_run0 := by decide +kernel

private theorem box12112_26_gram484_run : box12112_26_gram482_right.bind (run row12112Orientation.signs 11 0xb263b3729286b276b165768372835162863261322130) = box12112_26_gram484_run0 :=
  box12112_26_gram484_run0_eq

private def box12112_26_gram484_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram484_run0 0 0 3 6 (-15268202445207) false).map Grid.toRows)
private def box12112_26_gram484_left : Option (Grid 12) := box12112_26_gram484_leftRows.map Grid.ofRows
private theorem box12112_26_gram484_left_eq : splitChild? row12112Orientation.signs box12112_26_gram484_run0 0 0 3 6 (-15268202445207) false = box12112_26_gram484_left := by decide +kernel

private def box12112_26_gram484_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram484_run0 0 0 3 6 (-15268202445207) true).map Grid.toRows)
private def box12112_26_gram484_right : Option (Grid 12) := box12112_26_gram484_rightRows.map Grid.ofRows
private theorem box12112_26_gram484_right_eq : splitChild? row12112Orientation.signs box12112_26_gram484_run0 0 0 3 6 (-15268202445207) true = box12112_26_gram484_right := by decide +kernel

private def box12112_26_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram484_left.bind (run row12112Orientation.signs 2 0x81636132))).map Grid.toRows)
private def box12112_26_gram485_run0 : Option (Grid 12) := box12112_26_gram485_run0Rows.map Grid.ofRows
private theorem box12112_26_gram485_run0_eq : (box12112_26_gram484_left.bind (run row12112Orientation.signs 2 0x81636132)) = box12112_26_gram485_run0 := by decide +kernel

private theorem box12112_26_gram485_run : box12112_26_gram484_left.bind (run row12112Orientation.signs 2 0x81636132) = box12112_26_gram485_run0 :=
  box12112_26_gram485_run0_eq

private def box12112_26_gram485_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram485_run0 0 0 2 8 (-106910469005981) false).map Grid.toRows)
private def box12112_26_gram485_left : Option (Grid 12) := box12112_26_gram485_leftRows.map Grid.ofRows
private theorem box12112_26_gram485_left_eq : splitChild? row12112Orientation.signs box12112_26_gram485_run0 0 0 2 8 (-106910469005981) false = box12112_26_gram485_left := by decide +kernel

private def box12112_26_gram485_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram485_run0 0 0 2 8 (-106910469005981) true).map Grid.toRows)
private def box12112_26_gram485_right : Option (Grid 12) := box12112_26_gram485_rightRows.map Grid.ofRows
private theorem box12112_26_gram485_right_eq : splitChild? row12112Orientation.signs box12112_26_gram485_run0 0 0 2 8 (-106910469005981) true = box12112_26_gram485_right := by decide +kernel

private def box12112_26_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram485_left.bind (run row12112Orientation.signs 14 0xa285a8b5b873b563b263b372b263b372b83265327283b2635382b372))).map Grid.toRows)
private def box12112_26_gram486_run0 : Option (Grid 12) := box12112_26_gram486_run0Rows.map Grid.ofRows
private theorem box12112_26_gram486_run0_eq : (box12112_26_gram485_left.bind (run row12112Orientation.signs 14 0xa285a8b5b873b563b263b372b263b372b83265327283b2635382b372)) = box12112_26_gram486_run0 := by decide +kernel

private theorem box12112_26_gram486_run : box12112_26_gram485_left.bind (run row12112Orientation.signs 14 0xa285a8b5b873b563b263b372b263b372b83265327283b2635382b372) = box12112_26_gram486_run0 :=
  box12112_26_gram486_run0_eq

private def box12112_26_gram486_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram486_run0 0 0 2 3 (51501008842754) false).map Grid.toRows)
private def box12112_26_gram486_left : Option (Grid 12) := box12112_26_gram486_leftRows.map Grid.ofRows
private theorem box12112_26_gram486_left_eq : splitChild? row12112Orientation.signs box12112_26_gram486_run0 0 0 2 3 (51501008842754) false = box12112_26_gram486_left := by decide +kernel

private def box12112_26_gram486_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram486_run0 0 0 2 3 (51501008842754) true).map Grid.toRows)
private def box12112_26_gram486_right : Option (Grid 12) := box12112_26_gram486_rightRows.map Grid.ofRows
private theorem box12112_26_gram486_right_eq : splitChild? row12112Orientation.signs box12112_26_gram486_run0 0 0 2 3 (51501008842754) true = box12112_26_gram486_right := by decide +kernel

private def box12112_26_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram486_left.bind (run row12112Orientation.signs 14 0x51baa1b8a8b5b1a5b56353825182b372a152b832b132813251322130))).map Grid.toRows)
private def box12112_26_gram487_run0 : Option (Grid 12) := box12112_26_gram487_run0Rows.map Grid.ofRows
private theorem box12112_26_gram487_run0_eq : (box12112_26_gram486_left.bind (run row12112Orientation.signs 14 0x51baa1b8a8b5b1a5b56353825182b372a152b832b132813251322130)) = box12112_26_gram487_run0 := by decide +kernel

private theorem box12112_26_gram487_run : box12112_26_gram486_left.bind (run row12112Orientation.signs 14 0x51baa1b8a8b5b1a5b56353825182b372a152b832b132813251322130) = box12112_26_gram487_run0 :=
  box12112_26_gram487_run0_eq

def box12112_26_gram487 : Tree 12 := .close 14 0x51baa1b8a8b5b1a5b56353825182b372a152b832b132813251322130
private theorem box12112_26_gram487_checked : box12112_26_gram487.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram486_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram487_run (by decide +kernel)

private def box12112_26_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram486_right.bind (run row12112Orientation.signs 13 0x51bab1a5a194b56391825182b372a1526532b132813251322130))).map Grid.toRows)
private def box12112_26_gram488_run0 : Option (Grid 12) := box12112_26_gram488_run0Rows.map Grid.ofRows
private theorem box12112_26_gram488_run0_eq : (box12112_26_gram486_right.bind (run row12112Orientation.signs 13 0x51bab1a5a194b56391825182b372a1526532b132813251322130)) = box12112_26_gram488_run0 := by decide +kernel

private theorem box12112_26_gram488_run : box12112_26_gram486_right.bind (run row12112Orientation.signs 13 0x51bab1a5a194b56391825182b372a1526532b132813251322130) = box12112_26_gram488_run0 :=
  box12112_26_gram488_run0_eq

def box12112_26_gram488 : Tree 12 := .close 13 0x51bab1a5a194b56391825182b372a1526532b132813251322130
private theorem box12112_26_gram488_checked : box12112_26_gram488.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram486_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram488_run (by decide +kernel)

def box12112_26_gram486 : Tree 12 := .split 14 0xa285a8b5b873b563b263b372b263b372b83265327283b2635382b372 2 3 (51501008842754) box12112_26_gram487 box12112_26_gram488
private theorem box12112_26_gram486_checked : box12112_26_gram486.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram485_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram486_run box12112_26_gram486_left_eq box12112_26_gram486_right_eq box12112_26_gram487_checked box12112_26_gram488_checked

private def box12112_26_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram485_right.bind (run row12112Orientation.signs 12 0x432143984285936284614251549695866582518286328132))).map Grid.toRows)
private def box12112_26_gram489_run0 : Option (Grid 12) := box12112_26_gram489_run0Rows.map Grid.ofRows
private theorem box12112_26_gram489_run0_eq : (box12112_26_gram485_right.bind (run row12112Orientation.signs 12 0x432143984285936284614251549695866582518286328132)) = box12112_26_gram489_run0 := by decide +kernel

private theorem box12112_26_gram489_run : box12112_26_gram485_right.bind (run row12112Orientation.signs 12 0x432143984285936284614251549695866582518286328132) = box12112_26_gram489_run0 :=
  box12112_26_gram489_run0_eq

def box12112_26_gram489 : Tree 12 := .close 12 0x432143984285936284614251549695866582518286328132
private theorem box12112_26_gram489_checked : box12112_26_gram489.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram485_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram489_run (by decide +kernel)

def box12112_26_gram485 : Tree 12 := .split 2 0x81636132 2 8 (-106910469005981) box12112_26_gram486 box12112_26_gram489
private theorem box12112_26_gram485_checked : box12112_26_gram485.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram484_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram485_run box12112_26_gram485_left_eq box12112_26_gram485_right_eq box12112_26_gram486_checked box12112_26_gram489_checked

private def box12112_26_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram484_right.bind (run row12112Orientation.signs 32 0x5386a8b5a265a6b3b8738673b563b26372638163a253b83265325386a3b576b38673b563b3726532538676b38673b2637263b372a38576b3b2637263b37265325386a8b576b3b873b563b2637263b372b832653276b3b2637263b372538676b3b26372636532b387538676b3b873b863b3726532b263b3728632))).map Grid.toRows)
private def box12112_26_gram490_run0 : Option (Grid 12) := box12112_26_gram490_run0Rows.map Grid.ofRows
private theorem box12112_26_gram490_run0_eq : (box12112_26_gram484_right.bind (run row12112Orientation.signs 32 0x5386a8b5a265a6b3b8738673b563b26372638163a253b83265325386a3b576b38673b563b3726532538676b38673b2637263b372a38576b3b2637263b37265325386a8b576b3b873b563b2637263b372b832653276b3b2637263b372538676b3b26372636532b387538676b3b873b863b3726532b263b3728632)) = box12112_26_gram490_run0 := by decide +kernel

private def box12112_26_gram490_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram490_run0.bind (run row12112Orientation.signs 29 0x5386a8b5a265a6b3b8738673b563b26372638163a253b83265325386a3b576b38673b563b3726532538676b38673b2637263b372a38576b3b263))).map Grid.toRows)
private def box12112_26_gram490_run32 : Option (Grid 12) := box12112_26_gram490_run32Rows.map Grid.ofRows
private theorem box12112_26_gram490_run32_eq : (box12112_26_gram490_run0.bind (run row12112Orientation.signs 29 0x5386a8b5a265a6b3b8738673b563b26372638163a253b83265325386a3b576b38673b563b3726532538676b38673b2637263b372a38576b3b263)) = box12112_26_gram490_run32 := by decide +kernel

private theorem box12112_26_gram490_run : box12112_26_gram484_right.bind (run row12112Orientation.signs 61 0x5386a8b5a265a6b3b8738673b563b26372638163a253b83265325386a3b576b38673b563b3726532538676b38673b2637263b372a38576b3b2637263b37265325386a8b576b3b873b563b2637263b372b832653276b3b2637263b372538676b3b26372636532b387538676b3b873b863b3726532b263b3728632) = box12112_26_gram490_run32 :=
  run_from_eq row12112Orientation.signs 32 29 0x5386a8b5a265a6b3b8738673b563b26372638163a253b83265325386a3b576b38673b563b3726532538676b38673b2637263b372a38576b3b2637263b37265325386a8b576b3b873b563b2637263b372b832653276b3b2637263b372538676b3b26372636532b387538676b3b873b863b3726532b263b3728632 box12112_26_gram490_run0_eq (box12112_26_gram490_run32_eq)

private def box12112_26_gram490_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram490_run32 0 0 2 8 (-106910469005981) false).map Grid.toRows)
private def box12112_26_gram490_left : Option (Grid 12) := box12112_26_gram490_leftRows.map Grid.ofRows
private theorem box12112_26_gram490_left_eq : splitChild? row12112Orientation.signs box12112_26_gram490_run32 0 0 2 8 (-106910469005981) false = box12112_26_gram490_left := by decide +kernel

private def box12112_26_gram490_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram490_run32 0 0 2 8 (-106910469005981) true).map Grid.toRows)
private def box12112_26_gram490_right : Option (Grid 12) := box12112_26_gram490_rightRows.map Grid.ofRows
private theorem box12112_26_gram490_right_eq : splitChild? row12112Orientation.signs box12112_26_gram490_run32 0 0 2 8 (-106910469005981) true = box12112_26_gram490_right := by decide +kernel

private theorem box12112_26_gram491_run : box12112_26_gram490_left.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram490_left :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram490_left

private def box12112_26_gram491_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram490_left 0 0 2 3 (51501008842754) false).map Grid.toRows)
private def box12112_26_gram491_left : Option (Grid 12) := box12112_26_gram491_leftRows.map Grid.ofRows
private theorem box12112_26_gram491_left_eq : splitChild? row12112Orientation.signs box12112_26_gram490_left 0 0 2 3 (51501008842754) false = box12112_26_gram491_left := by decide +kernel

private def box12112_26_gram491_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram490_left 0 0 2 3 (51501008842754) true).map Grid.toRows)
private def box12112_26_gram491_right : Option (Grid 12) := box12112_26_gram491_rightRows.map Grid.ofRows
private theorem box12112_26_gram491_right_eq : splitChild? row12112Orientation.signs box12112_26_gram490_left 0 0 2 3 (51501008842754) true = box12112_26_gram491_right := by decide +kernel

private def box12112_26_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram491_left.bind (run row12112Orientation.signs 9 0xb1a5b5635182a1526532b132813251322130))).map Grid.toRows)
private def box12112_26_gram492_run0 : Option (Grid 12) := box12112_26_gram492_run0Rows.map Grid.ofRows
private theorem box12112_26_gram492_run0_eq : (box12112_26_gram491_left.bind (run row12112Orientation.signs 9 0xb1a5b5635182a1526532b132813251322130)) = box12112_26_gram492_run0 := by decide +kernel

private theorem box12112_26_gram492_run : box12112_26_gram491_left.bind (run row12112Orientation.signs 9 0xb1a5b5635182a1526532b132813251322130) = box12112_26_gram492_run0 :=
  box12112_26_gram492_run0_eq

def box12112_26_gram492 : Tree 12 := .close 9 0xb1a5b5635182a1526532b132813251322130
private theorem box12112_26_gram492_checked : box12112_26_gram492.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram491_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram492_run (by decide +kernel)

private def box12112_26_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram491_right.bind (run row12112Orientation.signs 12 0xb1a5a194b563538291825182b3726532b132813251322130))).map Grid.toRows)
private def box12112_26_gram493_run0 : Option (Grid 12) := box12112_26_gram493_run0Rows.map Grid.ofRows
private theorem box12112_26_gram493_run0_eq : (box12112_26_gram491_right.bind (run row12112Orientation.signs 12 0xb1a5a194b563538291825182b3726532b132813251322130)) = box12112_26_gram493_run0 := by decide +kernel

private theorem box12112_26_gram493_run : box12112_26_gram491_right.bind (run row12112Orientation.signs 12 0xb1a5a194b563538291825182b3726532b132813251322130) = box12112_26_gram493_run0 :=
  box12112_26_gram493_run0_eq

def box12112_26_gram493 : Tree 12 := .close 12 0xb1a5a194b563538291825182b3726532b132813251322130
private theorem box12112_26_gram493_checked : box12112_26_gram493.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram491_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram493_run (by decide +kernel)

def box12112_26_gram491 : Tree 12 := .split 0 0x0 2 3 (51501008842754) box12112_26_gram492 box12112_26_gram493
private theorem box12112_26_gram491_checked : box12112_26_gram491.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram490_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram491_run box12112_26_gram491_left_eq box12112_26_gram491_right_eq box12112_26_gram492_checked box12112_26_gram493_checked

private def box12112_26_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram490_right.bind (run row12112Orientation.signs 21 0x815281328251325151baa1b85386a8b5b1a5b873b5635382a1825182b372b83286326532b13281325132))).map Grid.toRows)
private def box12112_26_gram494_run0 : Option (Grid 12) := box12112_26_gram494_run0Rows.map Grid.ofRows
private theorem box12112_26_gram494_run0_eq : (box12112_26_gram490_right.bind (run row12112Orientation.signs 21 0x815281328251325151baa1b85386a8b5b1a5b873b5635382a1825182b372b83286326532b13281325132)) = box12112_26_gram494_run0 := by decide +kernel

private theorem box12112_26_gram494_run : box12112_26_gram490_right.bind (run row12112Orientation.signs 21 0x815281328251325151baa1b85386a8b5b1a5b873b5635382a1825182b372b83286326532b13281325132) = box12112_26_gram494_run0 :=
  box12112_26_gram494_run0_eq

def box12112_26_gram494 : Tree 12 := .close 21 0x815281328251325151baa1b85386a8b5b1a5b873b5635382a1825182b372b83286326532b13281325132
private theorem box12112_26_gram494_checked : box12112_26_gram494.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram490_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram494_run (by decide +kernel)

def box12112_26_gram490 : Tree 12 := .split 61 0x5386a8b5a265a6b3b8738673b563b26372638163a253b83265325386a3b576b38673b563b3726532538676b38673b2637263b372a38576b3b2637263b37265325386a8b576b3b873b563b2637263b372b832653276b3b2637263b372538676b3b26372636532b387538676b3b873b863b3726532b263b3728632 2 8 (-106910469005981) box12112_26_gram491 box12112_26_gram494
private theorem box12112_26_gram490_checked : box12112_26_gram490.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram484_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram490_run box12112_26_gram490_left_eq box12112_26_gram490_right_eq box12112_26_gram491_checked box12112_26_gram494_checked

def box12112_26_gram484 : Tree 12 := .split 11 0xb263b3729286b276b165768372835162863261322130 3 6 (-15268202445207) box12112_26_gram485 box12112_26_gram490
private theorem box12112_26_gram484_checked : box12112_26_gram484.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram482_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram484_run box12112_26_gram484_left_eq box12112_26_gram484_right_eq box12112_26_gram485_checked box12112_26_gram490_checked

def box12112_26_gram482 : Tree 12 := .split 0 0x0 2 3 (43561436595945) box12112_26_gram483 box12112_26_gram484
private theorem box12112_26_gram482_checked : box12112_26_gram482.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram481_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram482_run box12112_26_gram482_left_eq box12112_26_gram482_right_eq box12112_26_gram483_checked box12112_26_gram484_checked

private def box12112_26_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram481_right.bind (run row12112Orientation.signs 32 0xb142b432b13242814251843143212130431032b8b873b263b8324031b38754969586b873b863b263653251324381b3875386b873b86381322130b387b873b173b863428632865186b376428576835183816365828632))).map Grid.toRows)
private def box12112_26_gram495_run0 : Option (Grid 12) := box12112_26_gram495_run0Rows.map Grid.ofRows
private theorem box12112_26_gram495_run0_eq : (box12112_26_gram481_right.bind (run row12112Orientation.signs 32 0xb142b432b13242814251843143212130431032b8b873b263b8324031b38754969586b873b863b263653251324381b3875386b873b86381322130b387b873b173b863428632865186b376428576835183816365828632)) = box12112_26_gram495_run0 := by decide +kernel

private def box12112_26_gram495_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram495_run0.bind (run row12112Orientation.signs 11 0xb142b432b13242814251843143212130431032b8b873))).map Grid.toRows)
private def box12112_26_gram495_run32 : Option (Grid 12) := box12112_26_gram495_run32Rows.map Grid.ofRows
private theorem box12112_26_gram495_run32_eq : (box12112_26_gram495_run0.bind (run row12112Orientation.signs 11 0xb142b432b13242814251843143212130431032b8b873)) = box12112_26_gram495_run32 := by decide +kernel

private theorem box12112_26_gram495_run : box12112_26_gram481_right.bind (run row12112Orientation.signs 43 0xb142b432b13242814251843143212130431032b8b873b263b8324031b38754969586b873b863b263653251324381b3875386b873b86381322130b387b873b173b863428632865186b376428576835183816365828632) = box12112_26_gram495_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0xb142b432b13242814251843143212130431032b8b873b263b8324031b38754969586b873b863b263653251324381b3875386b873b86381322130b387b873b173b863428632865186b376428576835183816365828632 box12112_26_gram495_run0_eq (box12112_26_gram495_run32_eq)

def box12112_26_gram495 : Tree 12 := .close 43 0xb142b432b13242814251843143212130431032b8b873b263b8324031b38754969586b873b863b263653251324381b3875386b873b86381322130b387b873b173b863428632865186b376428576835183816365828632
private theorem box12112_26_gram495_checked : box12112_26_gram495.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram481_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram495_run (by decide +kernel)

def box12112_26_gram481 : Tree 12 := .split 2 0x72636132 2 8 (-95592158019745) box12112_26_gram482 box12112_26_gram495
private theorem box12112_26_gram481_checked : box12112_26_gram481.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram480_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram481_run box12112_26_gram481_left_eq box12112_26_gram481_right_eq box12112_26_gram482_checked box12112_26_gram495_checked

private def box12112_26_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram480_right.bind (run row12112Orientation.signs 32 0xb873b26351b2b132b387b873b563b263b832b387b873b263b832b387b873b263b832b387b832b387b873b263b372b832b173b263b372b263b372b263b372728372637683b263865265326132))).map Grid.toRows)
private def box12112_26_gram496_run0 : Option (Grid 12) := box12112_26_gram496_run0Rows.map Grid.ofRows
private theorem box12112_26_gram496_run0_eq : (box12112_26_gram480_right.bind (run row12112Orientation.signs 32 0xb873b26351b2b132b387b873b563b263b832b387b873b263b832b387b873b263b832b387b832b387b873b263b372b832b173b263b372b263b372b263b372728372637683b263865265326132)) = box12112_26_gram496_run0 := by decide +kernel

private def box12112_26_gram496_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram496_run0.bind (run row12112Orientation.signs 6 0xb873b26351b2b132b387b873))).map Grid.toRows)
private def box12112_26_gram496_run32 : Option (Grid 12) := box12112_26_gram496_run32Rows.map Grid.ofRows
private theorem box12112_26_gram496_run32_eq : (box12112_26_gram496_run0.bind (run row12112Orientation.signs 6 0xb873b26351b2b132b387b873)) = box12112_26_gram496_run32 := by decide +kernel

private theorem box12112_26_gram496_run : box12112_26_gram480_right.bind (run row12112Orientation.signs 38 0xb873b26351b2b132b387b873b563b263b832b387b873b263b832b387b873b263b832b387b832b387b873b263b372b832b173b263b372b263b372b263b372728372637683b263865265326132) = box12112_26_gram496_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0xb873b26351b2b132b387b873b563b263b832b387b873b263b832b387b873b263b832b387b832b387b873b263b372b832b173b263b372b263b372b263b372728372637683b263865265326132 box12112_26_gram496_run0_eq (box12112_26_gram496_run32_eq)

private def box12112_26_gram496_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram496_run32 0 0 2 8 (-95592158019745) false).map Grid.toRows)
private def box12112_26_gram496_left : Option (Grid 12) := box12112_26_gram496_leftRows.map Grid.ofRows
private theorem box12112_26_gram496_left_eq : splitChild? row12112Orientation.signs box12112_26_gram496_run32 0 0 2 8 (-95592158019745) false = box12112_26_gram496_left := by decide +kernel

private def box12112_26_gram496_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram496_run32 0 0 2 8 (-95592158019745) true).map Grid.toRows)
private def box12112_26_gram496_right : Option (Grid 12) := box12112_26_gram496_rightRows.map Grid.ofRows
private theorem box12112_26_gram496_right_eq : splitChild? row12112Orientation.signs box12112_26_gram496_run32 0 0 2 8 (-95592158019745) true = box12112_26_gram496_right := by decide +kernel

private def box12112_26_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram496_left.bind (run row12112Orientation.signs 32 0xa2b8b387a8b5b873b563b263b832b387b873b263b832b387b873b263b832b387b873b263b832b3875386b873b263b8326532b3875386b263b8326532b3875386b2635163b8326532b3875386b873b263b3878163b8328632))).map Grid.toRows)
private def box12112_26_gram497_run0 : Option (Grid 12) := box12112_26_gram497_run0Rows.map Grid.ofRows
private theorem box12112_26_gram497_run0_eq : (box12112_26_gram496_left.bind (run row12112Orientation.signs 32 0xa2b8b387a8b5b873b563b263b832b387b873b263b832b387b873b263b832b387b873b263b832b3875386b873b263b8326532b3875386b263b8326532b3875386b2635163b8326532b3875386b873b263b3878163b8328632)) = box12112_26_gram497_run0 := by decide +kernel

private def box12112_26_gram497_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram497_run0.bind (run row12112Orientation.signs 12 0xa2b8b387a8b5b873b563b263b832b387b873b263b832b387))).map Grid.toRows)
private def box12112_26_gram497_run32 : Option (Grid 12) := box12112_26_gram497_run32Rows.map Grid.ofRows
private theorem box12112_26_gram497_run32_eq : (box12112_26_gram497_run0.bind (run row12112Orientation.signs 12 0xa2b8b387a8b5b873b563b263b832b387b873b263b832b387)) = box12112_26_gram497_run32 := by decide +kernel

private theorem box12112_26_gram497_run : box12112_26_gram496_left.bind (run row12112Orientation.signs 44 0xa2b8b387a8b5b873b563b263b832b387b873b263b832b387b873b263b832b387b873b263b832b3875386b873b263b8326532b3875386b263b8326532b3875386b2635163b8326532b3875386b873b263b3878163b8328632) = box12112_26_gram497_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0xa2b8b387a8b5b873b563b263b832b387b873b263b832b387b873b263b832b387b873b263b832b3875386b873b263b8326532b3875386b263b8326532b3875386b2635163b8326532b3875386b873b263b3878163b8328632 box12112_26_gram497_run0_eq (box12112_26_gram497_run32_eq)

private def box12112_26_gram497_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram497_run32 0 0 2 3 (43561436595945) false).map Grid.toRows)
private def box12112_26_gram497_left : Option (Grid 12) := box12112_26_gram497_leftRows.map Grid.ofRows
private theorem box12112_26_gram497_left_eq : splitChild? row12112Orientation.signs box12112_26_gram497_run32 0 0 2 3 (43561436595945) false = box12112_26_gram497_left := by decide +kernel

private def box12112_26_gram497_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram497_run32 0 0 2 3 (43561436595945) true).map Grid.toRows)
private def box12112_26_gram497_right : Option (Grid 12) := box12112_26_gram497_rightRows.map Grid.ofRows
private theorem box12112_26_gram497_right_eq : splitChild? row12112Orientation.signs box12112_26_gram497_run32 0 0 2 3 (43561436595945) true = box12112_26_gram497_right := by decide +kernel

private def box12112_26_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram497_left.bind (run row12112Orientation.signs 20 0x5321213051baa1b832b7a1865186a8b57283b873b563b263b382b832a63286326532b13281322130))).map Grid.toRows)
private def box12112_26_gram498_run0 : Option (Grid 12) := box12112_26_gram498_run0Rows.map Grid.ofRows
private theorem box12112_26_gram498_run0_eq : (box12112_26_gram497_left.bind (run row12112Orientation.signs 20 0x5321213051baa1b832b7a1865186a8b57283b873b563b263b382b832a63286326532b13281322130)) = box12112_26_gram498_run0 := by decide +kernel

private theorem box12112_26_gram498_run : box12112_26_gram497_left.bind (run row12112Orientation.signs 20 0x5321213051baa1b832b7a1865186a8b57283b873b563b263b382b832a63286326532b13281322130) = box12112_26_gram498_run0 :=
  box12112_26_gram498_run0_eq

def box12112_26_gram498 : Tree 12 := .close 20 0x5321213051baa1b832b7a1865186a8b57283b873b563b263b382b832a63286326532b13281322130
private theorem box12112_26_gram498_checked : box12112_26_gram498.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram497_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram498_run (by decide +kernel)

private def box12112_26_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram497_right.bind (run row12112Orientation.signs 21 0x51baa1b5b1a5b5636532b132513251bab3875386b1a5b873b563b263a152b83286326532b13251322130))).map Grid.toRows)
private def box12112_26_gram499_run0 : Option (Grid 12) := box12112_26_gram499_run0Rows.map Grid.ofRows
private theorem box12112_26_gram499_run0_eq : (box12112_26_gram497_right.bind (run row12112Orientation.signs 21 0x51baa1b5b1a5b5636532b132513251bab3875386b1a5b873b563b263a152b83286326532b13251322130)) = box12112_26_gram499_run0 := by decide +kernel

private theorem box12112_26_gram499_run : box12112_26_gram497_right.bind (run row12112Orientation.signs 21 0x51baa1b5b1a5b5636532b132513251bab3875386b1a5b873b563b263a152b83286326532b13251322130) = box12112_26_gram499_run0 :=
  box12112_26_gram499_run0_eq

def box12112_26_gram499 : Tree 12 := .close 21 0x51baa1b5b1a5b5636532b132513251bab3875386b1a5b873b563b263a152b83286326532b13251322130
private theorem box12112_26_gram499_checked : box12112_26_gram499.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram497_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram499_run (by decide +kernel)

def box12112_26_gram497 : Tree 12 := .split 44 0xa2b8b387a8b5b873b563b263b832b387b873b263b832b387b873b263b832b387b873b263b832b3875386b873b263b8326532b3875386b263b8326532b3875386b2635163b8326532b3875386b873b263b3878163b8328632 2 3 (43561436595945) box12112_26_gram498 box12112_26_gram499
private theorem box12112_26_gram497_checked : box12112_26_gram497.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram496_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram497_run box12112_26_gram497_left_eq box12112_26_gram497_right_eq box12112_26_gram498_checked box12112_26_gram499_checked

private def box12112_26_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram496_right.bind (run row12112Orientation.signs 5 0x76b37683b38263828632))).map Grid.toRows)
private def box12112_26_gram500_run0 : Option (Grid 12) := box12112_26_gram500_run0Rows.map Grid.ofRows
private theorem box12112_26_gram500_run0_eq : (box12112_26_gram496_right.bind (run row12112Orientation.signs 5 0x76b37683b38263828632)) = box12112_26_gram500_run0 := by decide +kernel

private theorem box12112_26_gram500_run : box12112_26_gram496_right.bind (run row12112Orientation.signs 5 0x76b37683b38263828632) = box12112_26_gram500_run0 :=
  box12112_26_gram500_run0_eq

def box12112_26_gram500 : Tree 12 := .close 5 0x76b37683b38263828632
private theorem box12112_26_gram500_checked : box12112_26_gram500.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram496_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram500_run (by decide +kernel)

def box12112_26_gram496 : Tree 12 := .split 38 0xb873b26351b2b132b387b873b563b263b832b387b873b263b832b387b873b263b832b387b832b387b873b263b372b832b173b263b372b263b372b263b372728372637683b263865265326132 2 8 (-95592158019745) box12112_26_gram497 box12112_26_gram500
private theorem box12112_26_gram496_checked : box12112_26_gram496.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram480_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram496_run box12112_26_gram496_left_eq box12112_26_gram496_right_eq box12112_26_gram497_checked box12112_26_gram500_checked

def box12112_26_gram480 : Tree 12 := .split 3 0x865265322130 3 6 (-3476440849032) box12112_26_gram481 box12112_26_gram496
theorem box12112_26_gram480_checked : box12112_26_gram480.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram479_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram480_run box12112_26_gram480_left_eq box12112_26_gram480_right_eq box12112_26_gram481_checked box12112_26_gram496_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
