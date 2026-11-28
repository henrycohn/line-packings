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
private theorem box12112_26_gram633_run : box12112_26_gram632_left.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram632_left :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram632_left

private def box12112_26_gram633_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram632_left 0 0 3 6 (43690605535665) false).map Grid.toRows)
private def box12112_26_gram633_left : Option (Grid 12) := box12112_26_gram633_leftRows.map Grid.ofRows
private theorem box12112_26_gram633_left_eq : splitChild? row12112Orientation.signs box12112_26_gram632_left 0 0 3 6 (43690605535665) false = box12112_26_gram633_left := by decide +kernel

private def box12112_26_gram633_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram632_left 0 0 3 6 (43690605535665) true).map Grid.toRows)
private def box12112_26_gram633_right : Option (Grid 12) := box12112_26_gram633_rightRows.map Grid.ofRows
private theorem box12112_26_gram633_right_eq : splitChild? row12112Orientation.signs box12112_26_gram632_left 0 0 3 6 (43690605535665) true = box12112_26_gram633_right := by decide +kernel

private def box12112_26_gram634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram633_left.bind (run row12112Orientation.signs 5 0x51626532613232802130))).map Grid.toRows)
private def box12112_26_gram634_run0 : Option (Grid 12) := box12112_26_gram634_run0Rows.map Grid.ofRows
private theorem box12112_26_gram634_run0_eq : (box12112_26_gram633_left.bind (run row12112Orientation.signs 5 0x51626532613232802130)) = box12112_26_gram634_run0 := by decide +kernel

private theorem box12112_26_gram634_run : box12112_26_gram633_left.bind (run row12112Orientation.signs 5 0x51626532613232802130) = box12112_26_gram634_run0 :=
  box12112_26_gram634_run0_eq

private def box12112_26_gram634_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram634_run0 0 0 2 8 (-186138645909634) false).map Grid.toRows)
private def box12112_26_gram634_left : Option (Grid 12) := box12112_26_gram634_leftRows.map Grid.ofRows
private theorem box12112_26_gram634_left_eq : splitChild? row12112Orientation.signs box12112_26_gram634_run0 0 0 2 8 (-186138645909634) false = box12112_26_gram634_left := by decide +kernel

private def box12112_26_gram634_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram634_run0 0 0 2 8 (-186138645909634) true).map Grid.toRows)
private def box12112_26_gram634_right : Option (Grid 12) := box12112_26_gram634_rightRows.map Grid.ofRows
private theorem box12112_26_gram634_right_eq : splitChild? row12112Orientation.signs box12112_26_gram634_run0 0 0 2 8 (-186138645909634) true = box12112_26_gram634_right := by decide +kernel

private def box12112_26_gram635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram634_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_26_gram635_run0 : Option (Grid 12) := box12112_26_gram635_run0Rows.map Grid.ofRows
private theorem box12112_26_gram635_run0_eq : (box12112_26_gram634_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_26_gram635_run0 := by decide +kernel

private theorem box12112_26_gram635_run : box12112_26_gram634_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_26_gram635_run0 :=
  box12112_26_gram635_run0_eq

def box12112_26_gram635 : Tree 12 := .close 1 0x8120
private theorem box12112_26_gram635_checked : box12112_26_gram635.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram634_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram635_run (by decide +kernel)

private theorem box12112_26_gram636_run : box12112_26_gram634_right.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram634_right :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram634_right

private def box12112_26_gram636_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram634_right 0 0 2 3 (41210206785673) false).map Grid.toRows)
private def box12112_26_gram636_left : Option (Grid 12) := box12112_26_gram636_leftRows.map Grid.ofRows
private theorem box12112_26_gram636_left_eq : splitChild? row12112Orientation.signs box12112_26_gram634_right 0 0 2 3 (41210206785673) false = box12112_26_gram636_left := by decide +kernel

private def box12112_26_gram636_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram634_right 0 0 2 3 (41210206785673) true).map Grid.toRows)
private def box12112_26_gram636_right : Option (Grid 12) := box12112_26_gram636_rightRows.map Grid.ofRows
private theorem box12112_26_gram636_right_eq : splitChild? row12112Orientation.signs box12112_26_gram634_right 0 0 2 3 (41210206785673) true = box12112_26_gram636_right := by decide +kernel

private def box12112_26_gram637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram636_left.bind (run row12112Orientation.signs 2 0x7283b173))).map Grid.toRows)
private def box12112_26_gram637_run0 : Option (Grid 12) := box12112_26_gram637_run0Rows.map Grid.ofRows
private theorem box12112_26_gram637_run0_eq : (box12112_26_gram636_left.bind (run row12112Orientation.signs 2 0x7283b173)) = box12112_26_gram637_run0 := by decide +kernel

private theorem box12112_26_gram637_run : box12112_26_gram636_left.bind (run row12112Orientation.signs 2 0x7283b173) = box12112_26_gram637_run0 :=
  box12112_26_gram637_run0_eq

private def box12112_26_gram637_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram637_run0 0 0 3 6 (31898843939491) false).map Grid.toRows)
private def box12112_26_gram637_left : Option (Grid 12) := box12112_26_gram637_leftRows.map Grid.ofRows
private theorem box12112_26_gram637_left_eq : splitChild? row12112Orientation.signs box12112_26_gram637_run0 0 0 3 6 (31898843939491) false = box12112_26_gram637_left := by decide +kernel

private def box12112_26_gram637_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram637_run0 0 0 3 6 (31898843939491) true).map Grid.toRows)
private def box12112_26_gram637_right : Option (Grid 12) := box12112_26_gram637_rightRows.map Grid.ofRows
private theorem box12112_26_gram637_right_eq : splitChild? row12112Orientation.signs box12112_26_gram637_run0 0 0 3 6 (31898843939491) true = box12112_26_gram637_right := by decide +kernel

private def box12112_26_gram638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram637_left.bind (run row12112Orientation.signs 3 0x763261326032))).map Grid.toRows)
private def box12112_26_gram638_run0 : Option (Grid 12) := box12112_26_gram638_run0Rows.map Grid.ofRows
private theorem box12112_26_gram638_run0_eq : (box12112_26_gram637_left.bind (run row12112Orientation.signs 3 0x763261326032)) = box12112_26_gram638_run0 := by decide +kernel

private theorem box12112_26_gram638_run : box12112_26_gram637_left.bind (run row12112Orientation.signs 3 0x763261326032) = box12112_26_gram638_run0 :=
  box12112_26_gram638_run0_eq

private def box12112_26_gram638_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram638_run0 0 0 2 8 (-174820334923398) false).map Grid.toRows)
private def box12112_26_gram638_left : Option (Grid 12) := box12112_26_gram638_leftRows.map Grid.ofRows
private theorem box12112_26_gram638_left_eq : splitChild? row12112Orientation.signs box12112_26_gram638_run0 0 0 2 8 (-174820334923398) false = box12112_26_gram638_left := by decide +kernel

private def box12112_26_gram638_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram638_run0 0 0 2 8 (-174820334923398) true).map Grid.toRows)
private def box12112_26_gram638_right : Option (Grid 12) := box12112_26_gram638_rightRows.map Grid.ofRows
private theorem box12112_26_gram638_right_eq : splitChild? row12112Orientation.signs box12112_26_gram638_run0 0 0 2 8 (-174820334923398) true = box12112_26_gram638_right := by decide +kernel

private def box12112_26_gram639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram638_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_26_gram639_run0 : Option (Grid 12) := box12112_26_gram639_run0Rows.map Grid.ofRows
private theorem box12112_26_gram639_run0_eq : (box12112_26_gram638_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_26_gram639_run0 := by decide +kernel

private theorem box12112_26_gram639_run : box12112_26_gram638_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_26_gram639_run0 :=
  box12112_26_gram639_run0_eq

def box12112_26_gram639 : Tree 12 := .close 1 0x8120
private theorem box12112_26_gram639_checked : box12112_26_gram639.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram638_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram639_run (by decide +kernel)

private def box12112_26_gram640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram638_right.bind (run row12112Orientation.signs 32 0x7285b263b37275807285b263b37280627580b263b3728673b263b3728062a052763272858673b263b3725062763275326532703272857563b26351635382b0825082))).map Grid.toRows)
private def box12112_26_gram640_run0 : Option (Grid 12) := box12112_26_gram640_run0Rows.map Grid.ofRows
private theorem box12112_26_gram640_run0_eq : (box12112_26_gram638_right.bind (run row12112Orientation.signs 32 0x7285b263b37275807285b263b37280627580b263b3728673b263b3728062a052763272858673b263b3725062763275326532703272857563b26351635382b0825082)) = box12112_26_gram640_run0 := by decide +kernel

private def box12112_26_gram640_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram640_run0.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_26_gram640_run32 : Option (Grid 12) := box12112_26_gram640_run32Rows.map Grid.ofRows
private theorem box12112_26_gram640_run32_eq : (box12112_26_gram640_run0.bind (run row12112Orientation.signs 1 0x7285)) = box12112_26_gram640_run32 := by decide +kernel

private theorem box12112_26_gram640_run : box12112_26_gram638_right.bind (run row12112Orientation.signs 33 0x7285b263b37275807285b263b37280627580b263b3728673b263b3728062a052763272858673b263b3725062763275326532703272857563b26351635382b0825082) = box12112_26_gram640_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x7285b263b37275807285b263b37280627580b263b3728673b263b3728062a052763272858673b263b3725062763275326532703272857563b26351635382b0825082 box12112_26_gram640_run0_eq (box12112_26_gram640_run32_eq)

private def box12112_26_gram640_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram640_run32 0 0 2 3 (34446249444000) false).map Grid.toRows)
private def box12112_26_gram640_left : Option (Grid 12) := box12112_26_gram640_leftRows.map Grid.ofRows
private theorem box12112_26_gram640_left_eq : splitChild? row12112Orientation.signs box12112_26_gram640_run32 0 0 2 3 (34446249444000) false = box12112_26_gram640_left := by decide +kernel

private def box12112_26_gram640_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram640_run32 0 0 2 3 (34446249444000) true).map Grid.toRows)
private def box12112_26_gram640_right : Option (Grid 12) := box12112_26_gram640_rightRows.map Grid.ofRows
private theorem box12112_26_gram640_right_eq : splitChild? row12112Orientation.signs box12112_26_gram640_run32 0 0 2 3 (34446249444000) true = box12112_26_gram640_right := by decide +kernel

private def box12112_26_gram641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram640_left.bind (run row12112Orientation.signs 32 0x51bab1a4a194b563b3729172b432b13271324251a150431054baa0b89286a8b572859265b8738673b563b2635163b063b37280625062763275326532b4324251a0514051a150421054baa0b89586a8b5728572838673b5637563b2635163b0635382b37280625062b8328632763265326132513260322130))).map Grid.toRows)
private def box12112_26_gram641_run0 : Option (Grid 12) := box12112_26_gram641_run0Rows.map Grid.ofRows
private theorem box12112_26_gram641_run0_eq : (box12112_26_gram640_left.bind (run row12112Orientation.signs 32 0x51bab1a4a194b563b3729172b432b13271324251a150431054baa0b89286a8b572859265b8738673b563b2635163b063b37280625062763275326532b4324251a0514051a150421054baa0b89586a8b5728572838673b5637563b2635163b0635382b37280625062b8328632763265326132513260322130)) = box12112_26_gram641_run0 := by decide +kernel

private def box12112_26_gram641_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram641_run0.bind (run row12112Orientation.signs 28 0x51bab1a4a194b563b3729172b432b13271324251a150431054baa0b89286a8b572859265b8738673b563b2635163b063b372806250627632))).map Grid.toRows)
private def box12112_26_gram641_run32 : Option (Grid 12) := box12112_26_gram641_run32Rows.map Grid.ofRows
private theorem box12112_26_gram641_run32_eq : (box12112_26_gram641_run0.bind (run row12112Orientation.signs 28 0x51bab1a4a194b563b3729172b432b13271324251a150431054baa0b89286a8b572859265b8738673b563b2635163b063b372806250627632)) = box12112_26_gram641_run32 := by decide +kernel

private theorem box12112_26_gram641_run : box12112_26_gram640_left.bind (run row12112Orientation.signs 60 0x51bab1a4a194b563b3729172b432b13271324251a150431054baa0b89286a8b572859265b8738673b563b2635163b063b37280625062763275326532b4324251a0514051a150421054baa0b89586a8b5728572838673b5637563b2635163b0635382b37280625062b8328632763265326132513260322130) = box12112_26_gram641_run32 :=
  run_from_eq row12112Orientation.signs 32 28 0x51bab1a4a194b563b3729172b432b13271324251a150431054baa0b89286a8b572859265b8738673b563b2635163b063b37280625062763275326532b4324251a0514051a150421054baa0b89586a8b5728572838673b5637563b2635163b0635382b37280625062b8328632763265326132513260322130 box12112_26_gram641_run0_eq (box12112_26_gram641_run32_eq)

def box12112_26_gram641 : Tree 12 := .close 60 0x51bab1a4a194b563b3729172b432b13271324251a150431054baa0b89286a8b572859265b8738673b563b2635163b063b37280625062763275326532b4324251a0514051a150421054baa0b89586a8b5728572838673b5637563b2635163b0635382b37280625062b8328632763265326132513260322130
private theorem box12112_26_gram641_checked : box12112_26_gram641.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram640_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram641_run (by decide +kernel)

private def box12112_26_gram642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram640_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_26_gram642_run0 : Option (Grid 12) := box12112_26_gram642_run0Rows.map Grid.ofRows
private theorem box12112_26_gram642_run0_eq : (box12112_26_gram640_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_26_gram642_run0 := by decide +kernel

private theorem box12112_26_gram642_run : box12112_26_gram640_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_26_gram642_run0 :=
  box12112_26_gram642_run0_eq

def box12112_26_gram642 : Tree 12 := .close 1 0x8032
private theorem box12112_26_gram642_checked : box12112_26_gram642.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram640_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram642_run (by decide +kernel)

def box12112_26_gram640 : Tree 12 := .split 33 0x7285b263b37275807285b263b37280627580b263b3728673b263b3728062a052763272858673b263b3725062763275326532703272857563b26351635382b0825082 2 3 (34446249444000) box12112_26_gram641 box12112_26_gram642
private theorem box12112_26_gram640_checked : box12112_26_gram640.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram638_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram640_run box12112_26_gram640_left_eq box12112_26_gram640_right_eq box12112_26_gram641_checked box12112_26_gram642_checked

def box12112_26_gram638 : Tree 12 := .split 3 0x763261326032 2 8 (-174820334923398) box12112_26_gram639 box12112_26_gram640
private theorem box12112_26_gram638_checked : box12112_26_gram638.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram637_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram638_run box12112_26_gram638_left_eq box12112_26_gram638_right_eq box12112_26_gram639_checked box12112_26_gram640_checked

private def box12112_26_gram643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram637_right.bind (run row12112Orientation.signs 2 0x76326532))).map Grid.toRows)
private def box12112_26_gram643_run0 : Option (Grid 12) := box12112_26_gram643_run0Rows.map Grid.ofRows
private theorem box12112_26_gram643_run0_eq : (box12112_26_gram637_right.bind (run row12112Orientation.signs 2 0x76326532)) = box12112_26_gram643_run0 := by decide +kernel

private theorem box12112_26_gram643_run : box12112_26_gram637_right.bind (run row12112Orientation.signs 2 0x76326532) = box12112_26_gram643_run0 :=
  box12112_26_gram643_run0_eq

private def box12112_26_gram643_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram643_run0 0 0 2 8 (-174820334923398) false).map Grid.toRows)
private def box12112_26_gram643_left : Option (Grid 12) := box12112_26_gram643_leftRows.map Grid.ofRows
private theorem box12112_26_gram643_left_eq : splitChild? row12112Orientation.signs box12112_26_gram643_run0 0 0 2 8 (-174820334923398) false = box12112_26_gram643_left := by decide +kernel

private def box12112_26_gram643_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram643_run0 0 0 2 8 (-174820334923398) true).map Grid.toRows)
private def box12112_26_gram643_right : Option (Grid 12) := box12112_26_gram643_rightRows.map Grid.ofRows
private theorem box12112_26_gram643_right_eq : splitChild? row12112Orientation.signs box12112_26_gram643_run0 0 0 2 8 (-174820334923398) true = box12112_26_gram643_right := by decide +kernel

private def box12112_26_gram644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram643_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_26_gram644_run0 : Option (Grid 12) := box12112_26_gram644_run0Rows.map Grid.ofRows
private theorem box12112_26_gram644_run0_eq : (box12112_26_gram643_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_26_gram644_run0 := by decide +kernel

private theorem box12112_26_gram644_run : box12112_26_gram643_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_26_gram644_run0 :=
  box12112_26_gram644_run0_eq

def box12112_26_gram644 : Tree 12 := .close 1 0x8120
private theorem box12112_26_gram644_checked : box12112_26_gram644.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram643_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram644_run (by decide +kernel)

private def box12112_26_gram645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram643_right.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b372b263b372b263b37272857563b26353825082))).map Grid.toRows)
private def box12112_26_gram645_run0 : Option (Grid 12) := box12112_26_gram645_run0Rows.map Grid.ofRows
private theorem box12112_26_gram645_run0_eq : (box12112_26_gram643_right.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b372b263b372b263b37272857563b26353825082)) = box12112_26_gram645_run0 := by decide +kernel

private theorem box12112_26_gram645_run : box12112_26_gram643_right.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b372b263b372b263b37272857563b26353825082) = box12112_26_gram645_run0 :=
  box12112_26_gram645_run0_eq

private def box12112_26_gram645_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram645_run0 0 0 2 3 (34446249444000) false).map Grid.toRows)
private def box12112_26_gram645_left : Option (Grid 12) := box12112_26_gram645_leftRows.map Grid.ofRows
private theorem box12112_26_gram645_left_eq : splitChild? row12112Orientation.signs box12112_26_gram645_run0 0 0 2 3 (34446249444000) false = box12112_26_gram645_left := by decide +kernel

private def box12112_26_gram645_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram645_run0 0 0 2 3 (34446249444000) true).map Grid.toRows)
private def box12112_26_gram645_right : Option (Grid 12) := box12112_26_gram645_rightRows.map Grid.ofRows
private theorem box12112_26_gram645_right_eq : splitChild? row12112Orientation.signs box12112_26_gram645_run0 0 0 2 3 (34446249444000) true = box12112_26_gram645_right := by decide +kernel

private def box12112_26_gram646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram645_left.bind (run row12112Orientation.signs 32 0x51bab1a4b432b132a13242514310a3b5a285b563b372a152b5324051421054baa3b8a2b8a3b7a8b572857283b5637563b2635163a7b25382b372b8327632653261322130))).map Grid.toRows)
private def box12112_26_gram646_run0 : Option (Grid 12) := box12112_26_gram646_run0Rows.map Grid.ofRows
private theorem box12112_26_gram646_run0_eq : (box12112_26_gram645_left.bind (run row12112Orientation.signs 32 0x51bab1a4b432b132a13242514310a3b5a285b563b372a152b5324051421054baa3b8a2b8a3b7a8b572857283b5637563b2635163a7b25382b372b8327632653261322130)) = box12112_26_gram646_run0 := by decide +kernel

private def box12112_26_gram646_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram646_run0.bind (run row12112Orientation.signs 2 0x51bab1a4))).map Grid.toRows)
private def box12112_26_gram646_run32 : Option (Grid 12) := box12112_26_gram646_run32Rows.map Grid.ofRows
private theorem box12112_26_gram646_run32_eq : (box12112_26_gram646_run0.bind (run row12112Orientation.signs 2 0x51bab1a4)) = box12112_26_gram646_run32 := by decide +kernel

private theorem box12112_26_gram646_run : box12112_26_gram645_left.bind (run row12112Orientation.signs 34 0x51bab1a4b432b132a13242514310a3b5a285b563b372a152b5324051421054baa3b8a2b8a3b7a8b572857283b5637563b2635163a7b25382b372b8327632653261322130) = box12112_26_gram646_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0x51bab1a4b432b132a13242514310a3b5a285b563b372a152b5324051421054baa3b8a2b8a3b7a8b572857283b5637563b2635163a7b25382b372b8327632653261322130 box12112_26_gram646_run0_eq (box12112_26_gram646_run32_eq)

def box12112_26_gram646 : Tree 12 := .close 34 0x51bab1a4b432b132a13242514310a3b5a285b563b372a152b5324051421054baa3b8a2b8a3b7a8b572857283b5637563b2635163a7b25382b372b8327632653261322130
private theorem box12112_26_gram646_checked : box12112_26_gram646.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram645_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram646_run (by decide +kernel)

private def box12112_26_gram647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram645_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_26_gram647_run0 : Option (Grid 12) := box12112_26_gram647_run0Rows.map Grid.ofRows
private theorem box12112_26_gram647_run0_eq : (box12112_26_gram645_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_26_gram647_run0 := by decide +kernel

private theorem box12112_26_gram647_run : box12112_26_gram645_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_26_gram647_run0 :=
  box12112_26_gram647_run0_eq

def box12112_26_gram647 : Tree 12 := .close 1 0x8032
private theorem box12112_26_gram647_checked : box12112_26_gram647.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram645_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram647_run (by decide +kernel)

def box12112_26_gram645 : Tree 12 := .split 15 0xb263b372b263b372b263b372b263b372b263b37272857563b26353825082 2 3 (34446249444000) box12112_26_gram646 box12112_26_gram647
private theorem box12112_26_gram645_checked : box12112_26_gram645.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram643_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram645_run box12112_26_gram645_left_eq box12112_26_gram645_right_eq box12112_26_gram646_checked box12112_26_gram647_checked

def box12112_26_gram643 : Tree 12 := .split 2 0x76326532 2 8 (-174820334923398) box12112_26_gram644 box12112_26_gram645
private theorem box12112_26_gram643_checked : box12112_26_gram643.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram637_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram643_run box12112_26_gram643_left_eq box12112_26_gram643_right_eq box12112_26_gram644_checked box12112_26_gram645_checked

def box12112_26_gram637 : Tree 12 := .split 2 0x7283b173 3 6 (31898843939491) box12112_26_gram638 box12112_26_gram643
private theorem box12112_26_gram637_checked : box12112_26_gram637.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram636_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram637_run box12112_26_gram637_left_eq box12112_26_gram637_right_eq box12112_26_gram638_checked box12112_26_gram643_checked

private def box12112_26_gram648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram636_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_26_gram648_run0 : Option (Grid 12) := box12112_26_gram648_run0Rows.map Grid.ofRows
private theorem box12112_26_gram648_run0_eq : (box12112_26_gram636_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_26_gram648_run0 := by decide +kernel

private theorem box12112_26_gram648_run : box12112_26_gram636_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_26_gram648_run0 :=
  box12112_26_gram648_run0_eq

def box12112_26_gram648 : Tree 12 := .close 1 0x8032
private theorem box12112_26_gram648_checked : box12112_26_gram648.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram636_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram648_run (by decide +kernel)

def box12112_26_gram636 : Tree 12 := .split 0 0x0 2 3 (41210206785673) box12112_26_gram637 box12112_26_gram648
private theorem box12112_26_gram636_checked : box12112_26_gram636.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram634_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram636_run box12112_26_gram636_left_eq box12112_26_gram636_right_eq box12112_26_gram637_checked box12112_26_gram648_checked

def box12112_26_gram634 : Tree 12 := .split 5 0x51626532613232802130 2 8 (-186138645909634) box12112_26_gram635 box12112_26_gram636
private theorem box12112_26_gram634_checked : box12112_26_gram634.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram633_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram634_run box12112_26_gram634_left_eq box12112_26_gram634_right_eq box12112_26_gram635_checked box12112_26_gram636_checked

private theorem box12112_26_gram649_run : box12112_26_gram633_right.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram633_right :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram633_right

private def box12112_26_gram649_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram633_right 0 0 2 8 (-186138645909634) false).map Grid.toRows)
private def box12112_26_gram649_left : Option (Grid 12) := box12112_26_gram649_leftRows.map Grid.ofRows
private theorem box12112_26_gram649_left_eq : splitChild? row12112Orientation.signs box12112_26_gram633_right 0 0 2 8 (-186138645909634) false = box12112_26_gram649_left := by decide +kernel

private def box12112_26_gram649_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram633_right 0 0 2 8 (-186138645909634) true).map Grid.toRows)
private def box12112_26_gram649_right : Option (Grid 12) := box12112_26_gram649_rightRows.map Grid.ofRows
private theorem box12112_26_gram649_right_eq : splitChild? row12112Orientation.signs box12112_26_gram633_right 0 0 2 8 (-186138645909634) true = box12112_26_gram649_right := by decide +kernel

private def box12112_26_gram650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram649_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_26_gram650_run0 : Option (Grid 12) := box12112_26_gram650_run0Rows.map Grid.ofRows
private theorem box12112_26_gram650_run0_eq : (box12112_26_gram649_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_26_gram650_run0 := by decide +kernel

private theorem box12112_26_gram650_run : box12112_26_gram649_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_26_gram650_run0 :=
  box12112_26_gram650_run0_eq

def box12112_26_gram650 : Tree 12 := .close 1 0x8120
private theorem box12112_26_gram650_checked : box12112_26_gram650.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram649_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram650_run (by decide +kernel)

private theorem box12112_26_gram651_run : box12112_26_gram649_right.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram649_right :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram649_right

private def box12112_26_gram651_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram649_right 0 0 2 3 (41960574435462) false).map Grid.toRows)
private def box12112_26_gram651_left : Option (Grid 12) := box12112_26_gram651_leftRows.map Grid.ofRows
private theorem box12112_26_gram651_left_eq : splitChild? row12112Orientation.signs box12112_26_gram649_right 0 0 2 3 (41960574435462) false = box12112_26_gram651_left := by decide +kernel

private def box12112_26_gram651_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram649_right 0 0 2 3 (41960574435462) true).map Grid.toRows)
private def box12112_26_gram651_right : Option (Grid 12) := box12112_26_gram651_rightRows.map Grid.ofRows
private theorem box12112_26_gram651_right_eq : splitChild? row12112Orientation.signs box12112_26_gram649_right 0 0 2 3 (41960574435462) true = box12112_26_gram651_right := by decide +kernel

private def box12112_26_gram652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram651_left.bind (run row12112Orientation.signs 4 0x51207283b1732130))).map Grid.toRows)
private def box12112_26_gram652_run0 : Option (Grid 12) := box12112_26_gram652_run0Rows.map Grid.ofRows
private theorem box12112_26_gram652_run0_eq : (box12112_26_gram651_left.bind (run row12112Orientation.signs 4 0x51207283b1732130)) = box12112_26_gram652_run0 := by decide +kernel

private theorem box12112_26_gram652_run : box12112_26_gram651_left.bind (run row12112Orientation.signs 4 0x51207283b1732130) = box12112_26_gram652_run0 :=
  box12112_26_gram652_run0_eq

private def box12112_26_gram652_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram652_run0 0 0 3 6 (55482367131839) false).map Grid.toRows)
private def box12112_26_gram652_left : Option (Grid 12) := box12112_26_gram652_leftRows.map Grid.ofRows
private theorem box12112_26_gram652_left_eq : splitChild? row12112Orientation.signs box12112_26_gram652_run0 0 0 3 6 (55482367131839) false = box12112_26_gram652_left := by decide +kernel

private def box12112_26_gram652_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram652_run0 0 0 3 6 (55482367131839) true).map Grid.toRows)
private def box12112_26_gram652_right : Option (Grid 12) := box12112_26_gram652_rightRows.map Grid.ofRows
private theorem box12112_26_gram652_right_eq : splitChild? row12112Orientation.signs box12112_26_gram652_run0 0 0 3 6 (55482367131839) true = box12112_26_gram652_right := by decide +kernel

private def box12112_26_gram653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram652_left.bind (run row12112Orientation.signs 2 0x76326532))).map Grid.toRows)
private def box12112_26_gram653_run0 : Option (Grid 12) := box12112_26_gram653_run0Rows.map Grid.ofRows
private theorem box12112_26_gram653_run0_eq : (box12112_26_gram652_left.bind (run row12112Orientation.signs 2 0x76326532)) = box12112_26_gram653_run0 := by decide +kernel

private theorem box12112_26_gram653_run : box12112_26_gram652_left.bind (run row12112Orientation.signs 2 0x76326532) = box12112_26_gram653_run0 :=
  box12112_26_gram653_run0_eq

private def box12112_26_gram653_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram653_run0 0 0 2 8 (-174820334923398) false).map Grid.toRows)
private def box12112_26_gram653_left : Option (Grid 12) := box12112_26_gram653_leftRows.map Grid.ofRows
private theorem box12112_26_gram653_left_eq : splitChild? row12112Orientation.signs box12112_26_gram653_run0 0 0 2 8 (-174820334923398) false = box12112_26_gram653_left := by decide +kernel

private def box12112_26_gram653_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram653_run0 0 0 2 8 (-174820334923398) true).map Grid.toRows)
private def box12112_26_gram653_right : Option (Grid 12) := box12112_26_gram653_rightRows.map Grid.ofRows
private theorem box12112_26_gram653_right_eq : splitChild? row12112Orientation.signs box12112_26_gram653_run0 0 0 2 8 (-174820334923398) true = box12112_26_gram653_right := by decide +kernel

private def box12112_26_gram654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram653_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_26_gram654_run0 : Option (Grid 12) := box12112_26_gram654_run0Rows.map Grid.ofRows
private theorem box12112_26_gram654_run0_eq : (box12112_26_gram653_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_26_gram654_run0 := by decide +kernel

private theorem box12112_26_gram654_run : box12112_26_gram653_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_26_gram654_run0 :=
  box12112_26_gram654_run0_eq

def box12112_26_gram654 : Tree 12 := .close 1 0x8120
private theorem box12112_26_gram654_checked : box12112_26_gram654.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram653_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram654_run (by decide +kernel)

private def box12112_26_gram655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram653_right.bind (run row12112Orientation.signs 14 0xb263b3727285b263b3727532b263b37272857563b26353825082b372))).map Grid.toRows)
private def box12112_26_gram655_run0 : Option (Grid 12) := box12112_26_gram655_run0Rows.map Grid.ofRows
private theorem box12112_26_gram655_run0_eq : (box12112_26_gram653_right.bind (run row12112Orientation.signs 14 0xb263b3727285b263b3727532b263b37272857563b26353825082b372)) = box12112_26_gram655_run0 := by decide +kernel

private theorem box12112_26_gram655_run : box12112_26_gram653_right.bind (run row12112Orientation.signs 14 0xb263b3727285b263b3727532b263b37272857563b26353825082b372) = box12112_26_gram655_run0 :=
  box12112_26_gram655_run0_eq

private def box12112_26_gram655_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram655_run0 0 0 2 3 (34821433268895) false).map Grid.toRows)
private def box12112_26_gram655_left : Option (Grid 12) := box12112_26_gram655_leftRows.map Grid.ofRows
private theorem box12112_26_gram655_left_eq : splitChild? row12112Orientation.signs box12112_26_gram655_run0 0 0 2 3 (34821433268895) false = box12112_26_gram655_left := by decide +kernel

private def box12112_26_gram655_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram655_run0 0 0 2 3 (34821433268895) true).map Grid.toRows)
private def box12112_26_gram655_right : Option (Grid 12) := box12112_26_gram655_rightRows.map Grid.ofRows
private theorem box12112_26_gram655_right_eq : splitChild? row12112Orientation.signs box12112_26_gram655_run0 0 0 2 3 (34821433268895) true = box12112_26_gram655_right := by decide +kernel

private def box12112_26_gram656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram655_left.bind (run row12112Orientation.signs 32 0x51bab1a4b432b132a13242514310a3b5a285a365b563b372a15265324051421054baa2b8a3b7a8b572857283b563b2635163a7b25382b372b8327532653261322130))).map Grid.toRows)
private def box12112_26_gram656_run0 : Option (Grid 12) := box12112_26_gram656_run0Rows.map Grid.ofRows
private theorem box12112_26_gram656_run0_eq : (box12112_26_gram655_left.bind (run row12112Orientation.signs 32 0x51bab1a4b432b132a13242514310a3b5a285a365b563b372a15265324051421054baa2b8a3b7a8b572857283b563b2635163a7b25382b372b8327532653261322130)) = box12112_26_gram656_run0 := by decide +kernel

private def box12112_26_gram656_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram656_run0.bind (run row12112Orientation.signs 1 0x51ba))).map Grid.toRows)
private def box12112_26_gram656_run32 : Option (Grid 12) := box12112_26_gram656_run32Rows.map Grid.ofRows
private theorem box12112_26_gram656_run32_eq : (box12112_26_gram656_run0.bind (run row12112Orientation.signs 1 0x51ba)) = box12112_26_gram656_run32 := by decide +kernel

private theorem box12112_26_gram656_run : box12112_26_gram655_left.bind (run row12112Orientation.signs 33 0x51bab1a4b432b132a13242514310a3b5a285a365b563b372a15265324051421054baa2b8a3b7a8b572857283b563b2635163a7b25382b372b8327532653261322130) = box12112_26_gram656_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x51bab1a4b432b132a13242514310a3b5a285a365b563b372a15265324051421054baa2b8a3b7a8b572857283b563b2635163a7b25382b372b8327532653261322130 box12112_26_gram656_run0_eq (box12112_26_gram656_run32_eq)

def box12112_26_gram656 : Tree 12 := .close 33 0x51bab1a4b432b132a13242514310a3b5a285a365b563b372a15265324051421054baa2b8a3b7a8b572857283b563b2635163a7b25382b372b8327532653261322130
private theorem box12112_26_gram656_checked : box12112_26_gram656.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram655_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram656_run (by decide +kernel)

private def box12112_26_gram657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram655_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_26_gram657_run0 : Option (Grid 12) := box12112_26_gram657_run0Rows.map Grid.ofRows
private theorem box12112_26_gram657_run0_eq : (box12112_26_gram655_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_26_gram657_run0 := by decide +kernel

private theorem box12112_26_gram657_run : box12112_26_gram655_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_26_gram657_run0 :=
  box12112_26_gram657_run0_eq

def box12112_26_gram657 : Tree 12 := .close 1 0x8032
private theorem box12112_26_gram657_checked : box12112_26_gram657.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram655_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram657_run (by decide +kernel)

def box12112_26_gram655 : Tree 12 := .split 14 0xb263b3727285b263b3727532b263b37272857563b26353825082b372 2 3 (34821433268895) box12112_26_gram656 box12112_26_gram657
private theorem box12112_26_gram655_checked : box12112_26_gram655.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram653_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram655_run box12112_26_gram655_left_eq box12112_26_gram655_right_eq box12112_26_gram656_checked box12112_26_gram657_checked

def box12112_26_gram653 : Tree 12 := .split 2 0x76326532 2 8 (-174820334923398) box12112_26_gram654 box12112_26_gram655
private theorem box12112_26_gram653_checked : box12112_26_gram653.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram652_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram653_run box12112_26_gram653_left_eq box12112_26_gram653_right_eq box12112_26_gram654_checked box12112_26_gram655_checked

private def box12112_26_gram658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram652_right.bind (run row12112Orientation.signs 2 0x65326132))).map Grid.toRows)
private def box12112_26_gram658_run0 : Option (Grid 12) := box12112_26_gram658_run0Rows.map Grid.ofRows
private theorem box12112_26_gram658_run0_eq : (box12112_26_gram652_right.bind (run row12112Orientation.signs 2 0x65326132)) = box12112_26_gram658_run0 := by decide +kernel

private theorem box12112_26_gram658_run : box12112_26_gram652_right.bind (run row12112Orientation.signs 2 0x65326132) = box12112_26_gram658_run0 :=
  box12112_26_gram658_run0_eq

private def box12112_26_gram658_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram658_run0 0 0 2 8 (-174820334923398) false).map Grid.toRows)
private def box12112_26_gram658_left : Option (Grid 12) := box12112_26_gram658_leftRows.map Grid.ofRows
private theorem box12112_26_gram658_left_eq : splitChild? row12112Orientation.signs box12112_26_gram658_run0 0 0 2 8 (-174820334923398) false = box12112_26_gram658_left := by decide +kernel

private def box12112_26_gram658_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram658_run0 0 0 2 8 (-174820334923398) true).map Grid.toRows)
private def box12112_26_gram658_right : Option (Grid 12) := box12112_26_gram658_rightRows.map Grid.ofRows
private theorem box12112_26_gram658_right_eq : splitChild? row12112Orientation.signs box12112_26_gram658_run0 0 0 2 8 (-174820334923398) true = box12112_26_gram658_right := by decide +kernel

private def box12112_26_gram659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram658_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_26_gram659_run0 : Option (Grid 12) := box12112_26_gram659_run0Rows.map Grid.ofRows
private theorem box12112_26_gram659_run0_eq : (box12112_26_gram658_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_26_gram659_run0 := by decide +kernel

private theorem box12112_26_gram659_run : box12112_26_gram658_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_26_gram659_run0 :=
  box12112_26_gram659_run0_eq

def box12112_26_gram659 : Tree 12 := .close 1 0x8120
private theorem box12112_26_gram659_checked : box12112_26_gram659.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram658_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram659_run (by decide +kernel)

private def box12112_26_gram660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram658_right.bind (run row12112Orientation.signs 27 0xa3b7a285b263a7b2b372a2b8a8b5b563b263b372b83272857563b26376b2b372b263b372b263b37272857563b26351635382b3727632))).map Grid.toRows)
private def box12112_26_gram660_run0 : Option (Grid 12) := box12112_26_gram660_run0Rows.map Grid.ofRows
private theorem box12112_26_gram660_run0_eq : (box12112_26_gram658_right.bind (run row12112Orientation.signs 27 0xa3b7a285b263a7b2b372a2b8a8b5b563b263b372b83272857563b26376b2b372b263b372b263b37272857563b26351635382b3727632)) = box12112_26_gram660_run0 := by decide +kernel

private theorem box12112_26_gram660_run : box12112_26_gram658_right.bind (run row12112Orientation.signs 27 0xa3b7a285b263a7b2b372a2b8a8b5b563b263b372b83272857563b26376b2b372b263b372b263b37272857563b26351635382b3727632) = box12112_26_gram660_run0 :=
  box12112_26_gram660_run0_eq

private def box12112_26_gram660_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram660_run0 0 0 2 3 (34821433268895) false).map Grid.toRows)
private def box12112_26_gram660_left : Option (Grid 12) := box12112_26_gram660_leftRows.map Grid.ofRows
private theorem box12112_26_gram660_left_eq : splitChild? row12112Orientation.signs box12112_26_gram660_run0 0 0 2 3 (34821433268895) false = box12112_26_gram660_left := by decide +kernel

private def box12112_26_gram660_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram660_run0 0 0 2 3 (34821433268895) true).map Grid.toRows)
private def box12112_26_gram660_right : Option (Grid 12) := box12112_26_gram660_rightRows.map Grid.ofRows
private theorem box12112_26_gram660_right_eq : splitChild? row12112Orientation.signs box12112_26_gram660_run0 0 0 2 3 (34821433268895) true = box12112_26_gram660_right := by decide +kernel

private def box12112_26_gram661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram660_left.bind (run row12112Orientation.signs 14 0x51bab132a132a3b8a2b8a3b5b873b5635382b372b362653251322130))).map Grid.toRows)
private def box12112_26_gram661_run0 : Option (Grid 12) := box12112_26_gram661_run0Rows.map Grid.ofRows
private theorem box12112_26_gram661_run0_eq : (box12112_26_gram660_left.bind (run row12112Orientation.signs 14 0x51bab132a132a3b8a2b8a3b5b873b5635382b372b362653251322130)) = box12112_26_gram661_run0 := by decide +kernel

private theorem box12112_26_gram661_run : box12112_26_gram660_left.bind (run row12112Orientation.signs 14 0x51bab132a132a3b8a2b8a3b5b873b5635382b372b362653251322130) = box12112_26_gram661_run0 :=
  box12112_26_gram661_run0_eq

def box12112_26_gram661 : Tree 12 := .close 14 0x51bab132a132a3b8a2b8a3b5b873b5635382b372b362653251322130
private theorem box12112_26_gram661_checked : box12112_26_gram661.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram660_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram661_run (by decide +kernel)

private def box12112_26_gram662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram660_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_26_gram662_run0 : Option (Grid 12) := box12112_26_gram662_run0Rows.map Grid.ofRows
private theorem box12112_26_gram662_run0_eq : (box12112_26_gram660_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_26_gram662_run0 := by decide +kernel

private theorem box12112_26_gram662_run : box12112_26_gram660_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_26_gram662_run0 :=
  box12112_26_gram662_run0_eq

def box12112_26_gram662 : Tree 12 := .close 1 0x8032
private theorem box12112_26_gram662_checked : box12112_26_gram662.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram660_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram662_run (by decide +kernel)

def box12112_26_gram660 : Tree 12 := .split 27 0xa3b7a285b263a7b2b372a2b8a8b5b563b263b372b83272857563b26376b2b372b263b372b263b37272857563b26351635382b3727632 2 3 (34821433268895) box12112_26_gram661 box12112_26_gram662
private theorem box12112_26_gram660_checked : box12112_26_gram660.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram658_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram660_run box12112_26_gram660_left_eq box12112_26_gram660_right_eq box12112_26_gram661_checked box12112_26_gram662_checked

def box12112_26_gram658 : Tree 12 := .split 2 0x65326132 2 8 (-174820334923398) box12112_26_gram659 box12112_26_gram660
private theorem box12112_26_gram658_checked : box12112_26_gram658.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram652_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram658_run box12112_26_gram658_left_eq box12112_26_gram658_right_eq box12112_26_gram659_checked box12112_26_gram660_checked

def box12112_26_gram652 : Tree 12 := .split 4 0x51207283b1732130 3 6 (55482367131839) box12112_26_gram653 box12112_26_gram658
private theorem box12112_26_gram652_checked : box12112_26_gram652.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram651_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram652_run box12112_26_gram652_left_eq box12112_26_gram652_right_eq box12112_26_gram653_checked box12112_26_gram658_checked

private def box12112_26_gram663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram651_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_26_gram663_run0 : Option (Grid 12) := box12112_26_gram663_run0Rows.map Grid.ofRows
private theorem box12112_26_gram663_run0_eq : (box12112_26_gram651_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_26_gram663_run0 := by decide +kernel

private theorem box12112_26_gram663_run : box12112_26_gram651_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_26_gram663_run0 :=
  box12112_26_gram663_run0_eq

def box12112_26_gram663 : Tree 12 := .close 1 0x8032
private theorem box12112_26_gram663_checked : box12112_26_gram663.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram651_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram663_run (by decide +kernel)

def box12112_26_gram651 : Tree 12 := .split 0 0x0 2 3 (41960574435462) box12112_26_gram652 box12112_26_gram663
private theorem box12112_26_gram651_checked : box12112_26_gram651.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram649_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram651_run box12112_26_gram651_left_eq box12112_26_gram651_right_eq box12112_26_gram652_checked box12112_26_gram663_checked

def box12112_26_gram649 : Tree 12 := .split 0 0x0 2 8 (-186138645909634) box12112_26_gram650 box12112_26_gram651
private theorem box12112_26_gram649_checked : box12112_26_gram649.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram633_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram649_run box12112_26_gram649_left_eq box12112_26_gram649_right_eq box12112_26_gram650_checked box12112_26_gram651_checked

def box12112_26_gram633 : Tree 12 := .split 0 0x0 3 6 (43690605535665) box12112_26_gram634 box12112_26_gram649
theorem box12112_26_gram633_checked : box12112_26_gram633.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram632_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram633_run box12112_26_gram633_left_eq box12112_26_gram633_right_eq box12112_26_gram634_checked box12112_26_gram649_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
