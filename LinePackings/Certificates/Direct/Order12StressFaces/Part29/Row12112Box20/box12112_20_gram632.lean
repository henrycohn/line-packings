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
private def box12112_20_gram632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram606_right.bind (run row12112Orientation.signs 2 0x75637683))).map Grid.toRows)
private def box12112_20_gram632_run0 : Option (Grid 12) := box12112_20_gram632_run0Rows.map Grid.ofRows
private theorem box12112_20_gram632_run0_eq : (box12112_20_gram606_right.bind (run row12112Orientation.signs 2 0x75637683)) = box12112_20_gram632_run0 := by decide +kernel

private theorem box12112_20_gram632_run : box12112_20_gram606_right.bind (run row12112Orientation.signs 2 0x75637683) = box12112_20_gram632_run0 :=
  box12112_20_gram632_run0_eq

private def box12112_20_gram632_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram632_run0 0 0 2 8 (-138943994674911) false).map Grid.toRows)
private def box12112_20_gram632_left : Option (Grid 12) := box12112_20_gram632_leftRows.map Grid.ofRows
private theorem box12112_20_gram632_left_eq : splitChild? row12112Orientation.signs box12112_20_gram632_run0 0 0 2 8 (-138943994674911) false = box12112_20_gram632_left := by decide +kernel

private def box12112_20_gram632_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram632_run0 0 0 2 8 (-138943994674911) true).map Grid.toRows)
private def box12112_20_gram632_right : Option (Grid 12) := box12112_20_gram632_rightRows.map Grid.ofRows
private theorem box12112_20_gram632_right_eq : splitChild? row12112Orientation.signs box12112_20_gram632_run0 0 0 2 8 (-138943994674911) true = box12112_20_gram632_right := by decide +kernel

private theorem box12112_20_gram633_run : box12112_20_gram632_left.bind (run row12112Orientation.signs 0 0x0) = box12112_20_gram632_left :=
  run_from_zero row12112Orientation.signs 0 box12112_20_gram632_left

private def box12112_20_gram633_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram632_left 0 0 2 3 (64440156103779) false).map Grid.toRows)
private def box12112_20_gram633_left : Option (Grid 12) := box12112_20_gram633_leftRows.map Grid.ofRows
private theorem box12112_20_gram633_left_eq : splitChild? row12112Orientation.signs box12112_20_gram632_left 0 0 2 3 (64440156103779) false = box12112_20_gram633_left := by decide +kernel

private def box12112_20_gram633_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram632_left 0 0 2 3 (64440156103779) true).map Grid.toRows)
private def box12112_20_gram633_right : Option (Grid 12) := box12112_20_gram633_rightRows.map Grid.ofRows
private theorem box12112_20_gram633_right_eq : splitChild? row12112Orientation.signs box12112_20_gram632_left 0 0 2 3 (64440156103779) true = box12112_20_gram633_right := by decide +kernel

private def box12112_20_gram634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram633_left.bind (run row12112Orientation.signs 29 0xb263b372b263b372b263b372b263b3727285a194b263b372917292717521728575217285728391837183b2639362b16281528132513292712130))).map Grid.toRows)
private def box12112_20_gram634_run0 : Option (Grid 12) := box12112_20_gram634_run0Rows.map Grid.ofRows
private theorem box12112_20_gram634_run0_eq : (box12112_20_gram633_left.bind (run row12112Orientation.signs 29 0xb263b372b263b372b263b372b263b3727285a194b263b372917292717521728575217285728391837183b2639362b16281528132513292712130)) = box12112_20_gram634_run0 := by decide +kernel

private theorem box12112_20_gram634_run : box12112_20_gram633_left.bind (run row12112Orientation.signs 29 0xb263b372b263b372b263b372b263b3727285a194b263b372917292717521728575217285728391837183b2639362b16281528132513292712130) = box12112_20_gram634_run0 :=
  box12112_20_gram634_run0_eq

private def box12112_20_gram634_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram634_run0 0 0 3 6 (53227133008841) false).map Grid.toRows)
private def box12112_20_gram634_left : Option (Grid 12) := box12112_20_gram634_leftRows.map Grid.ofRows
private theorem box12112_20_gram634_left_eq : splitChild? row12112Orientation.signs box12112_20_gram634_run0 0 0 3 6 (53227133008841) false = box12112_20_gram634_left := by decide +kernel

private def box12112_20_gram634_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram634_run0 0 0 3 6 (53227133008841) true).map Grid.toRows)
private def box12112_20_gram634_right : Option (Grid 12) := box12112_20_gram634_rightRows.map Grid.ofRows
private theorem box12112_20_gram634_right_eq : splitChild? row12112Orientation.signs box12112_20_gram634_run0 0 0 3 6 (53227133008841) true = box12112_20_gram634_right := by decide +kernel

private def box12112_20_gram635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram634_left.bind (run row12112Orientation.signs 10 0x51baa152a2b1b1a5a1949183b56393626532b132))).map Grid.toRows)
private def box12112_20_gram635_run0 : Option (Grid 12) := box12112_20_gram635_run0Rows.map Grid.ofRows
private theorem box12112_20_gram635_run0_eq : (box12112_20_gram634_left.bind (run row12112Orientation.signs 10 0x51baa152a2b1b1a5a1949183b56393626532b132)) = box12112_20_gram635_run0 := by decide +kernel

private theorem box12112_20_gram635_run : box12112_20_gram634_left.bind (run row12112Orientation.signs 10 0x51baa152a2b1b1a5a1949183b56393626532b132) = box12112_20_gram635_run0 :=
  box12112_20_gram635_run0_eq

def box12112_20_gram635 : Tree 12 := .close 10 0x51baa152a2b1b1a5a1949183b56393626532b132
private theorem box12112_20_gram635_checked : box12112_20_gram635.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram634_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram635_run (by decide +kernel)

private def box12112_20_gram636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram634_right.bind (run row12112Orientation.signs 32 0x51bab1a5a1949183b563a1528152b132a2b1532151bab1a5b563b372a152b132a2b1b1a5b563b263b372a152b132a2b1b1a5b563b263b372b132b263b37293626532))).map Grid.toRows)
private def box12112_20_gram636_run0 : Option (Grid 12) := box12112_20_gram636_run0Rows.map Grid.ofRows
private theorem box12112_20_gram636_run0_eq : (box12112_20_gram634_right.bind (run row12112Orientation.signs 32 0x51bab1a5a1949183b563a1528152b132a2b1532151bab1a5b563b372a152b132a2b1b1a5b563b263b372a152b132a2b1b1a5b563b263b372b132b263b37293626532)) = box12112_20_gram636_run0 := by decide +kernel

private def box12112_20_gram636_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram636_run0.bind (run row12112Orientation.signs 1 0x51ba))).map Grid.toRows)
private def box12112_20_gram636_run32 : Option (Grid 12) := box12112_20_gram636_run32Rows.map Grid.ofRows
private theorem box12112_20_gram636_run32_eq : (box12112_20_gram636_run0.bind (run row12112Orientation.signs 1 0x51ba)) = box12112_20_gram636_run32 := by decide +kernel

private theorem box12112_20_gram636_run : box12112_20_gram634_right.bind (run row12112Orientation.signs 33 0x51bab1a5a1949183b563a1528152b132a2b1532151bab1a5b563b372a152b132a2b1b1a5b563b263b372a152b132a2b1b1a5b563b263b372b132b263b37293626532) = box12112_20_gram636_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x51bab1a5a1949183b563a1528152b132a2b1532151bab1a5b563b372a152b132a2b1b1a5b563b263b372a152b132a2b1b1a5b563b263b372b132b263b37293626532 box12112_20_gram636_run0_eq (box12112_20_gram636_run32_eq)

def box12112_20_gram636 : Tree 12 := .close 33 0x51bab1a5a1949183b563a1528152b132a2b1532151bab1a5b563b372a152b132a2b1b1a5b563b263b372a152b132a2b1b1a5b563b263b372b132b263b37293626532
private theorem box12112_20_gram636_checked : box12112_20_gram636.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram634_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram636_run (by decide +kernel)

def box12112_20_gram634 : Tree 12 := .split 29 0xb263b372b263b372b263b372b263b3727285a194b263b372917292717521728575217285728391837183b2639362b16281528132513292712130 3 6 (53227133008841) box12112_20_gram635 box12112_20_gram636
private theorem box12112_20_gram634_checked : box12112_20_gram634.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram633_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram634_run box12112_20_gram634_left_eq box12112_20_gram634_right_eq box12112_20_gram635_checked box12112_20_gram636_checked

private def box12112_20_gram637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram633_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_20_gram637_run0 : Option (Grid 12) := box12112_20_gram637_run0Rows.map Grid.ofRows
private theorem box12112_20_gram637_run0_eq : (box12112_20_gram633_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_20_gram637_run0 := by decide +kernel

private theorem box12112_20_gram637_run : box12112_20_gram633_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_20_gram637_run0 :=
  box12112_20_gram637_run0_eq

def box12112_20_gram637 : Tree 12 := .close 1 0x8032
private theorem box12112_20_gram637_checked : box12112_20_gram637.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram633_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram637_run (by decide +kernel)

def box12112_20_gram633 : Tree 12 := .split 0 0x0 2 3 (64440156103779) box12112_20_gram634 box12112_20_gram637
private theorem box12112_20_gram633_checked : box12112_20_gram633.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram632_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram633_run box12112_20_gram633_left_eq box12112_20_gram633_right_eq box12112_20_gram634_checked box12112_20_gram637_checked

private def box12112_20_gram638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram632_right.bind (run row12112Orientation.signs 2 0x91727285))).map Grid.toRows)
private def box12112_20_gram638_run0 : Option (Grid 12) := box12112_20_gram638_run0Rows.map Grid.ofRows
private theorem box12112_20_gram638_run0_eq : (box12112_20_gram632_right.bind (run row12112Orientation.signs 2 0x91727285)) = box12112_20_gram638_run0 := by decide +kernel

private theorem box12112_20_gram638_run : box12112_20_gram632_right.bind (run row12112Orientation.signs 2 0x91727285) = box12112_20_gram638_run0 :=
  box12112_20_gram638_run0_eq

private def box12112_20_gram638_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram638_run0 0 0 2 3 (64440156103779) false).map Grid.toRows)
private def box12112_20_gram638_left : Option (Grid 12) := box12112_20_gram638_leftRows.map Grid.ofRows
private theorem box12112_20_gram638_left_eq : splitChild? row12112Orientation.signs box12112_20_gram638_run0 0 0 2 3 (64440156103779) false = box12112_20_gram638_left := by decide +kernel

private def box12112_20_gram638_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram638_run0 0 0 2 3 (64440156103779) true).map Grid.toRows)
private def box12112_20_gram638_right : Option (Grid 12) := box12112_20_gram638_rightRows.map Grid.ofRows
private theorem box12112_20_gram638_right_eq : splitChild? row12112Orientation.signs box12112_20_gram638_run0 0 0 2 3 (64440156103779) true = box12112_20_gram638_right := by decide +kernel

private def box12112_20_gram639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram638_left.bind (run row12112Orientation.signs 5 0x92717283b16251322130))).map Grid.toRows)
private def box12112_20_gram639_run0 : Option (Grid 12) := box12112_20_gram639_run0Rows.map Grid.ofRows
private theorem box12112_20_gram639_run0_eq : (box12112_20_gram638_left.bind (run row12112Orientation.signs 5 0x92717283b16251322130)) = box12112_20_gram639_run0 := by decide +kernel

private theorem box12112_20_gram639_run : box12112_20_gram638_left.bind (run row12112Orientation.signs 5 0x92717283b16251322130) = box12112_20_gram639_run0 :=
  box12112_20_gram639_run0_eq

private def box12112_20_gram639_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram639_run0 0 0 3 6 (53227133008841) false).map Grid.toRows)
private def box12112_20_gram639_left : Option (Grid 12) := box12112_20_gram639_leftRows.map Grid.ofRows
private theorem box12112_20_gram639_left_eq : splitChild? row12112Orientation.signs box12112_20_gram639_run0 0 0 3 6 (53227133008841) false = box12112_20_gram639_left := by decide +kernel

private def box12112_20_gram639_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram639_run0 0 0 3 6 (53227133008841) true).map Grid.toRows)
private def box12112_20_gram639_right : Option (Grid 12) := box12112_20_gram639_rightRows.map Grid.ofRows
private theorem box12112_20_gram639_right_eq : splitChild? row12112Orientation.signs box12112_20_gram639_run0 0 0 3 6 (53227133008841) true = box12112_20_gram639_right := by decide +kernel

private def box12112_20_gram640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram639_left.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b37272857563b263a1947683916265326132))).map Grid.toRows)
private def box12112_20_gram640_run0 : Option (Grid 12) := box12112_20_gram640_run0Rows.map Grid.ofRows
private theorem box12112_20_gram640_run0_eq : (box12112_20_gram639_left.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b37272857563b263a1947683916265326132)) = box12112_20_gram640_run0 := by decide +kernel

private theorem box12112_20_gram640_run : box12112_20_gram639_left.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b37272857563b263a1947683916265326132) = box12112_20_gram640_run0 :=
  box12112_20_gram640_run0_eq

private def box12112_20_gram640_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram640_run0 0 0 2 8 (-127490167093845) false).map Grid.toRows)
private def box12112_20_gram640_left : Option (Grid 12) := box12112_20_gram640_leftRows.map Grid.ofRows
private theorem box12112_20_gram640_left_eq : splitChild? row12112Orientation.signs box12112_20_gram640_run0 0 0 2 8 (-127490167093845) false = box12112_20_gram640_left := by decide +kernel

private def box12112_20_gram640_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram640_run0 0 0 2 8 (-127490167093845) true).map Grid.toRows)
private def box12112_20_gram640_right : Option (Grid 12) := box12112_20_gram640_rightRows.map Grid.ofRows
private theorem box12112_20_gram640_right_eq : splitChild? row12112Orientation.signs box12112_20_gram640_run0 0 0 2 8 (-127490167093845) true = box12112_20_gram640_right := by decide +kernel

private def box12112_20_gram641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram640_left.bind (run row12112Orientation.signs 14 0x7285b263b3727521b263b37271327285b263b3727521713272857283))).map Grid.toRows)
private def box12112_20_gram641_run0 : Option (Grid 12) := box12112_20_gram641_run0Rows.map Grid.ofRows
private theorem box12112_20_gram641_run0_eq : (box12112_20_gram640_left.bind (run row12112Orientation.signs 14 0x7285b263b3727521b263b37271327285b263b3727521713272857283)) = box12112_20_gram641_run0 := by decide +kernel

private theorem box12112_20_gram641_run : box12112_20_gram640_left.bind (run row12112Orientation.signs 14 0x7285b263b3727521b263b37271327285b263b3727521713272857283) = box12112_20_gram641_run0 :=
  box12112_20_gram641_run0_eq

private def box12112_20_gram641_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram641_run0 0 0 2 3 (57767749897191) false).map Grid.toRows)
private def box12112_20_gram641_left : Option (Grid 12) := box12112_20_gram641_leftRows.map Grid.ofRows
private theorem box12112_20_gram641_left_eq : splitChild? row12112Orientation.signs box12112_20_gram641_run0 0 0 2 3 (57767749897191) false = box12112_20_gram641_left := by decide +kernel

private def box12112_20_gram641_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram641_run0 0 0 2 3 (57767749897191) true).map Grid.toRows)
private def box12112_20_gram641_right : Option (Grid 12) := box12112_20_gram641_rightRows.map Grid.ofRows
private theorem box12112_20_gram641_right_eq : splitChild? row12112Orientation.signs box12112_20_gram641_run0 0 0 2 3 (57767749897191) true = box12112_20_gram641_right := by decide +kernel

private def box12112_20_gram642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram641_left.bind (run row12112Orientation.signs 10 0xb1a5a194b5635382b3729162b132613251322130))).map Grid.toRows)
private def box12112_20_gram642_run0 : Option (Grid 12) := box12112_20_gram642_run0Rows.map Grid.ofRows
private theorem box12112_20_gram642_run0_eq : (box12112_20_gram641_left.bind (run row12112Orientation.signs 10 0xb1a5a194b5635382b3729162b132613251322130)) = box12112_20_gram642_run0 := by decide +kernel

private theorem box12112_20_gram642_run : box12112_20_gram641_left.bind (run row12112Orientation.signs 10 0xb1a5a194b5635382b3729162b132613251322130) = box12112_20_gram642_run0 :=
  box12112_20_gram642_run0_eq

def box12112_20_gram642 : Tree 12 := .close 10 0xb1a5a194b5635382b3729162b132613251322130
private theorem box12112_20_gram642_checked : box12112_20_gram642.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram641_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram642_run (by decide +kernel)

private def box12112_20_gram643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram641_right.bind (run row12112Orientation.signs 17 0x21b7b1a57285a19491837183b563b263b372936281526532b1328132513275212130))).map Grid.toRows)
private def box12112_20_gram643_run0 : Option (Grid 12) := box12112_20_gram643_run0Rows.map Grid.ofRows
private theorem box12112_20_gram643_run0_eq : (box12112_20_gram641_right.bind (run row12112Orientation.signs 17 0x21b7b1a57285a19491837183b563b263b372936281526532b1328132513275212130)) = box12112_20_gram643_run0 := by decide +kernel

private theorem box12112_20_gram643_run : box12112_20_gram641_right.bind (run row12112Orientation.signs 17 0x21b7b1a57285a19491837183b563b263b372936281526532b1328132513275212130) = box12112_20_gram643_run0 :=
  box12112_20_gram643_run0_eq

def box12112_20_gram643 : Tree 12 := .close 17 0x21b7b1a57285a19491837183b563b263b372936281526532b1328132513275212130
private theorem box12112_20_gram643_checked : box12112_20_gram643.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram641_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram643_run (by decide +kernel)

def box12112_20_gram641 : Tree 12 := .split 14 0x7285b263b3727521b263b37271327285b263b3727521713272857283 2 3 (57767749897191) box12112_20_gram642 box12112_20_gram643
private theorem box12112_20_gram641_checked : box12112_20_gram641.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram640_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram641_run box12112_20_gram641_left_eq box12112_20_gram641_right_eq box12112_20_gram642_checked box12112_20_gram643_checked

private def box12112_20_gram644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram640_right.bind (run row12112Orientation.signs 14 0x321021b7b1a5b563b263b372b1726532713251327283b2635382b372))).map Grid.toRows)
private def box12112_20_gram644_run0 : Option (Grid 12) := box12112_20_gram644_run0Rows.map Grid.ofRows
private theorem box12112_20_gram644_run0_eq : (box12112_20_gram640_right.bind (run row12112Orientation.signs 14 0x321021b7b1a5b563b263b372b1726532713251327283b2635382b372)) = box12112_20_gram644_run0 := by decide +kernel

private theorem box12112_20_gram644_run : box12112_20_gram640_right.bind (run row12112Orientation.signs 14 0x321021b7b1a5b563b263b372b1726532713251327283b2635382b372) = box12112_20_gram644_run0 :=
  box12112_20_gram644_run0_eq

def box12112_20_gram644 : Tree 12 := .close 14 0x321021b7b1a5b563b263b372b1726532713251327283b2635382b372
private theorem box12112_20_gram644_checked : box12112_20_gram644.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram640_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram644_run (by decide +kernel)

def box12112_20_gram640 : Tree 12 := .split 14 0xb263b372b263b372b263b37272857563b263a1947683916265326132 2 8 (-127490167093845) box12112_20_gram641 box12112_20_gram644
private theorem box12112_20_gram640_checked : box12112_20_gram640.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram639_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram640_run box12112_20_gram640_left_eq box12112_20_gram640_right_eq box12112_20_gram641_checked box12112_20_gram644_checked

private def box12112_20_gram645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram639_right.bind (run row12112Orientation.signs 13 0x72857563b2637263b3727285a19476837563b263916265326132))).map Grid.toRows)
private def box12112_20_gram645_run0 : Option (Grid 12) := box12112_20_gram645_run0Rows.map Grid.ofRows
private theorem box12112_20_gram645_run0_eq : (box12112_20_gram639_right.bind (run row12112Orientation.signs 13 0x72857563b2637263b3727285a19476837563b263916265326132)) = box12112_20_gram645_run0 := by decide +kernel

private theorem box12112_20_gram645_run : box12112_20_gram639_right.bind (run row12112Orientation.signs 13 0x72857563b2637263b3727285a19476837563b263916265326132) = box12112_20_gram645_run0 :=
  box12112_20_gram645_run0_eq

private def box12112_20_gram645_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram645_run0 0 0 2 8 (-127490167093845) false).map Grid.toRows)
private def box12112_20_gram645_left : Option (Grid 12) := box12112_20_gram645_leftRows.map Grid.ofRows
private theorem box12112_20_gram645_left_eq : splitChild? row12112Orientation.signs box12112_20_gram645_run0 0 0 2 8 (-127490167093845) false = box12112_20_gram645_left := by decide +kernel

private def box12112_20_gram645_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram645_run0 0 0 2 8 (-127490167093845) true).map Grid.toRows)
private def box12112_20_gram645_right : Option (Grid 12) := box12112_20_gram645_rightRows.map Grid.ofRows
private theorem box12112_20_gram645_right_eq : splitChild? row12112Orientation.signs box12112_20_gram645_run0 0 0 2 8 (-127490167093845) true = box12112_20_gram645_right := by decide +kernel

private def box12112_20_gram646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram645_left.bind (run row12112Orientation.signs 7 0xb372b263b37272857283b263b372))).map Grid.toRows)
private def box12112_20_gram646_run0 : Option (Grid 12) := box12112_20_gram646_run0Rows.map Grid.ofRows
private theorem box12112_20_gram646_run0_eq : (box12112_20_gram645_left.bind (run row12112Orientation.signs 7 0xb372b263b37272857283b263b372)) = box12112_20_gram646_run0 := by decide +kernel

private theorem box12112_20_gram646_run : box12112_20_gram645_left.bind (run row12112Orientation.signs 7 0xb372b263b37272857283b263b372) = box12112_20_gram646_run0 :=
  box12112_20_gram646_run0_eq

private def box12112_20_gram646_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram646_run0 0 0 2 3 (57767749897191) false).map Grid.toRows)
private def box12112_20_gram646_left : Option (Grid 12) := box12112_20_gram646_leftRows.map Grid.ofRows
private theorem box12112_20_gram646_left_eq : splitChild? row12112Orientation.signs box12112_20_gram646_run0 0 0 2 3 (57767749897191) false = box12112_20_gram646_left := by decide +kernel

private def box12112_20_gram646_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram646_run0 0 0 2 3 (57767749897191) true).map Grid.toRows)
private def box12112_20_gram646_right : Option (Grid 12) := box12112_20_gram646_rightRows.map Grid.ofRows
private theorem box12112_20_gram646_right_eq : splitChild? row12112Orientation.signs box12112_20_gram646_run0 0 0 2 3 (57767749897191) true = box12112_20_gram646_right := by decide +kernel

private def box12112_20_gram647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram646_left.bind (run row12112Orientation.signs 8 0xb1a5a194b5639162b132613251322130))).map Grid.toRows)
private def box12112_20_gram647_run0 : Option (Grid 12) := box12112_20_gram647_run0Rows.map Grid.ofRows
private theorem box12112_20_gram647_run0_eq : (box12112_20_gram646_left.bind (run row12112Orientation.signs 8 0xb1a5a194b5639162b132613251322130)) = box12112_20_gram647_run0 := by decide +kernel

private theorem box12112_20_gram647_run : box12112_20_gram646_left.bind (run row12112Orientation.signs 8 0xb1a5a194b5639162b132613251322130) = box12112_20_gram647_run0 :=
  box12112_20_gram647_run0_eq

def box12112_20_gram647 : Tree 12 := .close 8 0xb1a5a194b5639162b132613251322130
private theorem box12112_20_gram647_checked : box12112_20_gram647.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram646_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram647_run (by decide +kernel)

private def box12112_20_gram648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram646_right.bind (run row12112Orientation.signs 9 0xb1a5a194b56391626532b132613251322130))).map Grid.toRows)
private def box12112_20_gram648_run0 : Option (Grid 12) := box12112_20_gram648_run0Rows.map Grid.ofRows
private theorem box12112_20_gram648_run0_eq : (box12112_20_gram646_right.bind (run row12112Orientation.signs 9 0xb1a5a194b56391626532b132613251322130)) = box12112_20_gram648_run0 := by decide +kernel

private theorem box12112_20_gram648_run : box12112_20_gram646_right.bind (run row12112Orientation.signs 9 0xb1a5a194b56391626532b132613251322130) = box12112_20_gram648_run0 :=
  box12112_20_gram648_run0_eq

def box12112_20_gram648 : Tree 12 := .close 9 0xb1a5a194b56391626532b132613251322130
private theorem box12112_20_gram648_checked : box12112_20_gram648.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram646_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram648_run (by decide +kernel)

def box12112_20_gram646 : Tree 12 := .split 7 0xb372b263b37272857283b263b372 2 3 (57767749897191) box12112_20_gram647 box12112_20_gram648
private theorem box12112_20_gram646_checked : box12112_20_gram646.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram645_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram646_run box12112_20_gram646_left_eq box12112_20_gram646_right_eq box12112_20_gram647_checked box12112_20_gram648_checked

private def box12112_20_gram649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram645_right.bind (run row12112Orientation.signs 11 0xb1a5b563b372b1726532713251327283b2635382b372))).map Grid.toRows)
private def box12112_20_gram649_run0 : Option (Grid 12) := box12112_20_gram649_run0Rows.map Grid.ofRows
private theorem box12112_20_gram649_run0_eq : (box12112_20_gram645_right.bind (run row12112Orientation.signs 11 0xb1a5b563b372b1726532713251327283b2635382b372)) = box12112_20_gram649_run0 := by decide +kernel

private theorem box12112_20_gram649_run : box12112_20_gram645_right.bind (run row12112Orientation.signs 11 0xb1a5b563b372b1726532713251327283b2635382b372) = box12112_20_gram649_run0 :=
  box12112_20_gram649_run0_eq

def box12112_20_gram649 : Tree 12 := .close 11 0xb1a5b563b372b1726532713251327283b2635382b372
private theorem box12112_20_gram649_checked : box12112_20_gram649.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram645_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram649_run (by decide +kernel)

def box12112_20_gram645 : Tree 12 := .split 13 0x72857563b2637263b3727285a19476837563b263916265326132 2 8 (-127490167093845) box12112_20_gram646 box12112_20_gram649
private theorem box12112_20_gram645_checked : box12112_20_gram645.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram639_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram645_run box12112_20_gram645_left_eq box12112_20_gram645_right_eq box12112_20_gram646_checked box12112_20_gram649_checked

def box12112_20_gram639 : Tree 12 := .split 5 0x92717283b16251322130 3 6 (53227133008841) box12112_20_gram640 box12112_20_gram645
private theorem box12112_20_gram639_checked : box12112_20_gram639.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram638_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram639_run box12112_20_gram639_left_eq box12112_20_gram639_right_eq box12112_20_gram640_checked box12112_20_gram645_checked

private def box12112_20_gram650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram638_right.bind (run row12112Orientation.signs 10 0x7285752172859271752172834253b16251322130))).map Grid.toRows)
private def box12112_20_gram650_run0 : Option (Grid 12) := box12112_20_gram650_run0Rows.map Grid.ofRows
private theorem box12112_20_gram650_run0_eq : (box12112_20_gram638_right.bind (run row12112Orientation.signs 10 0x7285752172859271752172834253b16251322130)) = box12112_20_gram650_run0 := by decide +kernel

private theorem box12112_20_gram650_run : box12112_20_gram638_right.bind (run row12112Orientation.signs 10 0x7285752172859271752172834253b16251322130) = box12112_20_gram650_run0 :=
  box12112_20_gram650_run0_eq

private def box12112_20_gram650_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram650_run0 0 0 3 6 (53227133008841) false).map Grid.toRows)
private def box12112_20_gram650_left : Option (Grid 12) := box12112_20_gram650_leftRows.map Grid.ofRows
private theorem box12112_20_gram650_left_eq : splitChild? row12112Orientation.signs box12112_20_gram650_run0 0 0 3 6 (53227133008841) false = box12112_20_gram650_left := by decide +kernel

private def box12112_20_gram650_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram650_run0 0 0 3 6 (53227133008841) true).map Grid.toRows)
private def box12112_20_gram650_right : Option (Grid 12) := box12112_20_gram650_rightRows.map Grid.ofRows
private theorem box12112_20_gram650_right_eq : splitChild? row12112Orientation.signs box12112_20_gram650_run0 0 0 3 6 (53227133008841) true = box12112_20_gram650_right := by decide +kernel

private def box12112_20_gram651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram650_left.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b263b372b263b3724210b263b372b2639362653261326032))).map Grid.toRows)
private def box12112_20_gram651_run0 : Option (Grid 12) := box12112_20_gram651_run0Rows.map Grid.ofRows
private theorem box12112_20_gram651_run0_eq : (box12112_20_gram650_left.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b263b372b263b3724210b263b372b2639362653261326032)) = box12112_20_gram651_run0 := by decide +kernel

private theorem box12112_20_gram651_run : box12112_20_gram650_left.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b263b372b263b3724210b263b372b2639362653261326032) = box12112_20_gram651_run0 :=
  box12112_20_gram651_run0_eq

private def box12112_20_gram651_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram651_run0 0 0 2 8 (-127490167093845) false).map Grid.toRows)
private def box12112_20_gram651_left : Option (Grid 12) := box12112_20_gram651_leftRows.map Grid.ofRows
private theorem box12112_20_gram651_left_eq : splitChild? row12112Orientation.signs box12112_20_gram651_run0 0 0 2 8 (-127490167093845) false = box12112_20_gram651_left := by decide +kernel

private def box12112_20_gram651_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram651_run0 0 0 2 8 (-127490167093845) true).map Grid.toRows)
private def box12112_20_gram651_right : Option (Grid 12) := box12112_20_gram651_rightRows.map Grid.ofRows
private theorem box12112_20_gram651_right_eq : splitChild? row12112Orientation.signs box12112_20_gram651_run0 0 0 2 8 (-127490167093845) true = box12112_20_gram651_right := by decide +kernel

private def box12112_20_gram652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram651_left.bind (run row12112Orientation.signs 32 0x54b15461b451b52154ba51bab1a46194b563b453b372b172a152a2b1645143216430421054bab1a5b563b263b372b172b4324391403172859183b263b37293624391927175217285a194728391837183b263b37281528132))).map Grid.toRows)
private def box12112_20_gram652_run0 : Option (Grid 12) := box12112_20_gram652_run0Rows.map Grid.ofRows
private theorem box12112_20_gram652_run0_eq : (box12112_20_gram651_left.bind (run row12112Orientation.signs 32 0x54b15461b451b52154ba51bab1a46194b563b453b372b172a152a2b1645143216430421054bab1a5b563b263b372b172b4324391403172859183b263b37293624391927175217285a194728391837183b263b37281528132)) = box12112_20_gram652_run0 := by decide +kernel

private def box12112_20_gram652_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram652_run0.bind (run row12112Orientation.signs 12 0x54b15461b451b52154ba51bab1a46194b563b453b372b172))).map Grid.toRows)
private def box12112_20_gram652_run32 : Option (Grid 12) := box12112_20_gram652_run32Rows.map Grid.ofRows
private theorem box12112_20_gram652_run32_eq : (box12112_20_gram652_run0.bind (run row12112Orientation.signs 12 0x54b15461b451b52154ba51bab1a46194b563b453b372b172)) = box12112_20_gram652_run32 := by decide +kernel

private theorem box12112_20_gram652_run : box12112_20_gram651_left.bind (run row12112Orientation.signs 44 0x54b15461b451b52154ba51bab1a46194b563b453b372b172a152a2b1645143216430421054bab1a5b563b263b372b172b4324391403172859183b263b37293624391927175217285a194728391837183b263b37281528132) = box12112_20_gram652_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0x54b15461b451b52154ba51bab1a46194b563b453b372b172a152a2b1645143216430421054bab1a5b563b263b372b172b4324391403172859183b263b37293624391927175217285a194728391837183b263b37281528132 box12112_20_gram652_run0_eq (box12112_20_gram652_run32_eq)

def box12112_20_gram652 : Tree 12 := .close 44 0x54b15461b451b52154ba51bab1a46194b563b453b372b172a152a2b1645143216430421054bab1a5b563b263b372b172b4324391403172859183b263b37293624391927175217285a194728391837183b263b37281528132
private theorem box12112_20_gram652_checked : box12112_20_gram652.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram651_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram652_run (by decide +kernel)

private def box12112_20_gram653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram651_right.bind (run row12112Orientation.signs 13 0xb263b372b263b37272859183b263b37275217285718381528132))).map Grid.toRows)
private def box12112_20_gram653_run0 : Option (Grid 12) := box12112_20_gram653_run0Rows.map Grid.ofRows
private theorem box12112_20_gram653_run0_eq : (box12112_20_gram651_right.bind (run row12112Orientation.signs 13 0xb263b372b263b37272859183b263b37275217285718381528132)) = box12112_20_gram653_run0 := by decide +kernel

private theorem box12112_20_gram653_run : box12112_20_gram651_right.bind (run row12112Orientation.signs 13 0xb263b372b263b37272859183b263b37275217285718381528132) = box12112_20_gram653_run0 :=
  box12112_20_gram653_run0_eq

private def box12112_20_gram653_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram653_run0 0 0 2 3 (71112562310367) false).map Grid.toRows)
private def box12112_20_gram653_left : Option (Grid 12) := box12112_20_gram653_leftRows.map Grid.ofRows
private theorem box12112_20_gram653_left_eq : splitChild? row12112Orientation.signs box12112_20_gram653_run0 0 0 2 3 (71112562310367) false = box12112_20_gram653_left := by decide +kernel

private def box12112_20_gram653_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram653_run0 0 0 2 3 (71112562310367) true).map Grid.toRows)
private def box12112_20_gram653_right : Option (Grid 12) := box12112_20_gram653_rightRows.map Grid.ofRows
private theorem box12112_20_gram653_right_eq : splitChild? row12112Orientation.signs box12112_20_gram653_run0 0 0 2 3 (71112562310367) true = box12112_20_gram653_right := by decide +kernel

private def box12112_20_gram654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram653_left.bind (run row12112Orientation.signs 18 0xb172713272b1b1a5a194728391837183b5635382b372936281526532b132813251322130))).map Grid.toRows)
private def box12112_20_gram654_run0 : Option (Grid 12) := box12112_20_gram654_run0Rows.map Grid.ofRows
private theorem box12112_20_gram654_run0_eq : (box12112_20_gram653_left.bind (run row12112Orientation.signs 18 0xb172713272b1b1a5a194728391837183b5635382b372936281526532b132813251322130)) = box12112_20_gram654_run0 := by decide +kernel

private theorem box12112_20_gram654_run : box12112_20_gram653_left.bind (run row12112Orientation.signs 18 0xb172713272b1b1a5a194728391837183b5635382b372936281526532b132813251322130) = box12112_20_gram654_run0 :=
  box12112_20_gram654_run0_eq

def box12112_20_gram654 : Tree 12 := .close 18 0xb172713272b1b1a5a194728391837183b5635382b372936281526532b132813251322130
private theorem box12112_20_gram654_checked : box12112_20_gram654.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram653_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram654_run (by decide +kernel)

private def box12112_20_gram655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram653_right.bind (run row12112Orientation.signs 32 0x643242b1b461645143514251b42154ba51ba42a5b1a4a194b563a982b372b172a152b432a2b1439192715461a2514210b1a5a194728391837183b563b2634253b372b172936281526532b132813271326132513292712130))).map Grid.toRows)
private def box12112_20_gram655_run0 : Option (Grid 12) := box12112_20_gram655_run0Rows.map Grid.ofRows
private theorem box12112_20_gram655_run0_eq : (box12112_20_gram653_right.bind (run row12112Orientation.signs 32 0x643242b1b461645143514251b42154ba51ba42a5b1a4a194b563a982b372b172a152b432a2b1439192715461a2514210b1a5a194728391837183b563b2634253b372b172936281526532b132813271326132513292712130)) = box12112_20_gram655_run0 := by decide +kernel

private def box12112_20_gram655_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram655_run0.bind (run row12112Orientation.signs 12 0x643242b1b461645143514251b42154ba51ba42a5b1a4a194))).map Grid.toRows)
private def box12112_20_gram655_run32 : Option (Grid 12) := box12112_20_gram655_run32Rows.map Grid.ofRows
private theorem box12112_20_gram655_run32_eq : (box12112_20_gram655_run0.bind (run row12112Orientation.signs 12 0x643242b1b461645143514251b42154ba51ba42a5b1a4a194)) = box12112_20_gram655_run32 := by decide +kernel

private theorem box12112_20_gram655_run : box12112_20_gram653_right.bind (run row12112Orientation.signs 44 0x643242b1b461645143514251b42154ba51ba42a5b1a4a194b563a982b372b172a152b432a2b1439192715461a2514210b1a5a194728391837183b563b2634253b372b172936281526532b132813271326132513292712130) = box12112_20_gram655_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0x643242b1b461645143514251b42154ba51ba42a5b1a4a194b563a982b372b172a152b432a2b1439192715461a2514210b1a5a194728391837183b563b2634253b372b172936281526532b132813271326132513292712130 box12112_20_gram655_run0_eq (box12112_20_gram655_run32_eq)

def box12112_20_gram655 : Tree 12 := .close 44 0x643242b1b461645143514251b42154ba51ba42a5b1a4a194b563a982b372b172a152b432a2b1439192715461a2514210b1a5a194728391837183b563b2634253b372b172936281526532b132813271326132513292712130
private theorem box12112_20_gram655_checked : box12112_20_gram655.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram653_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram655_run (by decide +kernel)

def box12112_20_gram653 : Tree 12 := .split 13 0xb263b372b263b37272859183b263b37275217285718381528132 2 3 (71112562310367) box12112_20_gram654 box12112_20_gram655
private theorem box12112_20_gram653_checked : box12112_20_gram653.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram651_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram653_run box12112_20_gram653_left_eq box12112_20_gram653_right_eq box12112_20_gram654_checked box12112_20_gram655_checked

def box12112_20_gram651 : Tree 12 := .split 20 0xb263b372b263b372b263b372b263b372b263b372b263b3724210b263b372b2639362653261326032 2 8 (-127490167093845) box12112_20_gram652 box12112_20_gram653
private theorem box12112_20_gram651_checked : box12112_20_gram651.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram650_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram651_run box12112_20_gram651_left_eq box12112_20_gram651_right_eq box12112_20_gram652_checked box12112_20_gram653_checked

private def box12112_20_gram656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram650_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b372b263b372b263916265326132))).map Grid.toRows)
private def box12112_20_gram656_run0 : Option (Grid 12) := box12112_20_gram656_run0Rows.map Grid.ofRows
private theorem box12112_20_gram656_run0_eq : (box12112_20_gram650_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b372b263b372b263916265326132)) = box12112_20_gram656_run0 := by decide +kernel

private theorem box12112_20_gram656_run : box12112_20_gram650_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b372b263b372b263916265326132) = box12112_20_gram656_run0 :=
  box12112_20_gram656_run0_eq

private def box12112_20_gram656_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram656_run0 0 0 2 8 (-127490167093845) false).map Grid.toRows)
private def box12112_20_gram656_left : Option (Grid 12) := box12112_20_gram656_leftRows.map Grid.ofRows
private theorem box12112_20_gram656_left_eq : splitChild? row12112Orientation.signs box12112_20_gram656_run0 0 0 2 8 (-127490167093845) false = box12112_20_gram656_left := by decide +kernel

private def box12112_20_gram656_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram656_run0 0 0 2 8 (-127490167093845) true).map Grid.toRows)
private def box12112_20_gram656_right : Option (Grid 12) := box12112_20_gram656_rightRows.map Grid.ofRows
private theorem box12112_20_gram656_right_eq : splitChild? row12112Orientation.signs box12112_20_gram656_run0 0 0 2 8 (-127490167093845) true = box12112_20_gram656_right := by decide +kernel

private def box12112_20_gram657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram656_left.bind (run row12112Orientation.signs 32 0xb1a4a1949183a982a1528152b432a2b1a2514251421051bab1a5b563b263b372b172a152a2b14391b1a57285a1949183b563b263b372b172936292717521728572837183b263b37281528132))).map Grid.toRows)
private def box12112_20_gram657_run0 : Option (Grid 12) := box12112_20_gram657_run0Rows.map Grid.ofRows
private theorem box12112_20_gram657_run0_eq : (box12112_20_gram656_left.bind (run row12112Orientation.signs 32 0xb1a4a1949183a982a1528152b432a2b1a2514251421051bab1a5b563b263b372b172a152a2b14391b1a57285a1949183b563b263b372b172936292717521728572837183b263b37281528132)) = box12112_20_gram657_run0 := by decide +kernel

private def box12112_20_gram657_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram657_run0.bind (run row12112Orientation.signs 6 0xb1a4a1949183a982a1528152))).map Grid.toRows)
private def box12112_20_gram657_run32 : Option (Grid 12) := box12112_20_gram657_run32Rows.map Grid.ofRows
private theorem box12112_20_gram657_run32_eq : (box12112_20_gram657_run0.bind (run row12112Orientation.signs 6 0xb1a4a1949183a982a1528152)) = box12112_20_gram657_run32 := by decide +kernel

private theorem box12112_20_gram657_run : box12112_20_gram656_left.bind (run row12112Orientation.signs 38 0xb1a4a1949183a982a1528152b432a2b1a2514251421051bab1a5b563b263b372b172a152a2b14391b1a57285a1949183b563b263b372b172936292717521728572837183b263b37281528132) = box12112_20_gram657_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0xb1a4a1949183a982a1528152b432a2b1a2514251421051bab1a5b563b263b372b172a152a2b14391b1a57285a1949183b563b263b372b172936292717521728572837183b263b37281528132 box12112_20_gram657_run0_eq (box12112_20_gram657_run32_eq)

def box12112_20_gram657 : Tree 12 := .close 38 0xb1a4a1949183a982a1528152b432a2b1a2514251421051bab1a5b563b263b372b172a152a2b14391b1a57285a1949183b563b263b372b172936292717521728572837183b263b37281528132
private theorem box12112_20_gram657_checked : box12112_20_gram657.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram656_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram657_run (by decide +kernel)

private def box12112_20_gram658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram656_right.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b2634031b37243917285b263b3729362927175217285718381528132))).map Grid.toRows)
private def box12112_20_gram658_run0 : Option (Grid 12) := box12112_20_gram658_run0Rows.map Grid.ofRows
private theorem box12112_20_gram658_run0_eq : (box12112_20_gram656_right.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b2634031b37243917285b263b3729362927175217285718381528132)) = box12112_20_gram658_run0 := by decide +kernel

private theorem box12112_20_gram658_run : box12112_20_gram656_right.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b2634031b37243917285b263b3729362927175217285718381528132) = box12112_20_gram658_run0 :=
  box12112_20_gram658_run0_eq

private def box12112_20_gram658_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram658_run0 0 0 2 3 (71112562310367) false).map Grid.toRows)
private def box12112_20_gram658_left : Option (Grid 12) := box12112_20_gram658_leftRows.map Grid.ofRows
private theorem box12112_20_gram658_left_eq : splitChild? row12112Orientation.signs box12112_20_gram658_run0 0 0 2 3 (71112562310367) false = box12112_20_gram658_left := by decide +kernel

private def box12112_20_gram658_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram658_run0 0 0 2 3 (71112562310367) true).map Grid.toRows)
private def box12112_20_gram658_right : Option (Grid 12) := box12112_20_gram658_rightRows.map Grid.ofRows
private theorem box12112_20_gram658_right_eq : splitChild? row12112Orientation.signs box12112_20_gram658_run0 0 0 2 3 (71112562310367) true = box12112_20_gram658_right := by decide +kernel

private def box12112_20_gram659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram658_left.bind (run row12112Orientation.signs 16 0xb73272b1b321b1a5a1947283b563b2635382b37291626532b132613251322130))).map Grid.toRows)
private def box12112_20_gram659_run0 : Option (Grid 12) := box12112_20_gram659_run0Rows.map Grid.ofRows
private theorem box12112_20_gram659_run0_eq : (box12112_20_gram658_left.bind (run row12112Orientation.signs 16 0xb73272b1b321b1a5a1947283b563b2635382b37291626532b132613251322130)) = box12112_20_gram659_run0 := by decide +kernel

private theorem box12112_20_gram659_run : box12112_20_gram658_left.bind (run row12112Orientation.signs 16 0xb73272b1b321b1a5a1947283b563b2635382b37291626532b132613251322130) = box12112_20_gram659_run0 :=
  box12112_20_gram659_run0_eq

def box12112_20_gram659 : Tree 12 := .close 16 0xb73272b1b321b1a5a1947283b563b2635382b37291626532b132613251322130
private theorem box12112_20_gram659_checked : box12112_20_gram659.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram658_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram659_run (by decide +kernel)

private def box12112_20_gram660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram658_right.bind (run row12112Orientation.signs 32 0x51bab1a4a194b563a982b372b172a152b432a2b143919271a251b3214210b1a57285a194978372837183b563b26342539362916281526532b132813261325132927175212130))).map Grid.toRows)
private def box12112_20_gram660_run0 : Option (Grid 12) := box12112_20_gram660_run0Rows.map Grid.ofRows
private theorem box12112_20_gram660_run0_eq : (box12112_20_gram658_right.bind (run row12112Orientation.signs 32 0x51bab1a4a194b563a982b372b172a152b432a2b143919271a251b3214210b1a57285a194978372837183b563b26342539362916281526532b132813261325132927175212130)) = box12112_20_gram660_run0 := by decide +kernel

private def box12112_20_gram660_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram660_run0.bind (run row12112Orientation.signs 3 0x51bab1a4a194))).map Grid.toRows)
private def box12112_20_gram660_run32 : Option (Grid 12) := box12112_20_gram660_run32Rows.map Grid.ofRows
private theorem box12112_20_gram660_run32_eq : (box12112_20_gram660_run0.bind (run row12112Orientation.signs 3 0x51bab1a4a194)) = box12112_20_gram660_run32 := by decide +kernel

private theorem box12112_20_gram660_run : box12112_20_gram658_right.bind (run row12112Orientation.signs 35 0x51bab1a4a194b563a982b372b172a152b432a2b143919271a251b3214210b1a57285a194978372837183b563b26342539362916281526532b132813261325132927175212130) = box12112_20_gram660_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0x51bab1a4a194b563a982b372b172a152b432a2b143919271a251b3214210b1a57285a194978372837183b563b26342539362916281526532b132813261325132927175212130 box12112_20_gram660_run0_eq (box12112_20_gram660_run32_eq)

def box12112_20_gram660 : Tree 12 := .close 35 0x51bab1a4a194b563a982b372b172a152b432a2b143919271a251b3214210b1a57285a194978372837183b563b26342539362916281526532b132813261325132927175212130
private theorem box12112_20_gram660_checked : box12112_20_gram660.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram658_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram660_run (by decide +kernel)

def box12112_20_gram658 : Tree 12 := .split 20 0xb263b372b263b372b263b372b2634031b37243917285b263b3729362927175217285718381528132 2 3 (71112562310367) box12112_20_gram659 box12112_20_gram660
private theorem box12112_20_gram658_checked : box12112_20_gram658.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram656_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram658_run box12112_20_gram658_left_eq box12112_20_gram658_right_eq box12112_20_gram659_checked box12112_20_gram660_checked

def box12112_20_gram656 : Tree 12 := .split 16 0xb263b372b263b372b263b372b263b372b263b372b263b372b263916265326132 2 8 (-127490167093845) box12112_20_gram657 box12112_20_gram658
private theorem box12112_20_gram656_checked : box12112_20_gram656.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram650_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram656_run box12112_20_gram656_left_eq box12112_20_gram656_right_eq box12112_20_gram657_checked box12112_20_gram658_checked

def box12112_20_gram650 : Tree 12 := .split 10 0x7285752172859271752172834253b16251322130 3 6 (53227133008841) box12112_20_gram651 box12112_20_gram656
private theorem box12112_20_gram650_checked : box12112_20_gram650.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram638_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram650_run box12112_20_gram650_left_eq box12112_20_gram650_right_eq box12112_20_gram651_checked box12112_20_gram656_checked

def box12112_20_gram638 : Tree 12 := .split 2 0x91727285 2 3 (64440156103779) box12112_20_gram639 box12112_20_gram650
private theorem box12112_20_gram638_checked : box12112_20_gram638.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram632_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram638_run box12112_20_gram638_left_eq box12112_20_gram638_right_eq box12112_20_gram639_checked box12112_20_gram650_checked

def box12112_20_gram632 : Tree 12 := .split 2 0x75637683 2 8 (-138943994674911) box12112_20_gram633 box12112_20_gram638
theorem box12112_20_gram632_checked : box12112_20_gram632.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram606_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram632_run box12112_20_gram632_left_eq box12112_20_gram632_right_eq box12112_20_gram633_checked box12112_20_gram638_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
