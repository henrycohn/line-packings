module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box18.Bounds

/-! # Gram checks for row 12112 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_18_gram594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram593_left.bind (run row12112Orientation.signs 2 0x65828652))).map Grid.toRows)
private def box12112_18_gram594_run0 : Option (Grid 12) := box12112_18_gram594_run0Rows.map Grid.ofRows
private theorem box12112_18_gram594_run0_eq : (box12112_18_gram593_left.bind (run row12112Orientation.signs 2 0x65828652)) = box12112_18_gram594_run0 := by decide +kernel

private theorem box12112_18_gram594_run : box12112_18_gram593_left.bind (run row12112Orientation.signs 2 0x65828652) = box12112_18_gram594_run0 :=
  box12112_18_gram594_run0_eq

private def box12112_18_gram594_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram594_run0 0 0 2 3 (47626772998085) false).map Grid.toRows)
private def box12112_18_gram594_left : Option (Grid 12) := box12112_18_gram594_leftRows.map Grid.ofRows
private theorem box12112_18_gram594_left_eq : splitChild? row12112Orientation.signs box12112_18_gram594_run0 0 0 2 3 (47626772998085) false = box12112_18_gram594_left := by decide +kernel

private def box12112_18_gram594_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram594_run0 0 0 2 3 (47626772998085) true).map Grid.toRows)
private def box12112_18_gram594_right : Option (Grid 12) := box12112_18_gram594_rightRows.map Grid.ofRows
private theorem box12112_18_gram594_right_eq : splitChild? row12112Orientation.signs box12112_18_gram594_run0 0 0 2 3 (47626772998085) true = box12112_18_gram594_right := by decide +kernel

private def box12112_18_gram595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram594_left.bind (run row12112Orientation.signs 2 0x72832130))).map Grid.toRows)
private def box12112_18_gram595_run0 : Option (Grid 12) := box12112_18_gram595_run0Rows.map Grid.ofRows
private theorem box12112_18_gram595_run0_eq : (box12112_18_gram594_left.bind (run row12112Orientation.signs 2 0x72832130)) = box12112_18_gram595_run0 := by decide +kernel

private theorem box12112_18_gram595_run : box12112_18_gram594_left.bind (run row12112Orientation.signs 2 0x72832130) = box12112_18_gram595_run0 :=
  box12112_18_gram595_run0_eq

private def box12112_18_gram595_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram595_run0 0 0 3 6 (88208937866328) false).map Grid.toRows)
private def box12112_18_gram595_left : Option (Grid 12) := box12112_18_gram595_leftRows.map Grid.ofRows
private theorem box12112_18_gram595_left_eq : splitChild? row12112Orientation.signs box12112_18_gram595_run0 0 0 3 6 (88208937866328) false = box12112_18_gram595_left := by decide +kernel

private def box12112_18_gram595_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram595_run0 0 0 3 6 (88208937866328) true).map Grid.toRows)
private def box12112_18_gram595_right : Option (Grid 12) := box12112_18_gram595_rightRows.map Grid.ofRows
private theorem box12112_18_gram595_right_eq : splitChild? row12112Orientation.signs box12112_18_gram595_run0 0 0 3 6 (88208937866328) true = box12112_18_gram595_right := by decide +kernel

private def box12112_18_gram596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram595_left.bind (run row12112Orientation.signs 7 0x7683b173b2635163516265326132))).map Grid.toRows)
private def box12112_18_gram596_run0 : Option (Grid 12) := box12112_18_gram596_run0Rows.map Grid.ofRows
private theorem box12112_18_gram596_run0_eq : (box12112_18_gram595_left.bind (run row12112Orientation.signs 7 0x7683b173b2635163516265326132)) = box12112_18_gram596_run0 := by decide +kernel

private theorem box12112_18_gram596_run : box12112_18_gram595_left.bind (run row12112Orientation.signs 7 0x7683b173b2635163516265326132) = box12112_18_gram596_run0 :=
  box12112_18_gram596_run0_eq

private def box12112_18_gram596_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram596_run0 0 0 2 8 (-184300009580317) false).map Grid.toRows)
private def box12112_18_gram596_left : Option (Grid 12) := box12112_18_gram596_leftRows.map Grid.ofRows
private theorem box12112_18_gram596_left_eq : splitChild? row12112Orientation.signs box12112_18_gram596_run0 0 0 2 8 (-184300009580317) false = box12112_18_gram596_left := by decide +kernel

private def box12112_18_gram596_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram596_run0 0 0 2 8 (-184300009580317) true).map Grid.toRows)
private def box12112_18_gram596_right : Option (Grid 12) := box12112_18_gram596_rightRows.map Grid.ofRows
private theorem box12112_18_gram596_right_eq : splitChild? row12112Orientation.signs box12112_18_gram596_run0 0 0 2 8 (-184300009580317) true = box12112_18_gram596_right := by decide +kernel

private def box12112_18_gram597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram596_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_18_gram597_run0 : Option (Grid 12) := box12112_18_gram597_run0Rows.map Grid.ofRows
private theorem box12112_18_gram597_run0_eq : (box12112_18_gram596_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_18_gram597_run0 := by decide +kernel

private theorem box12112_18_gram597_run : box12112_18_gram596_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_18_gram597_run0 :=
  box12112_18_gram597_run0_eq

def box12112_18_gram597 : Tree 12 := .close 1 0x8120
private theorem box12112_18_gram597_checked : box12112_18_gram597.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram596_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram597_run (by decide +kernel)

private def box12112_18_gram598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram596_right.bind (run row12112Orientation.signs 32 0x72857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b37272857563b26376b2b372b263b372b36272857563b26376b2b37272857563b26376b2b372b362b263b37272857563b263b387b873b362))).map Grid.toRows)
private def box12112_18_gram598_run0 : Option (Grid 12) := box12112_18_gram598_run0Rows.map Grid.ofRows
private theorem box12112_18_gram598_run0_eq : (box12112_18_gram596_right.bind (run row12112Orientation.signs 32 0x72857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b37272857563b26376b2b372b263b372b36272857563b26376b2b37272857563b26376b2b372b362b263b37272857563b263b387b873b362)) = box12112_18_gram598_run0 := by decide +kernel

private def box12112_18_gram598_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram598_run0.bind (run row12112Orientation.signs 12 0x72857563b26376b2b372b36272857563b26376b2b372b362))).map Grid.toRows)
private def box12112_18_gram598_run32 : Option (Grid 12) := box12112_18_gram598_run32Rows.map Grid.ofRows
private theorem box12112_18_gram598_run32_eq : (box12112_18_gram598_run0.bind (run row12112Orientation.signs 12 0x72857563b26376b2b372b36272857563b26376b2b372b362)) = box12112_18_gram598_run32 := by decide +kernel

private theorem box12112_18_gram598_run : box12112_18_gram596_right.bind (run row12112Orientation.signs 44 0x72857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b37272857563b26376b2b372b263b372b36272857563b26376b2b37272857563b26376b2b372b362b263b37272857563b263b387b873b362) = box12112_18_gram598_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0x72857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b37272857563b26376b2b372b263b372b36272857563b26376b2b37272857563b26376b2b372b362b263b37272857563b263b387b873b362 box12112_18_gram598_run0_eq (box12112_18_gram598_run32_eq)

private def box12112_18_gram598_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram598_run32 0 0 2 3 (35472089929999) false).map Grid.toRows)
private def box12112_18_gram598_left : Option (Grid 12) := box12112_18_gram598_leftRows.map Grid.ofRows
private theorem box12112_18_gram598_left_eq : splitChild? row12112Orientation.signs box12112_18_gram598_run32 0 0 2 3 (35472089929999) false = box12112_18_gram598_left := by decide +kernel

private def box12112_18_gram598_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram598_run32 0 0 2 3 (35472089929999) true).map Grid.toRows)
private def box12112_18_gram598_right : Option (Grid 12) := box12112_18_gram598_rightRows.map Grid.ofRows
private theorem box12112_18_gram598_right_eq : splitChild? row12112Orientation.signs box12112_18_gram598_run32 0 0 2 3 (35472089929999) true = box12112_18_gram598_right := by decide +kernel

private def box12112_18_gram599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram598_left.bind (run row12112Orientation.signs 32 0x51baa165a6b3b5a3a653a352b532b132a1325132a321a3b853b8a2b8a8b5b583b873b372b362a132a3b5a2857285b5327532a3b853b8a2b8a3b7a8b572b3b873b563b263b372b362a7b8a8b57285b873b563b263b372b362753265322130))).map Grid.toRows)
private def box12112_18_gram599_run0 : Option (Grid 12) := box12112_18_gram599_run0Rows.map Grid.ofRows
private theorem box12112_18_gram599_run0_eq : (box12112_18_gram598_left.bind (run row12112Orientation.signs 32 0x51baa165a6b3b5a3a653a352b532b132a1325132a321a3b853b8a2b8a8b5b583b873b372b362a132a3b5a2857285b5327532a3b853b8a2b8a3b7a8b572b3b873b563b263b372b362a7b8a8b57285b873b563b263b372b362753265322130)) = box12112_18_gram599_run0 := by decide +kernel

private def box12112_18_gram599_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram599_run0.bind (run row12112Orientation.signs 15 0x51baa165a6b3b5a3a653a352b532b132a1325132a321a3b853b8a2b8a8b5))).map Grid.toRows)
private def box12112_18_gram599_run32 : Option (Grid 12) := box12112_18_gram599_run32Rows.map Grid.ofRows
private theorem box12112_18_gram599_run32_eq : (box12112_18_gram599_run0.bind (run row12112Orientation.signs 15 0x51baa165a6b3b5a3a653a352b532b132a1325132a321a3b853b8a2b8a8b5)) = box12112_18_gram599_run32 := by decide +kernel

private theorem box12112_18_gram599_run : box12112_18_gram598_left.bind (run row12112Orientation.signs 47 0x51baa165a6b3b5a3a653a352b532b132a1325132a321a3b853b8a2b8a8b5b583b873b372b362a132a3b5a2857285b5327532a3b853b8a2b8a3b7a8b572b3b873b563b263b372b362a7b8a8b57285b873b563b263b372b362753265322130) = box12112_18_gram599_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0x51baa165a6b3b5a3a653a352b532b132a1325132a321a3b853b8a2b8a8b5b583b873b372b362a132a3b5a2857285b5327532a3b853b8a2b8a3b7a8b572b3b873b563b263b372b362a7b8a8b57285b873b563b263b372b362753265322130 box12112_18_gram599_run0_eq (box12112_18_gram599_run32_eq)

def box12112_18_gram599 : Tree 12 := .close 47 0x51baa165a6b3b5a3a653a352b532b132a1325132a321a3b853b8a2b8a8b5b583b873b372b362a132a3b5a2857285b5327532a3b853b8a2b8a3b7a8b572b3b873b563b263b372b362a7b8a8b57285b873b563b263b372b362753265322130
private theorem box12112_18_gram599_checked : box12112_18_gram599.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram598_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram599_run (by decide +kernel)

private def box12112_18_gram600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram598_right.bind (run row12112Orientation.signs 32 0x51bab1a5a194b5635382b3729172a1525132a2b1b321b1a5a2857285a1948273b563b2635382b372a1729172b3627532b1329271a721a8b5a28572858273b563b263b3729172b362753265325132a8b57285758372837183b873b563b26353828152813251322130))).map Grid.toRows)
private def box12112_18_gram600_run0 : Option (Grid 12) := box12112_18_gram600_run0Rows.map Grid.ofRows
private theorem box12112_18_gram600_run0_eq : (box12112_18_gram598_right.bind (run row12112Orientation.signs 32 0x51bab1a5a194b5635382b3729172a1525132a2b1b321b1a5a2857285a1948273b563b2635382b372a1729172b3627532b1329271a721a8b5a28572858273b563b263b3729172b362753265325132a8b57285758372837183b873b563b26353828152813251322130)) = box12112_18_gram600_run0 := by decide +kernel

private def box12112_18_gram600_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram600_run0.bind (run row12112Orientation.signs 20 0x51bab1a5a194b5635382b3729172a1525132a2b1b321b1a5a2857285a1948273b563b2635382b372))).map Grid.toRows)
private def box12112_18_gram600_run32 : Option (Grid 12) := box12112_18_gram600_run32Rows.map Grid.ofRows
private theorem box12112_18_gram600_run32_eq : (box12112_18_gram600_run0.bind (run row12112Orientation.signs 20 0x51bab1a5a194b5635382b3729172a1525132a2b1b321b1a5a2857285a1948273b563b2635382b372)) = box12112_18_gram600_run32 := by decide +kernel

private theorem box12112_18_gram600_run : box12112_18_gram598_right.bind (run row12112Orientation.signs 52 0x51bab1a5a194b5635382b3729172a1525132a2b1b321b1a5a2857285a1948273b563b2635382b372a1729172b3627532b1329271a721a8b5a28572858273b563b263b3729172b362753265325132a8b57285758372837183b873b563b26353828152813251322130) = box12112_18_gram600_run32 :=
  run_from_eq row12112Orientation.signs 32 20 0x51bab1a5a194b5635382b3729172a1525132a2b1b321b1a5a2857285a1948273b563b2635382b372a1729172b3627532b1329271a721a8b5a28572858273b563b263b3729172b362753265325132a8b57285758372837183b873b563b26353828152813251322130 box12112_18_gram600_run0_eq (box12112_18_gram600_run32_eq)

def box12112_18_gram600 : Tree 12 := .close 52 0x51bab1a5a194b5635382b3729172a1525132a2b1b321b1a5a2857285a1948273b563b2635382b372a1729172b3627532b1329271a721a8b5a28572858273b563b263b3729172b362753265325132a8b57285758372837183b873b563b26353828152813251322130
private theorem box12112_18_gram600_checked : box12112_18_gram600.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram598_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram600_run (by decide +kernel)

def box12112_18_gram598 : Tree 12 := .split 44 0x72857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b37272857563b26376b2b372b263b372b36272857563b26376b2b37272857563b26376b2b372b362b263b37272857563b263b387b873b362 2 3 (35472089929999) box12112_18_gram599 box12112_18_gram600
private theorem box12112_18_gram598_checked : box12112_18_gram598.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram596_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram598_run box12112_18_gram598_left_eq box12112_18_gram598_right_eq box12112_18_gram599_checked box12112_18_gram600_checked

def box12112_18_gram596 : Tree 12 := .split 7 0x7683b173b2635163516265326132 2 8 (-184300009580317) box12112_18_gram597 box12112_18_gram598
private theorem box12112_18_gram596_checked : box12112_18_gram596.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram595_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram596_run box12112_18_gram596_left_eq box12112_18_gram596_right_eq box12112_18_gram597_checked box12112_18_gram598_checked

private def box12112_18_gram601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram595_right.bind (run row12112Orientation.signs 32 0xa7b853b8b38776b3b873b563b263b3626532b387b873b263b36253b8b387b873b563b263b387b873b3626532b387b873b263b362b387b873b263b362b387b873b263b362b387a285b873b263b362b173b263))).map Grid.toRows)
private def box12112_18_gram601_run0 : Option (Grid 12) := box12112_18_gram601_run0Rows.map Grid.ofRows
private theorem box12112_18_gram601_run0_eq : (box12112_18_gram595_right.bind (run row12112Orientation.signs 32 0xa7b853b8b38776b3b873b563b263b3626532b387b873b263b36253b8b387b873b563b263b387b873b3626532b387b873b263b362b387b873b263b362b387b873b263b362b387a285b873b263b362b173b263)) = box12112_18_gram601_run0 := by decide +kernel

private def box12112_18_gram601_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram601_run0.bind (run row12112Orientation.signs 9 0xa7b853b8b38776b3b873b563b263b3626532))).map Grid.toRows)
private def box12112_18_gram601_run32 : Option (Grid 12) := box12112_18_gram601_run32Rows.map Grid.ofRows
private theorem box12112_18_gram601_run32_eq : (box12112_18_gram601_run0.bind (run row12112Orientation.signs 9 0xa7b853b8b38776b3b873b563b263b3626532)) = box12112_18_gram601_run32 := by decide +kernel

private theorem box12112_18_gram601_run : box12112_18_gram595_right.bind (run row12112Orientation.signs 41 0xa7b853b8b38776b3b873b563b263b3626532b387b873b263b36253b8b387b873b563b263b387b873b3626532b387b873b263b362b387b873b263b362b387b873b263b362b387a285b873b263b362b173b263) = box12112_18_gram601_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0xa7b853b8b38776b3b873b563b263b3626532b387b873b263b36253b8b387b873b563b263b387b873b3626532b387b873b263b362b387b873b263b362b387b873b263b362b387a285b873b263b362b173b263 box12112_18_gram601_run0_eq (box12112_18_gram601_run32_eq)

private def box12112_18_gram601_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram601_run32 0 0 2 8 (-184300009580317) false).map Grid.toRows)
private def box12112_18_gram601_left : Option (Grid 12) := box12112_18_gram601_leftRows.map Grid.ofRows
private theorem box12112_18_gram601_left_eq : splitChild? row12112Orientation.signs box12112_18_gram601_run32 0 0 2 8 (-184300009580317) false = box12112_18_gram601_left := by decide +kernel

private def box12112_18_gram601_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram601_run32 0 0 2 8 (-184300009580317) true).map Grid.toRows)
private def box12112_18_gram601_right : Option (Grid 12) := box12112_18_gram601_rightRows.map Grid.ofRows
private theorem box12112_18_gram601_right_eq : splitChild? row12112Orientation.signs box12112_18_gram601_run32 0 0 2 8 (-184300009580317) true = box12112_18_gram601_right := by decide +kernel

private def box12112_18_gram602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram601_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_18_gram602_run0 : Option (Grid 12) := box12112_18_gram602_run0Rows.map Grid.ofRows
private theorem box12112_18_gram602_run0_eq : (box12112_18_gram601_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_18_gram602_run0 := by decide +kernel

private theorem box12112_18_gram602_run : box12112_18_gram601_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_18_gram602_run0 :=
  box12112_18_gram602_run0_eq

def box12112_18_gram602 : Tree 12 := .close 1 0x8120
private theorem box12112_18_gram602_checked : box12112_18_gram602.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram601_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram602_run (by decide +kernel)

private def box12112_18_gram603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram601_right.bind (run row12112Orientation.signs 32 0x32b6b2a5a2b3b5a3b263a253a3b2b372b362b532a321213053b8a2b832b67285a865a165b8737563b263a25376b2b372b362653261325132a3212130a6b853b832b6a8b5728572b3b583b8737563b26351638653a25376b251b2b372b362a632b5326532b132a13261322130a3b853b8a2b832b6a8b5a3b5728572b3b583b873b5637563b263a253b372b362a3b853b8a3b7a8b5728576b3b583b873b5637563b263b3626532))).map Grid.toRows)
private def box12112_18_gram603_run0 : Option (Grid 12) := box12112_18_gram603_run0Rows.map Grid.ofRows
private theorem box12112_18_gram603_run0_eq : (box12112_18_gram601_right.bind (run row12112Orientation.signs 32 0x32b6b2a5a2b3b5a3b263a253a3b2b372b362b532a321213053b8a2b832b67285a865a165b8737563b263a25376b2b372b362653261325132a3212130a6b853b832b6a8b5728572b3b583b8737563b26351638653a25376b251b2b372b362a632b5326532b132a13261322130a3b853b8a2b832b6a8b5a3b5728572b3b583b873b5637563b263a253b372b362a3b853b8a3b7a8b5728576b3b583b873b5637563b263b3626532)) = box12112_18_gram603_run0 := by decide +kernel

private def box12112_18_gram603_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram603_run0.bind (run row12112Orientation.signs 32 0x32b6b2a5a2b3b5a3b263a253a3b2b372b362b532a321213053b8a2b832b67285a865a165b8737563b263a25376b2b372b362653261325132a3212130a6b853b832b6a8b5728572b3b583b8737563b26351638653a25376b251b2b372b362a632b5326532b132))).map Grid.toRows)
private def box12112_18_gram603_run32 : Option (Grid 12) := box12112_18_gram603_run32Rows.map Grid.ofRows
private theorem box12112_18_gram603_run32_eq : (box12112_18_gram603_run0.bind (run row12112Orientation.signs 32 0x32b6b2a5a2b3b5a3b263a253a3b2b372b362b532a321213053b8a2b832b67285a865a165b8737563b263a25376b2b372b362653261325132a3212130a6b853b832b6a8b5728572b3b583b8737563b26351638653a25376b251b2b372b362a632b5326532b132)) = box12112_18_gram603_run32 := by decide +kernel

private def box12112_18_gram603_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram603_run32.bind (run row12112Orientation.signs 19 0x32b6b2a5a2b3b5a3b263a253a3b2b372b362b532a321213053b8a2b832b67285a865a165b873))).map Grid.toRows)
private def box12112_18_gram603_run64 : Option (Grid 12) := box12112_18_gram603_run64Rows.map Grid.ofRows
private theorem box12112_18_gram603_run64_eq : (box12112_18_gram603_run32.bind (run row12112Orientation.signs 19 0x32b6b2a5a2b3b5a3b263a253a3b2b372b362b532a321213053b8a2b832b67285a865a165b873)) = box12112_18_gram603_run64 := by decide +kernel

private theorem box12112_18_gram603_run : box12112_18_gram601_right.bind (run row12112Orientation.signs 83 0x32b6b2a5a2b3b5a3b263a253a3b2b372b362b532a321213053b8a2b832b67285a865a165b8737563b263a25376b2b372b362653261325132a3212130a6b853b832b6a8b5728572b3b583b8737563b26351638653a25376b251b2b372b362a632b5326532b132a13261322130a3b853b8a2b832b6a8b5a3b5728572b3b583b873b5637563b263a253b372b362a3b853b8a3b7a8b5728576b3b583b873b5637563b263b3626532) = box12112_18_gram603_run64 :=
  run_from_eq row12112Orientation.signs 32 51 0x32b6b2a5a2b3b5a3b263a253a3b2b372b362b532a321213053b8a2b832b67285a865a165b8737563b263a25376b2b372b362653261325132a3212130a6b853b832b6a8b5728572b3b583b8737563b26351638653a25376b251b2b372b362a632b5326532b132a13261322130a3b853b8a2b832b6a8b5a3b5728572b3b583b873b5637563b263a253b372b362a3b853b8a3b7a8b5728576b3b583b873b5637563b263b3626532 box12112_18_gram603_run0_eq (run_from_eq row12112Orientation.signs 32 19 0x32b6b2a5a2b3b5a3b263a253a3b2b372b362b532a321213053b8a2b832b67285a865a165b8737563b263a25376b2b372b362653261325132a3212130a6b853b832b6a8b5728572b3b583b8737563b26351638653a25376b251b2b372b362a632b5326532b132 box12112_18_gram603_run32_eq (box12112_18_gram603_run64_eq))

def box12112_18_gram603 : Tree 12 := .close 83 0x32b6b2a5a2b3b5a3b263a253a3b2b372b362b532a321213053b8a2b832b67285a865a165b8737563b263a25376b2b372b362653261325132a3212130a6b853b832b6a8b5728572b3b583b8737563b26351638653a25376b251b2b372b362a632b5326532b132a13261322130a3b853b8a2b832b6a8b5a3b5728572b3b583b873b5637563b263a253b372b362a3b853b8a3b7a8b5728576b3b583b873b5637563b263b3626532
private theorem box12112_18_gram603_checked : box12112_18_gram603.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram601_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram603_run (by decide +kernel)

def box12112_18_gram601 : Tree 12 := .split 41 0xa7b853b8b38776b3b873b563b263b3626532b387b873b263b36253b8b387b873b563b263b387b873b3626532b387b873b263b362b387b873b263b362b387b873b263b362b387a285b873b263b362b173b263 2 8 (-184300009580317) box12112_18_gram602 box12112_18_gram603
private theorem box12112_18_gram601_checked : box12112_18_gram601.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram595_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram601_run box12112_18_gram601_left_eq box12112_18_gram601_right_eq box12112_18_gram602_checked box12112_18_gram603_checked

def box12112_18_gram595 : Tree 12 := .split 2 0x72832130 3 6 (88208937866328) box12112_18_gram596 box12112_18_gram601
private theorem box12112_18_gram595_checked : box12112_18_gram595.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram594_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram595_run box12112_18_gram595_left_eq box12112_18_gram595_right_eq box12112_18_gram596_checked box12112_18_gram601_checked

private def box12112_18_gram604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram594_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_18_gram604_run0 : Option (Grid 12) := box12112_18_gram604_run0Rows.map Grid.ofRows
private theorem box12112_18_gram604_run0_eq : (box12112_18_gram594_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_18_gram604_run0 := by decide +kernel

private theorem box12112_18_gram604_run : box12112_18_gram594_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_18_gram604_run0 :=
  box12112_18_gram604_run0_eq

def box12112_18_gram604 : Tree 12 := .close 1 0x8032
private theorem box12112_18_gram604_checked : box12112_18_gram604.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram594_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram604_run (by decide +kernel)

def box12112_18_gram594 : Tree 12 := .split 2 0x65828652 2 3 (47626772998085) box12112_18_gram595 box12112_18_gram604
theorem box12112_18_gram594_checked : box12112_18_gram594.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram593_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram594_run box12112_18_gram594_left_eq box12112_18_gram594_right_eq box12112_18_gram595_checked box12112_18_gram604_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
