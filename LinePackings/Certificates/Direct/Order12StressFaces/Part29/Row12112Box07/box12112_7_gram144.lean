module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box07.Bounds

/-! # Gram checks for row 12112 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_7_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram143_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_7_gram144_run0 : Option (Grid 12) := box12112_7_gram144_run0Rows.map Grid.ofRows
private theorem box12112_7_gram144_run0_eq : (box12112_7_gram143_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_7_gram144_run0 := by decide +kernel

private theorem box12112_7_gram144_run : box12112_7_gram143_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_7_gram144_run0 :=
  box12112_7_gram144_run0_eq

private def box12112_7_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram144_run0 0 0 3 6 (-11866337580396) false).map Grid.toRows)
private def box12112_7_gram144_left : Option (Grid 12) := box12112_7_gram144_leftRows.map Grid.ofRows
private theorem box12112_7_gram144_left_eq : splitChild? row12112Orientation.signs box12112_7_gram144_run0 0 0 3 6 (-11866337580396) false = box12112_7_gram144_left := by decide +kernel

private def box12112_7_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram144_run0 0 0 3 6 (-11866337580396) true).map Grid.toRows)
private def box12112_7_gram144_right : Option (Grid 12) := box12112_7_gram144_rightRows.map Grid.ofRows
private theorem box12112_7_gram144_right_eq : splitChild? row12112Orientation.signs box12112_7_gram144_run0 0 0 3 6 (-11866337580396) true = box12112_7_gram144_right := by decide +kernel

private def box12112_7_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram144_left.bind (run row12112Orientation.signs 3 0xb26365326132))).map Grid.toRows)
private def box12112_7_gram145_run0 : Option (Grid 12) := box12112_7_gram145_run0Rows.map Grid.ofRows
private theorem box12112_7_gram145_run0_eq : (box12112_7_gram144_left.bind (run row12112Orientation.signs 3 0xb26365326132)) = box12112_7_gram145_run0 := by decide +kernel

private theorem box12112_7_gram145_run : box12112_7_gram144_left.bind (run row12112Orientation.signs 3 0xb26365326132) = box12112_7_gram145_run0 :=
  box12112_7_gram145_run0_eq

private def box12112_7_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram145_run0 0 0 2 8 (-134803401766389) false).map Grid.toRows)
private def box12112_7_gram145_left : Option (Grid 12) := box12112_7_gram145_leftRows.map Grid.ofRows
private theorem box12112_7_gram145_left_eq : splitChild? row12112Orientation.signs box12112_7_gram145_run0 0 0 2 8 (-134803401766389) false = box12112_7_gram145_left := by decide +kernel

private def box12112_7_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram145_run0 0 0 2 8 (-134803401766389) true).map Grid.toRows)
private def box12112_7_gram145_right : Option (Grid 12) := box12112_7_gram145_rightRows.map Grid.ofRows
private theorem box12112_7_gram145_right_eq : splitChild? row12112Orientation.signs box12112_7_gram145_run0 0 0 2 8 (-134803401766389) true = box12112_7_gram145_right := by decide +kernel

private theorem box12112_7_gram146_run : box12112_7_gram145_left.bind (run row12112Orientation.signs 0 0x0) = box12112_7_gram145_left :=
  run_from_zero row12112Orientation.signs 0 box12112_7_gram145_left

private def box12112_7_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram145_left 0 0 2 3 (32405250666184) false).map Grid.toRows)
private def box12112_7_gram146_left : Option (Grid 12) := box12112_7_gram146_leftRows.map Grid.ofRows
private theorem box12112_7_gram146_left_eq : splitChild? row12112Orientation.signs box12112_7_gram145_left 0 0 2 3 (32405250666184) false = box12112_7_gram146_left := by decide +kernel

private def box12112_7_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram145_left 0 0 2 3 (32405250666184) true).map Grid.toRows)
private def box12112_7_gram146_right : Option (Grid 12) := box12112_7_gram146_rightRows.map Grid.ofRows
private theorem box12112_7_gram146_right_eq : splitChild? row12112Orientation.signs box12112_7_gram145_left 0 0 2 3 (32405250666184) true = box12112_7_gram146_right := by decide +kernel

private def box12112_7_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram146_left.bind (run row12112Orientation.signs 26 0x76b3b372b263b372b263b372b263b372b263b372b263b372b276b165768372837263863251324210768351635162865265322130))).map Grid.toRows)
private def box12112_7_gram147_run0 : Option (Grid 12) := box12112_7_gram147_run0Rows.map Grid.ofRows
private theorem box12112_7_gram147_run0_eq : (box12112_7_gram146_left.bind (run row12112Orientation.signs 26 0x76b3b372b263b372b263b372b263b372b263b372b263b372b276b165768372837263863251324210768351635162865265322130)) = box12112_7_gram147_run0 := by decide +kernel

private theorem box12112_7_gram147_run : box12112_7_gram146_left.bind (run row12112Orientation.signs 26 0x76b3b372b263b372b263b372b263b372b263b372b263b372b276b165768372837263863251324210768351635162865265322130) = box12112_7_gram147_run0 :=
  box12112_7_gram147_run0_eq

private def box12112_7_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram147_run0 0 0 3 6 (-23929224488543) false).map Grid.toRows)
private def box12112_7_gram147_left : Option (Grid 12) := box12112_7_gram147_leftRows.map Grid.ofRows
private theorem box12112_7_gram147_left_eq : splitChild? row12112Orientation.signs box12112_7_gram147_run0 0 0 3 6 (-23929224488543) false = box12112_7_gram147_left := by decide +kernel

private def box12112_7_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram147_run0 0 0 3 6 (-23929224488543) true).map Grid.toRows)
private def box12112_7_gram147_right : Option (Grid 12) := box12112_7_gram147_rightRows.map Grid.ofRows
private theorem box12112_7_gram147_right_eq : splitChild? row12112Orientation.signs box12112_7_gram147_run0 0 0 3 6 (-23929224488543) true = box12112_7_gram147_right := by decide +kernel

private def box12112_7_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram147_left.bind (run row12112Orientation.signs 3 0x726376b36132))).map Grid.toRows)
private def box12112_7_gram148_run0 : Option (Grid 12) := box12112_7_gram148_run0Rows.map Grid.ofRows
private theorem box12112_7_gram148_run0_eq : (box12112_7_gram147_left.bind (run row12112Orientation.signs 3 0x726376b36132)) = box12112_7_gram148_run0 := by decide +kernel

private theorem box12112_7_gram148_run : box12112_7_gram147_left.bind (run row12112Orientation.signs 3 0x726376b36132) = box12112_7_gram148_run0 :=
  box12112_7_gram148_run0_eq

private def box12112_7_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram148_run0 0 0 2 8 (-146547105933032) false).map Grid.toRows)
private def box12112_7_gram148_left : Option (Grid 12) := box12112_7_gram148_leftRows.map Grid.ofRows
private theorem box12112_7_gram148_left_eq : splitChild? row12112Orientation.signs box12112_7_gram148_run0 0 0 2 8 (-146547105933032) false = box12112_7_gram148_left := by decide +kernel

private def box12112_7_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram148_run0 0 0 2 8 (-146547105933032) true).map Grid.toRows)
private def box12112_7_gram148_right : Option (Grid 12) := box12112_7_gram148_rightRows.map Grid.ofRows
private theorem box12112_7_gram148_right_eq : splitChild? row12112Orientation.signs box12112_7_gram148_run0 0 0 2 8 (-146547105933032) true = box12112_7_gram148_right := by decide +kernel

private def box12112_7_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram148_left.bind (run row12112Orientation.signs 32 0xb1a4b432b132a132a34142314310a3b5a385b26343b2b372a1524251405154baa2b8a8b5b832b532b432425154bab873b2635163b3725062b53265325132a2857283b26353825082b372))).map Grid.toRows)
private def box12112_7_gram149_run0 : Option (Grid 12) := box12112_7_gram149_run0Rows.map Grid.ofRows
private theorem box12112_7_gram149_run0_eq : (box12112_7_gram148_left.bind (run row12112Orientation.signs 32 0xb1a4b432b132a132a34142314310a3b5a385b26343b2b372a1524251405154baa2b8a8b5b832b532b432425154bab873b2635163b3725062b53265325132a2857283b26353825082b372)) = box12112_7_gram149_run0 := by decide +kernel

private def box12112_7_gram149_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram149_run0.bind (run row12112Orientation.signs 5 0xb1a4b432b132a132a341))).map Grid.toRows)
private def box12112_7_gram149_run32 : Option (Grid 12) := box12112_7_gram149_run32Rows.map Grid.ofRows
private theorem box12112_7_gram149_run32_eq : (box12112_7_gram149_run0.bind (run row12112Orientation.signs 5 0xb1a4b432b132a132a341)) = box12112_7_gram149_run32 := by decide +kernel

private theorem box12112_7_gram149_run : box12112_7_gram148_left.bind (run row12112Orientation.signs 37 0xb1a4b432b132a132a34142314310a3b5a385b26343b2b372a1524251405154baa2b8a8b5b832b532b432425154bab873b2635163b3725062b53265325132a2857283b26353825082b372) = box12112_7_gram149_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0xb1a4b432b132a132a34142314310a3b5a385b26343b2b372a1524251405154baa2b8a8b5b832b532b432425154bab873b2635163b3725062b53265325132a2857283b26353825082b372 box12112_7_gram149_run0_eq (box12112_7_gram149_run32_eq)

def box12112_7_gram149 : Tree 12 := .close 37 0xb1a4b432b132a132a34142314310a3b5a385b26343b2b372a1524251405154baa2b8a8b5b832b532b432425154bab873b2635163b3725062b53265325132a2857283b26353825082b372
private theorem box12112_7_gram149_checked : box12112_7_gram149.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram148_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram149_run (by decide +kernel)

private def box12112_7_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram148_right.bind (run row12112Orientation.signs 29 0x51baa1b8a187a8b5a7b5b1a5b873b563756381635163b372a15275326532b1325132a2b8b3875386a8b57283b8738673b563b2635163b8328632))).map Grid.toRows)
private def box12112_7_gram150_run0 : Option (Grid 12) := box12112_7_gram150_run0Rows.map Grid.ofRows
private theorem box12112_7_gram150_run0_eq : (box12112_7_gram148_right.bind (run row12112Orientation.signs 29 0x51baa1b8a187a8b5a7b5b1a5b873b563756381635163b372a15275326532b1325132a2b8b3875386a8b57283b8738673b563b2635163b8328632)) = box12112_7_gram150_run0 := by decide +kernel

private theorem box12112_7_gram150_run : box12112_7_gram148_right.bind (run row12112Orientation.signs 29 0x51baa1b8a187a8b5a7b5b1a5b873b563756381635163b372a15275326532b1325132a2b8b3875386a8b57283b8738673b563b2635163b8328632) = box12112_7_gram150_run0 :=
  box12112_7_gram150_run0_eq

def box12112_7_gram150 : Tree 12 := .close 29 0x51baa1b8a187a8b5a7b5b1a5b873b563756381635163b372a15275326532b1325132a2b8b3875386a8b57283b8738673b563b2635163b8328632
private theorem box12112_7_gram150_checked : box12112_7_gram150.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram148_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram150_run (by decide +kernel)

def box12112_7_gram148 : Tree 12 := .split 3 0x726376b36132 2 8 (-146547105933032) box12112_7_gram149 box12112_7_gram150
private theorem box12112_7_gram148_checked : box12112_7_gram148.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram147_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram148_run box12112_7_gram148_left_eq box12112_7_gram148_right_eq box12112_7_gram149_checked box12112_7_gram150_checked

private def box12112_7_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram147_right.bind (run row12112Orientation.signs 32 0xb2a3b263a253b372a3414310a3b5b263726343b2b372a152b532b4324251403154baa2b8a3b6a8b576b3b873b563b263726343b2b372b832b432425154ba76b3b563b26372635163b53265326132))).map Grid.toRows)
private def box12112_7_gram151_run0 : Option (Grid 12) := box12112_7_gram151_run0Rows.map Grid.ofRows
private theorem box12112_7_gram151_run0_eq : (box12112_7_gram147_right.bind (run row12112Orientation.signs 32 0xb2a3b263a253b372a3414310a3b5b263726343b2b372a152b532b4324251403154baa2b8a3b6a8b576b3b873b563b263726343b2b372b832b432425154ba76b3b563b26372635163b53265326132)) = box12112_7_gram151_run0 := by decide +kernel

private def box12112_7_gram151_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram151_run0.bind (run row12112Orientation.signs 7 0xb2a3b263a253b372a3414310a3b5))).map Grid.toRows)
private def box12112_7_gram151_run32 : Option (Grid 12) := box12112_7_gram151_run32Rows.map Grid.ofRows
private theorem box12112_7_gram151_run32_eq : (box12112_7_gram151_run0.bind (run row12112Orientation.signs 7 0xb2a3b263a253b372a3414310a3b5)) = box12112_7_gram151_run32 := by decide +kernel

private theorem box12112_7_gram151_run : box12112_7_gram147_right.bind (run row12112Orientation.signs 39 0xb2a3b263a253b372a3414310a3b5b263726343b2b372a152b532b4324251403154baa2b8a3b6a8b576b3b873b563b263726343b2b372b832b432425154ba76b3b563b26372635163b53265326132) = box12112_7_gram151_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0xb2a3b263a253b372a3414310a3b5b263726343b2b372a152b532b4324251403154baa2b8a3b6a8b576b3b873b563b263726343b2b372b832b432425154ba76b3b563b26372635163b53265326132 box12112_7_gram151_run0_eq (box12112_7_gram151_run32_eq)

def box12112_7_gram151 : Tree 12 := .close 39 0xb2a3b263a253b372a3414310a3b5b263726343b2b372a152b532b4324251403154baa2b8a3b6a8b576b3b873b563b263726343b2b372b832b432425154ba76b3b563b26372635163b53265326132
private theorem box12112_7_gram151_checked : box12112_7_gram151.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram147_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram151_run (by decide +kernel)

def box12112_7_gram147 : Tree 12 := .split 26 0x76b3b372b263b372b263b372b263b372b263b372b263b372b276b165768372837263863251324210768351635162865265322130 3 6 (-23929224488543) box12112_7_gram148 box12112_7_gram151
private theorem box12112_7_gram147_checked : box12112_7_gram147.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram146_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram147_run box12112_7_gram147_left_eq box12112_7_gram147_right_eq box12112_7_gram148_checked box12112_7_gram151_checked

private def box12112_7_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram146_right.bind (run row12112Orientation.signs 16 0x7285753272857532728550327521728372635163506351628652513260322130))).map Grid.toRows)
private def box12112_7_gram152_run0 : Option (Grid 12) := box12112_7_gram152_run0Rows.map Grid.ofRows
private theorem box12112_7_gram152_run0_eq : (box12112_7_gram146_right.bind (run row12112Orientation.signs 16 0x7285753272857532728550327521728372635163506351628652513260322130)) = box12112_7_gram152_run0 := by decide +kernel

private theorem box12112_7_gram152_run : box12112_7_gram146_right.bind (run row12112Orientation.signs 16 0x7285753272857532728550327521728372635163506351628652513260322130) = box12112_7_gram152_run0 :=
  box12112_7_gram152_run0_eq

private def box12112_7_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram152_run0 0 0 3 6 (-23929224488543) false).map Grid.toRows)
private def box12112_7_gram152_left : Option (Grid 12) := box12112_7_gram152_leftRows.map Grid.ofRows
private theorem box12112_7_gram152_left_eq : splitChild? row12112Orientation.signs box12112_7_gram152_run0 0 0 3 6 (-23929224488543) false = box12112_7_gram152_left := by decide +kernel

private def box12112_7_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram152_run0 0 0 3 6 (-23929224488543) true).map Grid.toRows)
private def box12112_7_gram152_right : Option (Grid 12) := box12112_7_gram152_rightRows.map Grid.ofRows
private theorem box12112_7_gram152_right_eq : splitChild? row12112Orientation.signs box12112_7_gram152_run0 0 0 3 6 (-23929224488543) true = box12112_7_gram152_right := by decide +kernel

private def box12112_7_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram152_left.bind (run row12112Orientation.signs 6 0xb16593627532713261329271))).map Grid.toRows)
private def box12112_7_gram153_run0 : Option (Grid 12) := box12112_7_gram153_run0Rows.map Grid.ofRows
private theorem box12112_7_gram153_run0_eq : (box12112_7_gram152_left.bind (run row12112Orientation.signs 6 0xb16593627532713261329271)) = box12112_7_gram153_run0 := by decide +kernel

private theorem box12112_7_gram153_run : box12112_7_gram152_left.bind (run row12112Orientation.signs 6 0xb16593627532713261329271) = box12112_7_gram153_run0 :=
  box12112_7_gram153_run0_eq

private def box12112_7_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram153_run0 0 0 2 8 (-146547105933032) false).map Grid.toRows)
private def box12112_7_gram153_left : Option (Grid 12) := box12112_7_gram153_leftRows.map Grid.ofRows
private theorem box12112_7_gram153_left_eq : splitChild? row12112Orientation.signs box12112_7_gram153_run0 0 0 2 8 (-146547105933032) false = box12112_7_gram153_left := by decide +kernel

private def box12112_7_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram153_run0 0 0 2 8 (-146547105933032) true).map Grid.toRows)
private def box12112_7_gram153_right : Option (Grid 12) := box12112_7_gram153_rightRows.map Grid.ofRows
private theorem box12112_7_gram153_right_eq : splitChild? row12112Orientation.signs box12112_7_gram153_run0 0 0 2 8 (-146547105933032) true = box12112_7_gram153_right := by decide +kernel

private def box12112_7_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram153_left.bind (run row12112Orientation.signs 24 0x619881968692863281329271619882968196928672858193918386929362753271329271928672857283918386328132))).map Grid.toRows)
private def box12112_7_gram154_run0 : Option (Grid 12) := box12112_7_gram154_run0Rows.map Grid.ofRows
private theorem box12112_7_gram154_run0_eq : (box12112_7_gram153_left.bind (run row12112Orientation.signs 24 0x619881968692863281329271619882968196928672858193918386929362753271329271928672857283918386328132)) = box12112_7_gram154_run0 := by decide +kernel

private theorem box12112_7_gram154_run : box12112_7_gram153_left.bind (run row12112Orientation.signs 24 0x619881968692863281329271619882968196928672858193918386929362753271329271928672857283918386328132) = box12112_7_gram154_run0 :=
  box12112_7_gram154_run0_eq

def box12112_7_gram154 : Tree 12 := .close 24 0x619881968692863281329271619882968196928672858193918386929362753271329271928672857283918386328132
private theorem box12112_7_gram154_checked : box12112_7_gram154.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram153_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram154_run (by decide +kernel)

private def box12112_7_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram153_right.bind (run row12112Orientation.signs 23 0xb194b972b172b962713272b1b2719271b1a5a194b563b263b37291726532713251329286b2767683728353828632))).map Grid.toRows)
private def box12112_7_gram155_run0 : Option (Grid 12) := box12112_7_gram155_run0Rows.map Grid.ofRows
private theorem box12112_7_gram155_run0_eq : (box12112_7_gram153_right.bind (run row12112Orientation.signs 23 0xb194b972b172b962713272b1b2719271b1a5a194b563b263b37291726532713251329286b2767683728353828632)) = box12112_7_gram155_run0 := by decide +kernel

private theorem box12112_7_gram155_run : box12112_7_gram153_right.bind (run row12112Orientation.signs 23 0xb194b972b172b962713272b1b2719271b1a5a194b563b263b37291726532713251329286b2767683728353828632) = box12112_7_gram155_run0 :=
  box12112_7_gram155_run0_eq

def box12112_7_gram155 : Tree 12 := .close 23 0xb194b972b172b962713272b1b2719271b1a5a194b563b263b37291726532713251329286b2767683728353828632
private theorem box12112_7_gram155_checked : box12112_7_gram155.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram153_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram155_run (by decide +kernel)

def box12112_7_gram153 : Tree 12 := .split 6 0xb16593627532713261329271 2 8 (-146547105933032) box12112_7_gram154 box12112_7_gram155
private theorem box12112_7_gram153_checked : box12112_7_gram153.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram152_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram153_run box12112_7_gram153_left_eq box12112_7_gram153_right_eq box12112_7_gram154_checked box12112_7_gram155_checked

private def box12112_7_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram152_right.bind (run row12112Orientation.signs 7 0xb165936286526532613260329271))).map Grid.toRows)
private def box12112_7_gram156_run0 : Option (Grid 12) := box12112_7_gram156_run0Rows.map Grid.ofRows
private theorem box12112_7_gram156_run0_eq : (box12112_7_gram152_right.bind (run row12112Orientation.signs 7 0xb165936286526532613260329271)) = box12112_7_gram156_run0 := by decide +kernel

private theorem box12112_7_gram156_run : box12112_7_gram152_right.bind (run row12112Orientation.signs 7 0xb165936286526532613260329271) = box12112_7_gram156_run0 :=
  box12112_7_gram156_run0_eq

private def box12112_7_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram156_run0 0 0 2 8 (-146547105933032) false).map Grid.toRows)
private def box12112_7_gram156_left : Option (Grid 12) := box12112_7_gram156_leftRows.map Grid.ofRows
private theorem box12112_7_gram156_left_eq : splitChild? row12112Orientation.signs box12112_7_gram156_run0 0 0 2 8 (-146547105933032) false = box12112_7_gram156_left := by decide +kernel

private def box12112_7_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram156_run0 0 0 2 8 (-146547105933032) true).map Grid.toRows)
private def box12112_7_gram156_right : Option (Grid 12) := box12112_7_gram156_rightRows.map Grid.ofRows
private theorem box12112_7_gram156_right_eq : splitChild? row12112Orientation.signs box12112_7_gram156_run0 0 0 2 8 (-146547105933032) true = box12112_7_gram156_right := by decide +kernel

private def box12112_7_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram156_left.bind (run row12112Orientation.signs 32 0x61b7b176b1a57683b56365825182b132713272818690619881969086b3767683b263816390718690713270329071728590659183958293627532713270329271907192867285a194728391835082805286328132))).map Grid.toRows)
private def box12112_7_gram157_run0 : Option (Grid 12) := box12112_7_gram157_run0Rows.map Grid.ofRows
private theorem box12112_7_gram157_run0_eq : (box12112_7_gram156_left.bind (run row12112Orientation.signs 32 0x61b7b176b1a57683b56365825182b132713272818690619881969086b3767683b263816390718690713270329071728590659183958293627532713270329271907192867285a194728391835082805286328132)) = box12112_7_gram157_run0 := by decide +kernel

private def box12112_7_gram157_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram157_run0.bind (run row12112Orientation.signs 10 0x61b7b176b1a57683b56365825182b13271327281))).map Grid.toRows)
private def box12112_7_gram157_run32 : Option (Grid 12) := box12112_7_gram157_run32Rows.map Grid.ofRows
private theorem box12112_7_gram157_run32_eq : (box12112_7_gram157_run0.bind (run row12112Orientation.signs 10 0x61b7b176b1a57683b56365825182b13271327281)) = box12112_7_gram157_run32 := by decide +kernel

private theorem box12112_7_gram157_run : box12112_7_gram156_left.bind (run row12112Orientation.signs 42 0x61b7b176b1a57683b56365825182b132713272818690619881969086b3767683b263816390718690713270329071728590659183958293627532713270329271907192867285a194728391835082805286328132) = box12112_7_gram157_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0x61b7b176b1a57683b56365825182b132713272818690619881969086b3767683b263816390718690713270329071728590659183958293627532713270329271907192867285a194728391835082805286328132 box12112_7_gram157_run0_eq (box12112_7_gram157_run32_eq)

def box12112_7_gram157 : Tree 12 := .close 42 0x61b7b176b1a57683b56365825182b132713272818690619881969086b3767683b263816390718690713270329071728590659183958293627532713270329271907192867285a194728391835082805286328132
private theorem box12112_7_gram157_checked : box12112_7_gram157.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram156_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram157_run (by decide +kernel)

private def box12112_7_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram156_right.bind (run row12112Orientation.signs 17 0x21b7b1a5a1949183b563b263b3729362713251329286b27676837283538286328132))).map Grid.toRows)
private def box12112_7_gram158_run0 : Option (Grid 12) := box12112_7_gram158_run0Rows.map Grid.ofRows
private theorem box12112_7_gram158_run0_eq : (box12112_7_gram156_right.bind (run row12112Orientation.signs 17 0x21b7b1a5a1949183b563b263b3729362713251329286b27676837283538286328132)) = box12112_7_gram158_run0 := by decide +kernel

private theorem box12112_7_gram158_run : box12112_7_gram156_right.bind (run row12112Orientation.signs 17 0x21b7b1a5a1949183b563b263b3729362713251329286b27676837283538286328132) = box12112_7_gram158_run0 :=
  box12112_7_gram158_run0_eq

def box12112_7_gram158 : Tree 12 := .close 17 0x21b7b1a5a1949183b563b263b3729362713251329286b27676837283538286328132
private theorem box12112_7_gram158_checked : box12112_7_gram158.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram156_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram158_run (by decide +kernel)

def box12112_7_gram156 : Tree 12 := .split 7 0xb165936286526532613260329271 2 8 (-146547105933032) box12112_7_gram157 box12112_7_gram158
private theorem box12112_7_gram156_checked : box12112_7_gram156.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram152_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram156_run box12112_7_gram156_left_eq box12112_7_gram156_right_eq box12112_7_gram157_checked box12112_7_gram158_checked

def box12112_7_gram152 : Tree 12 := .split 16 0x7285753272857532728550327521728372635163506351628652513260322130 3 6 (-23929224488543) box12112_7_gram153 box12112_7_gram156
private theorem box12112_7_gram152_checked : box12112_7_gram152.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram146_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram152_run box12112_7_gram152_left_eq box12112_7_gram152_right_eq box12112_7_gram153_checked box12112_7_gram156_checked

def box12112_7_gram146 : Tree 12 := .split 0 0x0 2 3 (32405250666184) box12112_7_gram147 box12112_7_gram152
private theorem box12112_7_gram146_checked : box12112_7_gram146.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram145_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram146_run box12112_7_gram146_left_eq box12112_7_gram146_right_eq box12112_7_gram147_checked box12112_7_gram152_checked

private def box12112_7_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram145_right.bind (run row12112Orientation.signs 32 0x816381535132516351b2b532b132b3875386b873b263b8326532b3875386b873b263b8326532b3875386b873b263b832b387b873b263b372b832b263b372b263b372b173b263b372b263b372b276768372837263863276838652))).map Grid.toRows)
private def box12112_7_gram159_run0 : Option (Grid 12) := box12112_7_gram159_run0Rows.map Grid.ofRows
private theorem box12112_7_gram159_run0_eq : (box12112_7_gram145_right.bind (run row12112Orientation.signs 32 0x816381535132516351b2b532b132b3875386b873b263b8326532b3875386b873b263b8326532b3875386b873b263b832b387b873b263b372b832b263b372b263b372b173b263b372b263b372b276768372837263863276838652)) = box12112_7_gram159_run0 := by decide +kernel

private def box12112_7_gram159_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram159_run0.bind (run row12112Orientation.signs 13 0x816381535132516351b2b532b132b3875386b873b263b8326532))).map Grid.toRows)
private def box12112_7_gram159_run32 : Option (Grid 12) := box12112_7_gram159_run32Rows.map Grid.ofRows
private theorem box12112_7_gram159_run32_eq : (box12112_7_gram159_run0.bind (run row12112Orientation.signs 13 0x816381535132516351b2b532b132b3875386b873b263b8326532)) = box12112_7_gram159_run32 := by decide +kernel

private theorem box12112_7_gram159_run : box12112_7_gram145_right.bind (run row12112Orientation.signs 45 0x816381535132516351b2b532b132b3875386b873b263b8326532b3875386b873b263b8326532b3875386b873b263b832b387b873b263b372b832b263b372b263b372b173b263b372b263b372b276768372837263863276838652) = box12112_7_gram159_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0x816381535132516351b2b532b132b3875386b873b263b8326532b3875386b873b263b8326532b3875386b873b263b832b387b873b263b372b832b263b372b263b372b173b263b372b263b372b276768372837263863276838652 box12112_7_gram159_run0_eq (box12112_7_gram159_run32_eq)

private def box12112_7_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram159_run32 0 0 2 3 (32405250666184) false).map Grid.toRows)
private def box12112_7_gram159_left : Option (Grid 12) := box12112_7_gram159_leftRows.map Grid.ofRows
private theorem box12112_7_gram159_left_eq : splitChild? row12112Orientation.signs box12112_7_gram159_run32 0 0 2 3 (32405250666184) false = box12112_7_gram159_left := by decide +kernel

private def box12112_7_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram159_run32 0 0 2 3 (32405250666184) true).map Grid.toRows)
private def box12112_7_gram159_right : Option (Grid 12) := box12112_7_gram159_rightRows.map Grid.ofRows
private theorem box12112_7_gram159_right_eq : splitChild? row12112Orientation.signs box12112_7_gram159_run32 0 0 2 3 (32405250666184) true = box12112_7_gram159_right := by decide +kernel

private def box12112_7_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram159_left.bind (run row12112Orientation.signs 25 0x51baa1b8a187a8b5a7b5b873b5635163b832b53275326532b1325132b38753867283b873b263b83286326532813261322130))).map Grid.toRows)
private def box12112_7_gram160_run0 : Option (Grid 12) := box12112_7_gram160_run0Rows.map Grid.ofRows
private theorem box12112_7_gram160_run0_eq : (box12112_7_gram159_left.bind (run row12112Orientation.signs 25 0x51baa1b8a187a8b5a7b5b873b5635163b832b53275326532b1325132b38753867283b873b263b83286326532813261322130)) = box12112_7_gram160_run0 := by decide +kernel

private theorem box12112_7_gram160_run : box12112_7_gram159_left.bind (run row12112Orientation.signs 25 0x51baa1b8a187a8b5a7b5b873b5635163b832b53275326532b1325132b38753867283b873b263b83286326532813261322130) = box12112_7_gram160_run0 :=
  box12112_7_gram160_run0_eq

def box12112_7_gram160 : Tree 12 := .close 25 0x51baa1b8a187a8b5a7b5b873b5635163b832b53275326532b1325132b38753867283b873b263b83286326532813261322130
private theorem box12112_7_gram160_checked : box12112_7_gram160.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram159_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram160_run (by decide +kernel)

private def box12112_7_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram159_right.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5b873a152b832b5325132a2b1b3875386b1a586b3b873b263a182b532b1325132a2b8b387a8b5b832b5325386a28586b3b873b263b37265327283b263538281322130))).map Grid.toRows)
private def box12112_7_gram161_run0 : Option (Grid 12) := box12112_7_gram161_run0Rows.map Grid.ofRows
private theorem box12112_7_gram161_run0_eq : (box12112_7_gram159_right.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5b873a152b832b5325132a2b1b3875386b1a586b3b873b263a182b532b1325132a2b8b387a8b5b832b5325386a28586b3b873b263b37265327283b263538281322130)) = box12112_7_gram161_run0 := by decide +kernel

private def box12112_7_gram161_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram161_run0.bind (run row12112Orientation.signs 5 0x51baa1b8a8b5b1a5b873))).map Grid.toRows)
private def box12112_7_gram161_run32 : Option (Grid 12) := box12112_7_gram161_run32Rows.map Grid.ofRows
private theorem box12112_7_gram161_run32_eq : (box12112_7_gram161_run0.bind (run row12112Orientation.signs 5 0x51baa1b8a8b5b1a5b873)) = box12112_7_gram161_run32 := by decide +kernel

private theorem box12112_7_gram161_run : box12112_7_gram159_right.bind (run row12112Orientation.signs 37 0x51baa1b8a8b5b1a5b873a152b832b5325132a2b1b3875386b1a586b3b873b263a182b532b1325132a2b8b387a8b5b832b5325386a28586b3b873b263b37265327283b263538281322130) = box12112_7_gram161_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0x51baa1b8a8b5b1a5b873a152b832b5325132a2b1b3875386b1a586b3b873b263a182b532b1325132a2b8b387a8b5b832b5325386a28586b3b873b263b37265327283b263538281322130 box12112_7_gram161_run0_eq (box12112_7_gram161_run32_eq)

def box12112_7_gram161 : Tree 12 := .close 37 0x51baa1b8a8b5b1a5b873a152b832b5325132a2b1b3875386b1a586b3b873b263a182b532b1325132a2b8b387a8b5b832b5325386a28586b3b873b263b37265327283b263538281322130
private theorem box12112_7_gram161_checked : box12112_7_gram161.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram159_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram161_run (by decide +kernel)

def box12112_7_gram159 : Tree 12 := .split 45 0x816381535132516351b2b532b132b3875386b873b263b8326532b3875386b873b263b8326532b3875386b873b263b832b387b873b263b372b832b263b372b263b372b173b263b372b263b372b276768372837263863276838652 2 3 (32405250666184) box12112_7_gram160 box12112_7_gram161
private theorem box12112_7_gram159_checked : box12112_7_gram159.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram145_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram159_run box12112_7_gram159_left_eq box12112_7_gram159_right_eq box12112_7_gram160_checked box12112_7_gram161_checked

def box12112_7_gram145 : Tree 12 := .split 3 0xb26365326132 2 8 (-134803401766389) box12112_7_gram146 box12112_7_gram159
private theorem box12112_7_gram145_checked : box12112_7_gram145.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram144_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram145_run box12112_7_gram145_left_eq box12112_7_gram145_right_eq box12112_7_gram146_checked box12112_7_gram159_checked

private def box12112_7_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram144_right.bind (run row12112Orientation.signs 4 0x5163516265326132))).map Grid.toRows)
private def box12112_7_gram162_run0 : Option (Grid 12) := box12112_7_gram162_run0Rows.map Grid.ofRows
private theorem box12112_7_gram162_run0_eq : (box12112_7_gram144_right.bind (run row12112Orientation.signs 4 0x5163516265326132)) = box12112_7_gram162_run0 := by decide +kernel

private theorem box12112_7_gram162_run : box12112_7_gram144_right.bind (run row12112Orientation.signs 4 0x5163516265326132) = box12112_7_gram162_run0 :=
  box12112_7_gram162_run0_eq

private def box12112_7_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram162_run0 0 0 2 8 (-134803401766389) false).map Grid.toRows)
private def box12112_7_gram162_left : Option (Grid 12) := box12112_7_gram162_leftRows.map Grid.ofRows
private theorem box12112_7_gram162_left_eq : splitChild? row12112Orientation.signs box12112_7_gram162_run0 0 0 2 8 (-134803401766389) false = box12112_7_gram162_left := by decide +kernel

private def box12112_7_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram162_run0 0 0 2 8 (-134803401766389) true).map Grid.toRows)
private def box12112_7_gram162_right : Option (Grid 12) := box12112_7_gram162_rightRows.map Grid.ofRows
private theorem box12112_7_gram162_right_eq : splitChild? row12112Orientation.signs box12112_7_gram162_run0 0 0 2 8 (-134803401766389) true = box12112_7_gram162_right := by decide +kernel

private theorem box12112_7_gram163_run : box12112_7_gram162_left.bind (run row12112Orientation.signs 0 0x0) = box12112_7_gram162_left :=
  run_from_zero row12112Orientation.signs 0 box12112_7_gram162_left

private def box12112_7_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram162_left 0 0 2 3 (32405250666184) false).map Grid.toRows)
private def box12112_7_gram163_left : Option (Grid 12) := box12112_7_gram163_leftRows.map Grid.ofRows
private theorem box12112_7_gram163_left_eq : splitChild? row12112Orientation.signs box12112_7_gram162_left 0 0 2 3 (32405250666184) false = box12112_7_gram163_left := by decide +kernel

private def box12112_7_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram162_left 0 0 2 3 (32405250666184) true).map Grid.toRows)
private def box12112_7_gram163_right : Option (Grid 12) := box12112_7_gram163_rightRows.map Grid.ofRows
private theorem box12112_7_gram163_right_eq : splitChild? row12112Orientation.signs box12112_7_gram162_left 0 0 2 3 (32405250666184) true = box12112_7_gram163_right := by decide +kernel

private def box12112_7_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram163_left.bind (run row12112Orientation.signs 32 0xb2a3b263a253a341431043b2b372a352a1524251403154baa2b8a3b6a8b5b873b563b26343b2b372b432425154bab863b563b263b372b263b37272837263863242107683b263516386526532613251322130))).map Grid.toRows)
private def box12112_7_gram164_run0 : Option (Grid 12) := box12112_7_gram164_run0Rows.map Grid.ofRows
private theorem box12112_7_gram164_run0_eq : (box12112_7_gram163_left.bind (run row12112Orientation.signs 32 0xb2a3b263a253a341431043b2b372a352a1524251403154baa2b8a3b6a8b5b873b563b26343b2b372b432425154bab863b563b263b372b263b37272837263863242107683b263516386526532613251322130)) = box12112_7_gram164_run0 := by decide +kernel

private def box12112_7_gram164_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram164_run0.bind (run row12112Orientation.signs 9 0xb2a3b263a253a341431043b2b372a352a152))).map Grid.toRows)
private def box12112_7_gram164_run32 : Option (Grid 12) := box12112_7_gram164_run32Rows.map Grid.ofRows
private theorem box12112_7_gram164_run32_eq : (box12112_7_gram164_run0.bind (run row12112Orientation.signs 9 0xb2a3b263a253a341431043b2b372a352a152)) = box12112_7_gram164_run32 := by decide +kernel

private theorem box12112_7_gram164_run : box12112_7_gram163_left.bind (run row12112Orientation.signs 41 0xb2a3b263a253a341431043b2b372a352a1524251403154baa2b8a3b6a8b5b873b563b26343b2b372b432425154bab863b563b263b372b263b37272837263863242107683b263516386526532613251322130) = box12112_7_gram164_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0xb2a3b263a253a341431043b2b372a352a1524251403154baa2b8a3b6a8b5b873b563b26343b2b372b432425154bab863b563b263b372b263b37272837263863242107683b263516386526532613251322130 box12112_7_gram164_run0_eq (box12112_7_gram164_run32_eq)

def box12112_7_gram164 : Tree 12 := .close 41 0xb2a3b263a253a341431043b2b372a352a1524251403154baa2b8a3b6a8b5b873b563b26343b2b372b432425154bab863b563b263b372b263b37272837263863242107683b263516386526532613251322130
private theorem box12112_7_gram164_checked : box12112_7_gram164.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram163_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram164_run (by decide +kernel)

private def box12112_7_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram163_right.bind (run row12112Orientation.signs 18 0x728575327285753272857532728575217285752172837263b16286528132613251322130))).map Grid.toRows)
private def box12112_7_gram165_run0 : Option (Grid 12) := box12112_7_gram165_run0Rows.map Grid.ofRows
private theorem box12112_7_gram165_run0_eq : (box12112_7_gram163_right.bind (run row12112Orientation.signs 18 0x728575327285753272857532728575217285752172837263b16286528132613251322130)) = box12112_7_gram165_run0 := by decide +kernel

private theorem box12112_7_gram165_run : box12112_7_gram163_right.bind (run row12112Orientation.signs 18 0x728575327285753272857532728575217285752172837263b16286528132613251322130) = box12112_7_gram165_run0 :=
  box12112_7_gram165_run0_eq

private def box12112_7_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram165_run0 0 0 3 6 (196549327751) false).map Grid.toRows)
private def box12112_7_gram165_left : Option (Grid 12) := box12112_7_gram165_leftRows.map Grid.ofRows
private theorem box12112_7_gram165_left_eq : splitChild? row12112Orientation.signs box12112_7_gram165_run0 0 0 3 6 (196549327751) false = box12112_7_gram165_left := by decide +kernel

private def box12112_7_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram165_run0 0 0 3 6 (196549327751) true).map Grid.toRows)
private def box12112_7_gram165_right : Option (Grid 12) := box12112_7_gram165_rightRows.map Grid.ofRows
private theorem box12112_7_gram165_right_eq : splitChild? row12112Orientation.signs box12112_7_gram165_run0 0 0 3 6 (196549327751) true = box12112_7_gram165_right := by decide +kernel

private def box12112_7_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram165_left.bind (run row12112Orientation.signs 4 0xb263936265329271))).map Grid.toRows)
private def box12112_7_gram166_run0 : Option (Grid 12) := box12112_7_gram166_run0Rows.map Grid.ofRows
private theorem box12112_7_gram166_run0_eq : (box12112_7_gram165_left.bind (run row12112Orientation.signs 4 0xb263936265329271)) = box12112_7_gram166_run0 := by decide +kernel

private theorem box12112_7_gram166_run : box12112_7_gram165_left.bind (run row12112Orientation.signs 4 0xb263936265329271) = box12112_7_gram166_run0 :=
  box12112_7_gram166_run0_eq

private def box12112_7_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram166_run0 0 0 2 8 (-146547105933032) false).map Grid.toRows)
private def box12112_7_gram166_left : Option (Grid 12) := box12112_7_gram166_leftRows.map Grid.ofRows
private theorem box12112_7_gram166_left_eq : splitChild? row12112Orientation.signs box12112_7_gram166_run0 0 0 2 8 (-146547105933032) false = box12112_7_gram166_left := by decide +kernel

private def box12112_7_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram166_run0 0 0 2 8 (-146547105933032) true).map Grid.toRows)
private def box12112_7_gram166_right : Option (Grid 12) := box12112_7_gram166_rightRows.map Grid.ofRows
private theorem box12112_7_gram166_right_eq : splitChild? row12112Orientation.signs box12112_7_gram166_run0 0 0 2 8 (-146547105933032) true = box12112_7_gram166_right := by decide +kernel

private def box12112_7_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram166_left.bind (run row12112Orientation.signs 27 0xb1a2b172a1527132a2b172b1b271a25151bab1a5b563b263b372b172b1327132b263b3727285b263b37275327285a194728391838132))).map Grid.toRows)
private def box12112_7_gram167_run0 : Option (Grid 12) := box12112_7_gram167_run0Rows.map Grid.ofRows
private theorem box12112_7_gram167_run0_eq : (box12112_7_gram166_left.bind (run row12112Orientation.signs 27 0xb1a2b172a1527132a2b172b1b271a25151bab1a5b563b263b372b172b1327132b263b3727285b263b37275327285a194728391838132)) = box12112_7_gram167_run0 := by decide +kernel

private theorem box12112_7_gram167_run : box12112_7_gram166_left.bind (run row12112Orientation.signs 27 0xb1a2b172a1527132a2b172b1b271a25151bab1a5b563b263b372b172b1327132b263b3727285b263b37275327285a194728391838132) = box12112_7_gram167_run0 :=
  box12112_7_gram167_run0_eq

def box12112_7_gram167 : Tree 12 := .close 27 0xb1a2b172a1527132a2b172b1b271a25151bab1a5b563b263b372b172b1327132b263b3727285b263b37275327285a194728391838132
private theorem box12112_7_gram167_checked : box12112_7_gram167.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram166_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram167_run (by decide +kernel)

private def box12112_7_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram166_right.bind (run row12112Orientation.signs 21 0x107371b2703272b1b1a5b563b263b3726532b13271325132b376b276a194768372839183538286328132))).map Grid.toRows)
private def box12112_7_gram168_run0 : Option (Grid 12) := box12112_7_gram168_run0Rows.map Grid.ofRows
private theorem box12112_7_gram168_run0_eq : (box12112_7_gram166_right.bind (run row12112Orientation.signs 21 0x107371b2703272b1b1a5b563b263b3726532b13271325132b376b276a194768372839183538286328132)) = box12112_7_gram168_run0 := by decide +kernel

private theorem box12112_7_gram168_run : box12112_7_gram166_right.bind (run row12112Orientation.signs 21 0x107371b2703272b1b1a5b563b263b3726532b13271325132b376b276a194768372839183538286328132) = box12112_7_gram168_run0 :=
  box12112_7_gram168_run0_eq

def box12112_7_gram168 : Tree 12 := .close 21 0x107371b2703272b1b1a5b563b263b3726532b13271325132b376b276a194768372839183538286328132
private theorem box12112_7_gram168_checked : box12112_7_gram168.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram166_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram168_run (by decide +kernel)

def box12112_7_gram166 : Tree 12 := .split 4 0xb263936265329271 2 8 (-146547105933032) box12112_7_gram167 box12112_7_gram168
private theorem box12112_7_gram166_checked : box12112_7_gram166.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram165_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram166_run box12112_7_gram166_left_eq box12112_7_gram166_right_eq box12112_7_gram167_checked box12112_7_gram168_checked

private def box12112_7_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram165_right.bind (run row12112Orientation.signs 26 0x51bab1a5b563b372a152b132a2b1b1a5b563b263b372b132b263b372b263b372b263b3727285a1949183b2639362753265329271))).map Grid.toRows)
private def box12112_7_gram169_run0 : Option (Grid 12) := box12112_7_gram169_run0Rows.map Grid.ofRows
private theorem box12112_7_gram169_run0_eq : (box12112_7_gram165_right.bind (run row12112Orientation.signs 26 0x51bab1a5b563b372a152b132a2b1b1a5b563b263b372b132b263b372b263b372b263b3727285a1949183b2639362753265329271)) = box12112_7_gram169_run0 := by decide +kernel

private theorem box12112_7_gram169_run : box12112_7_gram165_right.bind (run row12112Orientation.signs 26 0x51bab1a5b563b372a152b132a2b1b1a5b563b263b372b132b263b372b263b372b263b3727285a1949183b2639362753265329271) = box12112_7_gram169_run0 :=
  box12112_7_gram169_run0_eq

def box12112_7_gram169 : Tree 12 := .close 26 0x51bab1a5b563b372a152b132a2b1b1a5b563b263b372b132b263b372b263b372b263b3727285a1949183b2639362753265329271
private theorem box12112_7_gram169_checked : box12112_7_gram169.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram165_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram169_run (by decide +kernel)

def box12112_7_gram165 : Tree 12 := .split 18 0x728575327285753272857532728575217285752172837263b16286528132613251322130 3 6 (196549327751) box12112_7_gram166 box12112_7_gram169
private theorem box12112_7_gram165_checked : box12112_7_gram165.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram163_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram165_run box12112_7_gram165_left_eq box12112_7_gram165_right_eq box12112_7_gram166_checked box12112_7_gram169_checked

def box12112_7_gram163 : Tree 12 := .split 0 0x0 2 3 (32405250666184) box12112_7_gram164 box12112_7_gram165
private theorem box12112_7_gram163_checked : box12112_7_gram163.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram162_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram163_run box12112_7_gram163_left_eq box12112_7_gram163_right_eq box12112_7_gram164_checked box12112_7_gram165_checked

private def box12112_7_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram162_right.bind (run row12112Orientation.signs 32 0x108381b280b2b832813232b1b031b387b1a4b873b263b063a152b832b432b132425154baa2b8b38742a5b873b563b263b832b4325132a2b8b387538642a586b3b873b263b8326532a2b8b387b873b263b832b387a8b5b873b563b263b832b3875386b873b263b832b387b873b863b263b37242989283b173b263b37293629286b2767683728372638163863276838652))).map Grid.toRows)
private def box12112_7_gram170_run0 : Option (Grid 12) := box12112_7_gram170_run0Rows.map Grid.ofRows
private theorem box12112_7_gram170_run0_eq : (box12112_7_gram162_right.bind (run row12112Orientation.signs 32 0x108381b280b2b832813232b1b031b387b1a4b873b263b063a152b832b432b132425154baa2b8b38742a5b873b563b263b832b4325132a2b8b387538642a586b3b873b263b8326532a2b8b387b873b263b832b387a8b5b873b563b263b832b3875386b873b263b832b387b873b863b263b37242989283b173b263b37293629286b2767683728372638163863276838652)) = box12112_7_gram170_run0 := by decide +kernel

private def box12112_7_gram170_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram170_run0.bind (run row12112Orientation.signs 32 0x108381b280b2b832813232b1b031b387b1a4b873b263b063a152b832b432b132425154baa2b8b38742a5b873b563b263b832b4325132a2b8b387538642a586b3b873b263b8326532a2b8b387b873b263))).map Grid.toRows)
private def box12112_7_gram170_run32 : Option (Grid 12) := box12112_7_gram170_run32Rows.map Grid.ofRows
private theorem box12112_7_gram170_run32_eq : (box12112_7_gram170_run0.bind (run row12112Orientation.signs 32 0x108381b280b2b832813232b1b031b387b1a4b873b263b063a152b832b432b132425154baa2b8b38742a5b873b563b263b832b4325132a2b8b387538642a586b3b873b263b8326532a2b8b387b873b263)) = box12112_7_gram170_run32 := by decide +kernel

private def box12112_7_gram170_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram170_run32.bind (run row12112Orientation.signs 8 0x108381b280b2b832813232b1b031b387))).map Grid.toRows)
private def box12112_7_gram170_run64 : Option (Grid 12) := box12112_7_gram170_run64Rows.map Grid.ofRows
private theorem box12112_7_gram170_run64_eq : (box12112_7_gram170_run32.bind (run row12112Orientation.signs 8 0x108381b280b2b832813232b1b031b387)) = box12112_7_gram170_run64 := by decide +kernel

private theorem box12112_7_gram170_run : box12112_7_gram162_right.bind (run row12112Orientation.signs 72 0x108381b280b2b832813232b1b031b387b1a4b873b263b063a152b832b432b132425154baa2b8b38742a5b873b563b263b832b4325132a2b8b387538642a586b3b873b263b8326532a2b8b387b873b263b832b387a8b5b873b563b263b832b3875386b873b263b832b387b873b863b263b37242989283b173b263b37293629286b2767683728372638163863276838652) = box12112_7_gram170_run64 :=
  run_from_eq row12112Orientation.signs 32 40 0x108381b280b2b832813232b1b031b387b1a4b873b263b063a152b832b432b132425154baa2b8b38742a5b873b563b263b832b4325132a2b8b387538642a586b3b873b263b8326532a2b8b387b873b263b832b387a8b5b873b563b263b832b3875386b873b263b832b387b873b863b263b37242989283b173b263b37293629286b2767683728372638163863276838652 box12112_7_gram170_run0_eq (run_from_eq row12112Orientation.signs 32 8 0x108381b280b2b832813232b1b031b387b1a4b873b263b063a152b832b432b132425154baa2b8b38742a5b873b563b263b832b4325132a2b8b387538642a586b3b873b263b8326532a2b8b387b873b263 box12112_7_gram170_run32_eq (box12112_7_gram170_run64_eq))

def box12112_7_gram170 : Tree 12 := .close 72 0x108381b280b2b832813232b1b031b387b1a4b873b263b063a152b832b432b132425154baa2b8b38742a5b873b563b263b832b4325132a2b8b387538642a586b3b873b263b8326532a2b8b387b873b263b832b387a8b5b873b563b263b832b3875386b873b263b832b387b873b863b263b37242989283b173b263b37293629286b2767683728372638163863276838652
private theorem box12112_7_gram170_checked : box12112_7_gram170.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram162_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram170_run (by decide +kernel)

def box12112_7_gram162 : Tree 12 := .split 4 0x5163516265326132 2 8 (-134803401766389) box12112_7_gram163 box12112_7_gram170
private theorem box12112_7_gram162_checked : box12112_7_gram162.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram144_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram162_run box12112_7_gram162_left_eq box12112_7_gram162_right_eq box12112_7_gram163_checked box12112_7_gram170_checked

def box12112_7_gram144 : Tree 12 := .split 1 0x2130 3 6 (-11866337580396) box12112_7_gram145 box12112_7_gram162
theorem box12112_7_gram144_checked : box12112_7_gram144.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram143_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram144_run box12112_7_gram144_left_eq box12112_7_gram144_right_eq box12112_7_gram145_checked box12112_7_gram162_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
