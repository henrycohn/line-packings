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
private def box12112_7_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram307_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
private def box12112_7_gram365_run0 : Option (Grid 12) := box12112_7_gram365_run0Rows.map Grid.ofRows
private theorem box12112_7_gram365_run0_eq : (box12112_7_gram307_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_7_gram365_run0 := by decide +kernel

private theorem box12112_7_gram365_run : box12112_7_gram307_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_7_gram365_run0 :=
  box12112_7_gram365_run0_eq

private def box12112_7_gram365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram365_run0 0 0 2 8 (-158290810099674) false).map Grid.toRows)
private def box12112_7_gram365_left : Option (Grid 12) := box12112_7_gram365_leftRows.map Grid.ofRows
private theorem box12112_7_gram365_left_eq : splitChild? row12112Orientation.signs box12112_7_gram365_run0 0 0 2 8 (-158290810099674) false = box12112_7_gram365_left := by decide +kernel

private def box12112_7_gram365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram365_run0 0 0 2 8 (-158290810099674) true).map Grid.toRows)
private def box12112_7_gram365_right : Option (Grid 12) := box12112_7_gram365_rightRows.map Grid.ofRows
private theorem box12112_7_gram365_right_eq : splitChild? row12112Orientation.signs box12112_7_gram365_run0 0 0 2 8 (-158290810099674) true = box12112_7_gram365_right := by decide +kernel

private theorem box12112_7_gram366_run : box12112_7_gram365_left.bind (run row12112Orientation.signs 0 0x0) = box12112_7_gram365_left :=
  run_from_zero row12112Orientation.signs 0 box12112_7_gram365_left

private def box12112_7_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram365_left 0 0 2 3 (47444141232409) false).map Grid.toRows)
private def box12112_7_gram366_left : Option (Grid 12) := box12112_7_gram366_leftRows.map Grid.ofRows
private theorem box12112_7_gram366_left_eq : splitChild? row12112Orientation.signs box12112_7_gram365_left 0 0 2 3 (47444141232409) false = box12112_7_gram366_left := by decide +kernel

private def box12112_7_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram365_left 0 0 2 3 (47444141232409) true).map Grid.toRows)
private def box12112_7_gram366_right : Option (Grid 12) := box12112_7_gram366_rightRows.map Grid.ofRows
private theorem box12112_7_gram366_right_eq : splitChild? row12112Orientation.signs box12112_7_gram365_left 0 0 2 3 (47444141232409) true = box12112_7_gram366_right := by decide +kernel

private def box12112_7_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram366_left.bind (run row12112Orientation.signs 6 0xb387b873b3627283b2632130))).map Grid.toRows)
private def box12112_7_gram367_run0 : Option (Grid 12) := box12112_7_gram367_run0Rows.map Grid.ofRows
private theorem box12112_7_gram367_run0_eq : (box12112_7_gram366_left.bind (run row12112Orientation.signs 6 0xb387b873b3627283b2632130)) = box12112_7_gram367_run0 := by decide +kernel

private theorem box12112_7_gram367_run : box12112_7_gram366_left.bind (run row12112Orientation.signs 6 0xb387b873b3627283b2632130) = box12112_7_gram367_run0 :=
  box12112_7_gram367_run0_eq

private def box12112_7_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram367_run0 0 0 3 6 (84636757684777) false).map Grid.toRows)
private def box12112_7_gram367_left : Option (Grid 12) := box12112_7_gram367_leftRows.map Grid.ofRows
private theorem box12112_7_gram367_left_eq : splitChild? row12112Orientation.signs box12112_7_gram367_run0 0 0 3 6 (84636757684777) false = box12112_7_gram367_left := by decide +kernel

private def box12112_7_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram367_run0 0 0 3 6 (84636757684777) true).map Grid.toRows)
private def box12112_7_gram367_right : Option (Grid 12) := box12112_7_gram367_rightRows.map Grid.ofRows
private theorem box12112_7_gram367_right_eq : splitChild? row12112Orientation.signs box12112_7_gram367_run0 0 0 3 6 (84636757684777) true = box12112_7_gram367_right := by decide +kernel

private def box12112_7_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram367_left.bind (run row12112Orientation.signs 10 0xb387b873b362b3877563b2637683b873b1736532))).map Grid.toRows)
private def box12112_7_gram368_run0 : Option (Grid 12) := box12112_7_gram368_run0Rows.map Grid.ofRows
private theorem box12112_7_gram368_run0_eq : (box12112_7_gram367_left.bind (run row12112Orientation.signs 10 0xb387b873b362b3877563b2637683b873b1736532)) = box12112_7_gram368_run0 := by decide +kernel

private theorem box12112_7_gram368_run : box12112_7_gram367_left.bind (run row12112Orientation.signs 10 0xb387b873b362b3877563b2637683b873b1736532) = box12112_7_gram368_run0 :=
  box12112_7_gram368_run0_eq

private def box12112_7_gram368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram368_run0 0 0 2 8 (-181778218432960) false).map Grid.toRows)
private def box12112_7_gram368_left : Option (Grid 12) := box12112_7_gram368_leftRows.map Grid.ofRows
private theorem box12112_7_gram368_left_eq : splitChild? row12112Orientation.signs box12112_7_gram368_run0 0 0 2 8 (-181778218432960) false = box12112_7_gram368_left := by decide +kernel

private def box12112_7_gram368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram368_run0 0 0 2 8 (-181778218432960) true).map Grid.toRows)
private def box12112_7_gram368_right : Option (Grid 12) := box12112_7_gram368_rightRows.map Grid.ofRows
private theorem box12112_7_gram368_right_eq : splitChild? row12112Orientation.signs box12112_7_gram368_run0 0 0 2 8 (-181778218432960) true = box12112_7_gram368_right := by decide +kernel

private def box12112_7_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram368_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_7_gram369_run0 : Option (Grid 12) := box12112_7_gram369_run0Rows.map Grid.ofRows
private theorem box12112_7_gram369_run0_eq : (box12112_7_gram368_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_7_gram369_run0 := by decide +kernel

private theorem box12112_7_gram369_run : box12112_7_gram368_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_7_gram369_run0 :=
  box12112_7_gram369_run0_eq

def box12112_7_gram369 : Tree 12 := .close 1 0x8120
private theorem box12112_7_gram369_checked : box12112_7_gram369.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram368_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram369_run (by decide +kernel)

private def box12112_7_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram368_right.bind (run row12112Orientation.signs 32 0xa8b57285b8737563b26376b251b2b372b3627285b5637563b26376b2b37272857563b26376b2b372b362b13272857563b26376b2b372b36272857563b26376b2b37272857563b26376b2b372b36272857563b26376b2b37272857563b26376b2b37272857563b26376b2b372b36272857563b26376b2b372b362b263b3727285b263))).map Grid.toRows)
private def box12112_7_gram370_run0 : Option (Grid 12) := box12112_7_gram370_run0Rows.map Grid.ofRows
private theorem box12112_7_gram370_run0_eq : (box12112_7_gram368_right.bind (run row12112Orientation.signs 32 0xa8b57285b8737563b26376b251b2b372b3627285b5637563b26376b2b37272857563b26376b2b372b362b13272857563b26376b2b372b36272857563b26376b2b37272857563b26376b2b372b36272857563b26376b2b37272857563b26376b2b37272857563b26376b2b372b36272857563b26376b2b372b362b263b3727285b263)) = box12112_7_gram370_run0 := by decide +kernel

private def box12112_7_gram370_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram370_run0.bind (run row12112Orientation.signs 32 0xa8b57285b8737563b26376b251b2b372b3627285b5637563b26376b2b37272857563b26376b2b372b362b13272857563b26376b2b372b36272857563b26376b2b372))).map Grid.toRows)
private def box12112_7_gram370_run32 : Option (Grid 12) := box12112_7_gram370_run32Rows.map Grid.ofRows
private theorem box12112_7_gram370_run32_eq : (box12112_7_gram370_run0.bind (run row12112Orientation.signs 32 0xa8b57285b8737563b26376b251b2b372b3627285b5637563b26376b2b37272857563b26376b2b372b362b13272857563b26376b2b372b36272857563b26376b2b372)) = box12112_7_gram370_run32 := by decide +kernel

private def box12112_7_gram370_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram370_run32.bind (run row12112Orientation.signs 1 0xa8b5))).map Grid.toRows)
private def box12112_7_gram370_run64 : Option (Grid 12) := box12112_7_gram370_run64Rows.map Grid.ofRows
private theorem box12112_7_gram370_run64_eq : (box12112_7_gram370_run32.bind (run row12112Orientation.signs 1 0xa8b5)) = box12112_7_gram370_run64 := by decide +kernel

private theorem box12112_7_gram370_run : box12112_7_gram368_right.bind (run row12112Orientation.signs 65 0xa8b57285b8737563b26376b251b2b372b3627285b5637563b26376b2b37272857563b26376b2b372b362b13272857563b26376b2b372b36272857563b26376b2b37272857563b26376b2b372b36272857563b26376b2b37272857563b26376b2b37272857563b26376b2b372b36272857563b26376b2b372b362b263b3727285b263) = box12112_7_gram370_run64 :=
  run_from_eq row12112Orientation.signs 32 33 0xa8b57285b8737563b26376b251b2b372b3627285b5637563b26376b2b37272857563b26376b2b372b362b13272857563b26376b2b372b36272857563b26376b2b37272857563b26376b2b372b36272857563b26376b2b37272857563b26376b2b37272857563b26376b2b372b36272857563b26376b2b372b362b263b3727285b263 box12112_7_gram370_run0_eq (run_from_eq row12112Orientation.signs 32 1 0xa8b57285b8737563b26376b251b2b372b3627285b5637563b26376b2b37272857563b26376b2b372b362b13272857563b26376b2b372b36272857563b26376b2b372 box12112_7_gram370_run32_eq (box12112_7_gram370_run64_eq))

private def box12112_7_gram370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram370_run64 0 0 2 3 (32405250666184) false).map Grid.toRows)
private def box12112_7_gram370_left : Option (Grid 12) := box12112_7_gram370_leftRows.map Grid.ofRows
private theorem box12112_7_gram370_left_eq : splitChild? row12112Orientation.signs box12112_7_gram370_run64 0 0 2 3 (32405250666184) false = box12112_7_gram370_left := by decide +kernel

private def box12112_7_gram370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram370_run64 0 0 2 3 (32405250666184) true).map Grid.toRows)
private def box12112_7_gram370_right : Option (Grid 12) := box12112_7_gram370_rightRows.map Grid.ofRows
private theorem box12112_7_gram370_right_eq : splitChild? row12112Orientation.signs box12112_7_gram370_run64 0 0 2 3 (32405250666184) true = box12112_7_gram370_right := by decide +kernel

private def box12112_7_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram370_left.bind (run row12112Orientation.signs 26 0x51bab1a5a165a6b3b372a352a632b132a1325132a3b853b8a2b8a3b6a8b5a285b583b873b563b2635163b372b362653261322130))).map Grid.toRows)
private def box12112_7_gram371_run0 : Option (Grid 12) := box12112_7_gram371_run0Rows.map Grid.ofRows
private theorem box12112_7_gram371_run0_eq : (box12112_7_gram370_left.bind (run row12112Orientation.signs 26 0x51bab1a5a165a6b3b372a352a632b132a1325132a3b853b8a2b8a3b6a8b5a285b583b873b563b2635163b372b362653261322130)) = box12112_7_gram371_run0 := by decide +kernel

private theorem box12112_7_gram371_run : box12112_7_gram370_left.bind (run row12112Orientation.signs 26 0x51bab1a5a165a6b3b372a352a632b132a1325132a3b853b8a2b8a3b6a8b5a285b583b873b563b2635163b372b362653261322130) = box12112_7_gram371_run0 :=
  box12112_7_gram371_run0_eq

def box12112_7_gram371 : Tree 12 := .close 26 0x51bab1a5a165a6b3b372a352a632b132a1325132a3b853b8a2b8a3b6a8b5a285b583b873b563b2635163b372b362653261322130
private theorem box12112_7_gram371_checked : box12112_7_gram371.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram370_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram371_run (by decide +kernel)

private def box12112_7_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram370_right.bind (run row12112Orientation.signs 32 0xb1a5a194b583b873b563b3729172a152b1327132a2b1b321b1a57285a194b5637563b26376b2b372a1729172b362b1327132a2b8a8b5a28572857283b873b5637563b26376b2b372b362653251322130))).map Grid.toRows)
private def box12112_7_gram372_run0 : Option (Grid 12) := box12112_7_gram372_run0Rows.map Grid.ofRows
private theorem box12112_7_gram372_run0_eq : (box12112_7_gram370_right.bind (run row12112Orientation.signs 32 0xb1a5a194b583b873b563b3729172a152b1327132a2b1b321b1a57285a194b5637563b26376b2b372a1729172b362b1327132a2b8a8b5a28572857283b873b5637563b26376b2b372b362653251322130)) = box12112_7_gram372_run0 := by decide +kernel

private def box12112_7_gram372_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram372_run0.bind (run row12112Orientation.signs 8 0xb1a5a194b583b873b563b3729172a152))).map Grid.toRows)
private def box12112_7_gram372_run32 : Option (Grid 12) := box12112_7_gram372_run32Rows.map Grid.ofRows
private theorem box12112_7_gram372_run32_eq : (box12112_7_gram372_run0.bind (run row12112Orientation.signs 8 0xb1a5a194b583b873b563b3729172a152)) = box12112_7_gram372_run32 := by decide +kernel

private theorem box12112_7_gram372_run : box12112_7_gram370_right.bind (run row12112Orientation.signs 40 0xb1a5a194b583b873b563b3729172a152b1327132a2b1b321b1a57285a194b5637563b26376b2b372a1729172b362b1327132a2b8a8b5a28572857283b873b5637563b26376b2b372b362653251322130) = box12112_7_gram372_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0xb1a5a194b583b873b563b3729172a152b1327132a2b1b321b1a57285a194b5637563b26376b2b372a1729172b362b1327132a2b8a8b5a28572857283b873b5637563b26376b2b372b362653251322130 box12112_7_gram372_run0_eq (box12112_7_gram372_run32_eq)

def box12112_7_gram372 : Tree 12 := .close 40 0xb1a5a194b583b873b563b3729172a152b1327132a2b1b321b1a57285a194b5637563b26376b2b372a1729172b362b1327132a2b8a8b5a28572857283b873b5637563b26376b2b372b362653251322130
private theorem box12112_7_gram372_checked : box12112_7_gram372.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram370_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram372_run (by decide +kernel)

def box12112_7_gram370 : Tree 12 := .split 65 0xa8b57285b8737563b26376b251b2b372b3627285b5637563b26376b2b37272857563b26376b2b372b362b13272857563b26376b2b372b36272857563b26376b2b37272857563b26376b2b372b36272857563b26376b2b37272857563b26376b2b37272857563b26376b2b372b36272857563b26376b2b372b362b263b3727285b263 2 3 (32405250666184) box12112_7_gram371 box12112_7_gram372
private theorem box12112_7_gram370_checked : box12112_7_gram370.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram368_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram370_run box12112_7_gram370_left_eq box12112_7_gram370_right_eq box12112_7_gram371_checked box12112_7_gram372_checked

def box12112_7_gram368 : Tree 12 := .split 10 0xb387b873b362b3877563b2637683b873b1736532 2 8 (-181778218432960) box12112_7_gram369 box12112_7_gram370
private theorem box12112_7_gram368_checked : box12112_7_gram368.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram367_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram368_run box12112_7_gram368_left_eq box12112_7_gram368_right_eq box12112_7_gram369_checked box12112_7_gram370_checked

private def box12112_7_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram367_right.bind (run row12112Orientation.signs 25 0x53b8a3b7b38776b3b873b563b263b362a7b8b387a285b873b263b362b387a8b5b873b563b263b387b873b362b263b3626532))).map Grid.toRows)
private def box12112_7_gram373_run0 : Option (Grid 12) := box12112_7_gram373_run0Rows.map Grid.ofRows
private theorem box12112_7_gram373_run0_eq : (box12112_7_gram367_right.bind (run row12112Orientation.signs 25 0x53b8a3b7b38776b3b873b563b263b362a7b8b387a285b873b263b362b387a8b5b873b563b263b387b873b362b263b3626532)) = box12112_7_gram373_run0 := by decide +kernel

private theorem box12112_7_gram373_run : box12112_7_gram367_right.bind (run row12112Orientation.signs 25 0x53b8a3b7b38776b3b873b563b263b362a7b8b387a285b873b263b362b387a8b5b873b563b263b387b873b362b263b3626532) = box12112_7_gram373_run0 :=
  box12112_7_gram373_run0_eq

private def box12112_7_gram373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram373_run0 0 0 2 8 (-181778218432960) false).map Grid.toRows)
private def box12112_7_gram373_left : Option (Grid 12) := box12112_7_gram373_leftRows.map Grid.ofRows
private theorem box12112_7_gram373_left_eq : splitChild? row12112Orientation.signs box12112_7_gram373_run0 0 0 2 8 (-181778218432960) false = box12112_7_gram373_left := by decide +kernel

private def box12112_7_gram373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram373_run0 0 0 2 8 (-181778218432960) true).map Grid.toRows)
private def box12112_7_gram373_right : Option (Grid 12) := box12112_7_gram373_rightRows.map Grid.ofRows
private theorem box12112_7_gram373_right_eq : splitChild? row12112Orientation.signs box12112_7_gram373_run0 0 0 2 8 (-181778218432960) true = box12112_7_gram373_right := by decide +kernel

private def box12112_7_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram373_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_7_gram374_run0 : Option (Grid 12) := box12112_7_gram374_run0Rows.map Grid.ofRows
private theorem box12112_7_gram374_run0_eq : (box12112_7_gram373_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_7_gram374_run0 := by decide +kernel

private theorem box12112_7_gram374_run : box12112_7_gram373_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_7_gram374_run0 :=
  box12112_7_gram374_run0_eq

def box12112_7_gram374 : Tree 12 := .close 1 0x8120
private theorem box12112_7_gram374_checked : box12112_7_gram374.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram373_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram374_run (by decide +kernel)

private def box12112_7_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram373_right.bind (run row12112Orientation.signs 32 0xb2a3b263a253b372b362a352a3212130a2b832b6a8b5728575b3b583b873b563b263a253b372b3626532a132a3b853b8a2b8a8b57285b583b873b5637563b263b3626532))).map Grid.toRows)
private def box12112_7_gram375_run0 : Option (Grid 12) := box12112_7_gram375_run0Rows.map Grid.ofRows
private theorem box12112_7_gram375_run0_eq : (box12112_7_gram373_right.bind (run row12112Orientation.signs 32 0xb2a3b263a253b372b362a352a3212130a2b832b6a8b5728575b3b583b873b563b263a253b372b3626532a132a3b853b8a2b8a8b57285b583b873b5637563b263b3626532)) = box12112_7_gram375_run0 := by decide +kernel

private def box12112_7_gram375_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram375_run0.bind (run row12112Orientation.signs 2 0xb2a3b263))).map Grid.toRows)
private def box12112_7_gram375_run32 : Option (Grid 12) := box12112_7_gram375_run32Rows.map Grid.ofRows
private theorem box12112_7_gram375_run32_eq : (box12112_7_gram375_run0.bind (run row12112Orientation.signs 2 0xb2a3b263)) = box12112_7_gram375_run32 := by decide +kernel

private theorem box12112_7_gram375_run : box12112_7_gram373_right.bind (run row12112Orientation.signs 34 0xb2a3b263a253b372b362a352a3212130a2b832b6a8b5728575b3b583b873b563b263a253b372b3626532a132a3b853b8a2b8a8b57285b583b873b5637563b263b3626532) = box12112_7_gram375_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0xb2a3b263a253b372b362a352a3212130a2b832b6a8b5728575b3b583b873b563b263a253b372b3626532a132a3b853b8a2b8a8b57285b583b873b5637563b263b3626532 box12112_7_gram375_run0_eq (box12112_7_gram375_run32_eq)

def box12112_7_gram375 : Tree 12 := .close 34 0xb2a3b263a253b372b362a352a3212130a2b832b6a8b5728575b3b583b873b563b263a253b372b3626532a132a3b853b8a2b8a8b57285b583b873b5637563b263b3626532
private theorem box12112_7_gram375_checked : box12112_7_gram375.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram373_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram375_run (by decide +kernel)

def box12112_7_gram373 : Tree 12 := .split 25 0x53b8a3b7b38776b3b873b563b263b362a7b8b387a285b873b263b362b387a8b5b873b563b263b387b873b362b263b3626532 2 8 (-181778218432960) box12112_7_gram374 box12112_7_gram375
private theorem box12112_7_gram373_checked : box12112_7_gram373.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram367_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram373_run box12112_7_gram373_left_eq box12112_7_gram373_right_eq box12112_7_gram374_checked box12112_7_gram375_checked

def box12112_7_gram367 : Tree 12 := .split 6 0xb387b873b3627283b2632130 3 6 (84636757684777) box12112_7_gram368 box12112_7_gram373
private theorem box12112_7_gram367_checked : box12112_7_gram367.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram366_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram367_run box12112_7_gram367_left_eq box12112_7_gram367_right_eq box12112_7_gram368_checked box12112_7_gram373_checked

private def box12112_7_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram366_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_7_gram376_run0 : Option (Grid 12) := box12112_7_gram376_run0Rows.map Grid.ofRows
private theorem box12112_7_gram376_run0_eq : (box12112_7_gram366_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_7_gram376_run0 := by decide +kernel

private theorem box12112_7_gram376_run : box12112_7_gram366_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_7_gram376_run0 :=
  box12112_7_gram376_run0_eq

def box12112_7_gram376 : Tree 12 := .close 1 0x8032
private theorem box12112_7_gram376_checked : box12112_7_gram376.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram366_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram376_run (by decide +kernel)

def box12112_7_gram366 : Tree 12 := .split 0 0x0 2 3 (47444141232409) box12112_7_gram367 box12112_7_gram376
private theorem box12112_7_gram366_checked : box12112_7_gram366.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram365_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram366_run box12112_7_gram366_left_eq box12112_7_gram366_right_eq box12112_7_gram367_checked box12112_7_gram376_checked

private def box12112_7_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram365_right.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_7_gram377_run0 : Option (Grid 12) := box12112_7_gram377_run0Rows.map Grid.ofRows
private theorem box12112_7_gram377_run0_eq : (box12112_7_gram365_right.bind (run row12112Orientation.signs 1 0x6582)) = box12112_7_gram377_run0 := by decide +kernel

private theorem box12112_7_gram377_run : box12112_7_gram365_right.bind (run row12112Orientation.signs 1 0x6582) = box12112_7_gram377_run0 :=
  box12112_7_gram377_run0_eq

private def box12112_7_gram377_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram377_run0 0 0 2 3 (47444141232409) false).map Grid.toRows)
private def box12112_7_gram377_left : Option (Grid 12) := box12112_7_gram377_leftRows.map Grid.ofRows
private theorem box12112_7_gram377_left_eq : splitChild? row12112Orientation.signs box12112_7_gram377_run0 0 0 2 3 (47444141232409) false = box12112_7_gram377_left := by decide +kernel

private def box12112_7_gram377_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram377_run0 0 0 2 3 (47444141232409) true).map Grid.toRows)
private def box12112_7_gram377_right : Option (Grid 12) := box12112_7_gram377_rightRows.map Grid.ofRows
private theorem box12112_7_gram377_right_eq : splitChild? row12112Orientation.signs box12112_7_gram377_run0 0 0 2 3 (47444141232409) true = box12112_7_gram377_right := by decide +kernel

private def box12112_7_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram377_left.bind (run row12112Orientation.signs 15 0xb387b873b362b387b873b263b362b387b873b263b387b873b362b2632130))).map Grid.toRows)
private def box12112_7_gram378_run0 : Option (Grid 12) := box12112_7_gram378_run0Rows.map Grid.ofRows
private theorem box12112_7_gram378_run0_eq : (box12112_7_gram377_left.bind (run row12112Orientation.signs 15 0xb387b873b362b387b873b263b362b387b873b263b387b873b362b2632130)) = box12112_7_gram378_run0 := by decide +kernel

private theorem box12112_7_gram378_run : box12112_7_gram377_left.bind (run row12112Orientation.signs 15 0xb387b873b362b387b873b263b362b387b873b263b387b873b362b2632130) = box12112_7_gram378_run0 :=
  box12112_7_gram378_run0_eq

private def box12112_7_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram378_run0 0 0 3 6 (84636757684777) false).map Grid.toRows)
private def box12112_7_gram378_left : Option (Grid 12) := box12112_7_gram378_leftRows.map Grid.ofRows
private theorem box12112_7_gram378_left_eq : splitChild? row12112Orientation.signs box12112_7_gram378_run0 0 0 3 6 (84636757684777) false = box12112_7_gram378_left := by decide +kernel

private def box12112_7_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram378_run0 0 0 3 6 (84636757684777) true).map Grid.toRows)
private def box12112_7_gram378_right : Option (Grid 12) := box12112_7_gram378_rightRows.map Grid.ofRows
private theorem box12112_7_gram378_right_eq : splitChild? row12112Orientation.signs box12112_7_gram378_run0 0 0 3 6 (84636757684777) true = box12112_7_gram378_right := by decide +kernel

private def box12112_7_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram378_left.bind (run row12112Orientation.signs 32 0x21a3a253a352a3212130a2b832b6a285a19482b3b873b263b3729172b362a852a152713251322130a3b8a2b832b6a8b5a285728582b372b3b873b5637563b263516351b2b372b362728576b382b3b873b563b2637263b372b362b13275b8728576b382b3b873b563b2637263b372b36275b8728576b382b3b873b563b263b372b362b263b372b36272857563b2637263b372b36272857683b1737563b263726365326132))).map Grid.toRows)
private def box12112_7_gram379_run0 : Option (Grid 12) := box12112_7_gram379_run0Rows.map Grid.ofRows
private theorem box12112_7_gram379_run0_eq : (box12112_7_gram378_left.bind (run row12112Orientation.signs 32 0x21a3a253a352a3212130a2b832b6a285a19482b3b873b263b3729172b362a852a152713251322130a3b8a2b832b6a8b5a285728582b372b3b873b5637563b263516351b2b372b362728576b382b3b873b563b2637263b372b362b13275b8728576b382b3b873b563b2637263b372b36275b8728576b382b3b873b563b263b372b362b263b372b36272857563b2637263b372b36272857683b1737563b263726365326132)) = box12112_7_gram379_run0 := by decide +kernel

private def box12112_7_gram379_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram379_run0.bind (run row12112Orientation.signs 32 0x21a3a253a352a3212130a2b832b6a285a19482b3b873b263b3729172b362a852a152713251322130a3b8a2b832b6a8b5a285728582b372b3b873b5637563b263516351b2b372b362728576b382b3b873b563b2637263b372b362b13275b8728576b382b3))).map Grid.toRows)
private def box12112_7_gram379_run32 : Option (Grid 12) := box12112_7_gram379_run32Rows.map Grid.ofRows
private theorem box12112_7_gram379_run32_eq : (box12112_7_gram379_run0.bind (run row12112Orientation.signs 32 0x21a3a253a352a3212130a2b832b6a285a19482b3b873b263b3729172b362a852a152713251322130a3b8a2b832b6a8b5a285728582b372b3b873b5637563b263516351b2b372b362728576b382b3b873b563b2637263b372b362b13275b8728576b382b3)) = box12112_7_gram379_run32 := by decide +kernel

private def box12112_7_gram379_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram379_run32.bind (run row12112Orientation.signs 18 0x21a3a253a352a3212130a2b832b6a285a19482b3b873b263b3729172b362a852a1527132))).map Grid.toRows)
private def box12112_7_gram379_run64 : Option (Grid 12) := box12112_7_gram379_run64Rows.map Grid.ofRows
private theorem box12112_7_gram379_run64_eq : (box12112_7_gram379_run32.bind (run row12112Orientation.signs 18 0x21a3a253a352a3212130a2b832b6a285a19482b3b873b263b3729172b362a852a1527132)) = box12112_7_gram379_run64 := by decide +kernel

private theorem box12112_7_gram379_run : box12112_7_gram378_left.bind (run row12112Orientation.signs 82 0x21a3a253a352a3212130a2b832b6a285a19482b3b873b263b3729172b362a852a152713251322130a3b8a2b832b6a8b5a285728582b372b3b873b5637563b263516351b2b372b362728576b382b3b873b563b2637263b372b362b13275b8728576b382b3b873b563b2637263b372b36275b8728576b382b3b873b563b263b372b362b263b372b36272857563b2637263b372b36272857683b1737563b263726365326132) = box12112_7_gram379_run64 :=
  run_from_eq row12112Orientation.signs 32 50 0x21a3a253a352a3212130a2b832b6a285a19482b3b873b263b3729172b362a852a152713251322130a3b8a2b832b6a8b5a285728582b372b3b873b5637563b263516351b2b372b362728576b382b3b873b563b2637263b372b362b13275b8728576b382b3b873b563b2637263b372b36275b8728576b382b3b873b563b263b372b362b263b372b36272857563b2637263b372b36272857683b1737563b263726365326132 box12112_7_gram379_run0_eq (run_from_eq row12112Orientation.signs 32 18 0x21a3a253a352a3212130a2b832b6a285a19482b3b873b263b3729172b362a852a152713251322130a3b8a2b832b6a8b5a285728582b372b3b873b5637563b263516351b2b372b362728576b382b3b873b563b2637263b372b362b13275b8728576b382b3 box12112_7_gram379_run32_eq (box12112_7_gram379_run64_eq))

def box12112_7_gram379 : Tree 12 := .close 82 0x21a3a253a352a3212130a2b832b6a285a19482b3b873b263b3729172b362a852a152713251322130a3b8a2b832b6a8b5a285728582b372b3b873b5637563b263516351b2b372b362728576b382b3b873b563b2637263b372b362b13275b8728576b382b3b873b563b2637263b372b36275b8728576b382b3b873b563b263b372b362b263b372b36272857563b2637263b372b36272857683b1737563b263726365326132
private theorem box12112_7_gram379_checked : box12112_7_gram379.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram378_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram379_run (by decide +kernel)

private def box12112_7_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram378_right.bind (run row12112Orientation.signs 13 0x32b6b273b372b36272857563b2637263b3877683b873b3626532))).map Grid.toRows)
private def box12112_7_gram380_run0 : Option (Grid 12) := box12112_7_gram380_run0Rows.map Grid.ofRows
private theorem box12112_7_gram380_run0_eq : (box12112_7_gram378_right.bind (run row12112Orientation.signs 13 0x32b6b273b372b36272857563b2637263b3877683b873b3626532)) = box12112_7_gram380_run0 := by decide +kernel

private theorem box12112_7_gram380_run : box12112_7_gram378_right.bind (run row12112Orientation.signs 13 0x32b6b273b372b36272857563b2637263b3877683b873b3626532) = box12112_7_gram380_run0 :=
  box12112_7_gram380_run0_eq

def box12112_7_gram380 : Tree 12 := .close 13 0x32b6b273b372b36272857563b2637263b3877683b873b3626532
private theorem box12112_7_gram380_checked : box12112_7_gram380.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram378_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram380_run (by decide +kernel)

def box12112_7_gram378 : Tree 12 := .split 15 0xb387b873b362b387b873b263b362b387b873b263b387b873b362b2632130 3 6 (84636757684777) box12112_7_gram379 box12112_7_gram380
private theorem box12112_7_gram378_checked : box12112_7_gram378.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram377_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram378_run box12112_7_gram378_left_eq box12112_7_gram378_right_eq box12112_7_gram379_checked box12112_7_gram380_checked

private def box12112_7_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram377_right.bind (run row12112Orientation.signs 5 0x92717283b26372302130))).map Grid.toRows)
private def box12112_7_gram381_run0 : Option (Grid 12) := box12112_7_gram381_run0Rows.map Grid.ofRows
private theorem box12112_7_gram381_run0_eq : (box12112_7_gram377_right.bind (run row12112Orientation.signs 5 0x92717283b26372302130)) = box12112_7_gram381_run0 := by decide +kernel

private theorem box12112_7_gram381_run : box12112_7_gram377_right.bind (run row12112Orientation.signs 5 0x92717283b26372302130) = box12112_7_gram381_run0 :=
  box12112_7_gram381_run0_eq

private def box12112_7_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram381_run0 0 0 3 6 (84636757684777) false).map Grid.toRows)
private def box12112_7_gram381_left : Option (Grid 12) := box12112_7_gram381_leftRows.map Grid.ofRows
private theorem box12112_7_gram381_left_eq : splitChild? row12112Orientation.signs box12112_7_gram381_run0 0 0 3 6 (84636757684777) false = box12112_7_gram381_left := by decide +kernel

private def box12112_7_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram381_run0 0 0 3 6 (84636757684777) true).map Grid.toRows)
private def box12112_7_gram381_right : Option (Grid 12) := box12112_7_gram381_rightRows.map Grid.ofRows
private theorem box12112_7_gram381_right_eq : splitChild? row12112Orientation.signs box12112_7_gram381_run0 0 0 3 6 (84636757684777) true = box12112_7_gram381_right := by decide +kernel

private def box12112_7_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram381_left.bind (run row12112Orientation.signs 7 0x7563726351327683516265326132))).map Grid.toRows)
private def box12112_7_gram382_run0 : Option (Grid 12) := box12112_7_gram382_run0Rows.map Grid.ofRows
private theorem box12112_7_gram382_run0_eq : (box12112_7_gram381_left.bind (run row12112Orientation.signs 7 0x7563726351327683516265326132)) = box12112_7_gram382_run0 := by decide +kernel

private theorem box12112_7_gram382_run : box12112_7_gram381_left.bind (run row12112Orientation.signs 7 0x7563726351327683516265326132) = box12112_7_gram382_run0 :=
  box12112_7_gram382_run0_eq

private def box12112_7_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram382_run0 0 0 2 8 (-134803401766389) false).map Grid.toRows)
private def box12112_7_gram382_left : Option (Grid 12) := box12112_7_gram382_leftRows.map Grid.ofRows
private theorem box12112_7_gram382_left_eq : splitChild? row12112Orientation.signs box12112_7_gram382_run0 0 0 2 8 (-134803401766389) false = box12112_7_gram382_left := by decide +kernel

private def box12112_7_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram382_run0 0 0 2 8 (-134803401766389) true).map Grid.toRows)
private def box12112_7_gram382_right : Option (Grid 12) := box12112_7_gram382_rightRows.map Grid.ofRows
private theorem box12112_7_gram382_right_eq : splitChild? row12112Orientation.signs box12112_7_gram382_run0 0 0 2 8 (-134803401766389) true = box12112_7_gram382_right := by decide +kernel

private def box12112_7_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram382_left.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b3727285b263b372b263b372b16275217285b2637283))).map Grid.toRows)
private def box12112_7_gram383_run0 : Option (Grid 12) := box12112_7_gram383_run0Rows.map Grid.ofRows
private theorem box12112_7_gram383_run0_eq : (box12112_7_gram382_left.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b3727285b263b372b263b372b16275217285b2637283)) = box12112_7_gram383_run0 := by decide +kernel

private theorem box12112_7_gram383_run : box12112_7_gram382_left.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b3727285b263b372b263b372b16275217285b2637283) = box12112_7_gram383_run0 :=
  box12112_7_gram383_run0_eq

private def box12112_7_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram383_run0 0 0 2 3 (62483031798634) false).map Grid.toRows)
private def box12112_7_gram383_left : Option (Grid 12) := box12112_7_gram383_leftRows.map Grid.ofRows
private theorem box12112_7_gram383_left_eq : splitChild? row12112Orientation.signs box12112_7_gram383_run0 0 0 2 3 (62483031798634) false = box12112_7_gram383_left := by decide +kernel

private def box12112_7_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram383_run0 0 0 2 3 (62483031798634) true).map Grid.toRows)
private def box12112_7_gram383_right : Option (Grid 12) := box12112_7_gram383_rightRows.map Grid.ofRows
private theorem box12112_7_gram383_right_eq : splitChild? row12112Orientation.signs box12112_7_gram383_run0 0 0 2 3 (62483031798634) true = box12112_7_gram383_right := by decide +kernel

private def box12112_7_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram383_left.bind (run row12112Orientation.signs 30 0xb1a5a194b583b873b563b372b1729172a152a2b172b1b321b1a57285a19472837183b563b263b3729162815275326532b13281326132513292712130))).map Grid.toRows)
private def box12112_7_gram384_run0 : Option (Grid 12) := box12112_7_gram384_run0Rows.map Grid.ofRows
private theorem box12112_7_gram384_run0_eq : (box12112_7_gram383_left.bind (run row12112Orientation.signs 30 0xb1a5a194b583b873b563b372b1729172a152a2b172b1b321b1a57285a19472837183b563b263b3729162815275326532b13281326132513292712130)) = box12112_7_gram384_run0 := by decide +kernel

private theorem box12112_7_gram384_run : box12112_7_gram383_left.bind (run row12112Orientation.signs 30 0xb1a5a194b583b873b563b372b1729172a152a2b172b1b321b1a57285a19472837183b563b263b3729162815275326532b13281326132513292712130) = box12112_7_gram384_run0 :=
  box12112_7_gram384_run0_eq

def box12112_7_gram384 : Tree 12 := .close 30 0xb1a5a194b583b873b563b372b1729172a152a2b172b1b321b1a57285a19472837183b563b263b3729162815275326532b13281326132513292712130
private theorem box12112_7_gram384_checked : box12112_7_gram384.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram383_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram384_run (by decide +kernel)

private def box12112_7_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram383_right.bind (run row12112Orientation.signs 32 0xb372b362b2a1a251725151bab1a5b563b263b372b172a152a2b1b321b1a57285a19472837183b563b263b372b1729162815275326532813261325132927175212130))).map Grid.toRows)
private def box12112_7_gram385_run0 : Option (Grid 12) := box12112_7_gram385_run0Rows.map Grid.ofRows
private theorem box12112_7_gram385_run0_eq : (box12112_7_gram383_right.bind (run row12112Orientation.signs 32 0xb372b362b2a1a251725151bab1a5b563b263b372b172a152a2b1b321b1a57285a19472837183b563b263b372b1729162815275326532813261325132927175212130)) = box12112_7_gram385_run0 := by decide +kernel

private def box12112_7_gram385_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram385_run0.bind (run row12112Orientation.signs 1 0xb372))).map Grid.toRows)
private def box12112_7_gram385_run32 : Option (Grid 12) := box12112_7_gram385_run32Rows.map Grid.ofRows
private theorem box12112_7_gram385_run32_eq : (box12112_7_gram385_run0.bind (run row12112Orientation.signs 1 0xb372)) = box12112_7_gram385_run32 := by decide +kernel

private theorem box12112_7_gram385_run : box12112_7_gram383_right.bind (run row12112Orientation.signs 33 0xb372b362b2a1a251725151bab1a5b563b263b372b172a152a2b1b321b1a57285a19472837183b563b263b372b1729162815275326532813261325132927175212130) = box12112_7_gram385_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0xb372b362b2a1a251725151bab1a5b563b263b372b172a152a2b1b321b1a57285a19472837183b563b263b372b1729162815275326532813261325132927175212130 box12112_7_gram385_run0_eq (box12112_7_gram385_run32_eq)

def box12112_7_gram385 : Tree 12 := .close 33 0xb372b362b2a1a251725151bab1a5b563b263b372b172a152a2b1b321b1a57285a19472837183b563b263b372b1729162815275326532813261325132927175212130
private theorem box12112_7_gram385_checked : box12112_7_gram385.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram383_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram385_run (by decide +kernel)

def box12112_7_gram383 : Tree 12 := .split 18 0xb263b372b263b372b263b372b263b3727285b263b372b263b372b16275217285b2637283 2 3 (62483031798634) box12112_7_gram384 box12112_7_gram385
private theorem box12112_7_gram383_checked : box12112_7_gram383.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram382_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram383_run box12112_7_gram383_left_eq box12112_7_gram383_right_eq box12112_7_gram384_checked box12112_7_gram385_checked

private def box12112_7_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram382_right.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b162b2637285))).map Grid.toRows)
private def box12112_7_gram386_run0 : Option (Grid 12) := box12112_7_gram386_run0Rows.map Grid.ofRows
private theorem box12112_7_gram386_run0_eq : (box12112_7_gram382_right.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b162b2637285)) = box12112_7_gram386_run0 := by decide +kernel

private theorem box12112_7_gram386_run : box12112_7_gram382_right.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b162b2637285) = box12112_7_gram386_run0 :=
  box12112_7_gram386_run0_eq

private def box12112_7_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram386_run0 0 0 2 3 (62483031798634) false).map Grid.toRows)
private def box12112_7_gram386_left : Option (Grid 12) := box12112_7_gram386_leftRows.map Grid.ofRows
private theorem box12112_7_gram386_left_eq : splitChild? row12112Orientation.signs box12112_7_gram386_run0 0 0 2 3 (62483031798634) false = box12112_7_gram386_left := by decide +kernel

private def box12112_7_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram386_run0 0 0 2 3 (62483031798634) true).map Grid.toRows)
private def box12112_7_gram386_right : Option (Grid 12) := box12112_7_gram386_rightRows.map Grid.ofRows
private theorem box12112_7_gram386_right_eq : splitChild? row12112Orientation.signs box12112_7_gram386_run0 0 0 2 3 (62483031798634) true = box12112_7_gram386_right := by decide +kernel

private def box12112_7_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram386_left.bind (run row12112Orientation.signs 20 0xb273b263b372b321b1a5a1947283b563b2637263b372b172b36291626532b1326132513292712130))).map Grid.toRows)
private def box12112_7_gram387_run0 : Option (Grid 12) := box12112_7_gram387_run0Rows.map Grid.ofRows
private theorem box12112_7_gram387_run0_eq : (box12112_7_gram386_left.bind (run row12112Orientation.signs 20 0xb273b263b372b321b1a5a1947283b563b2637263b372b172b36291626532b1326132513292712130)) = box12112_7_gram387_run0 := by decide +kernel

private theorem box12112_7_gram387_run : box12112_7_gram386_left.bind (run row12112Orientation.signs 20 0xb273b263b372b321b1a5a1947283b563b2637263b372b172b36291626532b1326132513292712130) = box12112_7_gram387_run0 :=
  box12112_7_gram387_run0_eq

def box12112_7_gram387 : Tree 12 := .close 20 0xb273b263b372b321b1a5a1947283b563b2637263b372b172b36291626532b1326132513292712130
private theorem box12112_7_gram387_checked : box12112_7_gram387.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram386_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram387_run (by decide +kernel)

private def box12112_7_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram386_right.bind (run row12112Orientation.signs 32 0xb632b2a1a251325151bab1a5b563b263a1b2b372b172a152a2b1b321b1a5b563b263b372b172b321b1a57285b563b263b372a25175217285a19472837563b263b37291626532b1326132513292712130))).map Grid.toRows)
private def box12112_7_gram388_run0 : Option (Grid 12) := box12112_7_gram388_run0Rows.map Grid.ofRows
private theorem box12112_7_gram388_run0_eq : (box12112_7_gram386_right.bind (run row12112Orientation.signs 32 0xb632b2a1a251325151bab1a5b563b263a1b2b372b172a152a2b1b321b1a5b563b263b372b172b321b1a57285b563b263b372a25175217285a19472837563b263b37291626532b1326132513292712130)) = box12112_7_gram388_run0 := by decide +kernel

private def box12112_7_gram388_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram388_run0.bind (run row12112Orientation.signs 8 0xb632b2a1a251325151bab1a5b563b263))).map Grid.toRows)
private def box12112_7_gram388_run32 : Option (Grid 12) := box12112_7_gram388_run32Rows.map Grid.ofRows
private theorem box12112_7_gram388_run32_eq : (box12112_7_gram388_run0.bind (run row12112Orientation.signs 8 0xb632b2a1a251325151bab1a5b563b263)) = box12112_7_gram388_run32 := by decide +kernel

private theorem box12112_7_gram388_run : box12112_7_gram386_right.bind (run row12112Orientation.signs 40 0xb632b2a1a251325151bab1a5b563b263a1b2b372b172a152a2b1b321b1a5b563b263b372b172b321b1a57285b563b263b372a25175217285a19472837563b263b37291626532b1326132513292712130) = box12112_7_gram388_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0xb632b2a1a251325151bab1a5b563b263a1b2b372b172a152a2b1b321b1a5b563b263b372b172b321b1a57285b563b263b372a25175217285a19472837563b263b37291626532b1326132513292712130 box12112_7_gram388_run0_eq (box12112_7_gram388_run32_eq)

def box12112_7_gram388 : Tree 12 := .close 40 0xb632b2a1a251325151bab1a5b563b263a1b2b372b172a152a2b1b321b1a5b563b263b372b172b321b1a57285b563b263b372a25175217285a19472837563b263b37291626532b1326132513292712130
private theorem box12112_7_gram388_checked : box12112_7_gram388.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram386_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram388_run (by decide +kernel)

def box12112_7_gram386 : Tree 12 := .split 21 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b162b2637285 2 3 (62483031798634) box12112_7_gram387 box12112_7_gram388
private theorem box12112_7_gram386_checked : box12112_7_gram386.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram382_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram386_run box12112_7_gram386_left_eq box12112_7_gram386_right_eq box12112_7_gram387_checked box12112_7_gram388_checked

def box12112_7_gram382 : Tree 12 := .split 7 0x7563726351327683516265326132 2 8 (-134803401766389) box12112_7_gram383 box12112_7_gram386
private theorem box12112_7_gram382_checked : box12112_7_gram382.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram381_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram382_run box12112_7_gram382_left_eq box12112_7_gram382_right_eq box12112_7_gram383_checked box12112_7_gram386_checked

private def box12112_7_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram381_right.bind (run row12112Orientation.signs 32 0xb263b372b362b263b372b362b263b372b263b372b362b263b372b362b263b372b362b263b372b362b263b372b263b372b362b263b372b362b12072857563b26372635132b38751867683b8738163b0638653b36291625162653261326032))).map Grid.toRows)
private def box12112_7_gram389_run0 : Option (Grid 12) := box12112_7_gram389_run0Rows.map Grid.ofRows
private theorem box12112_7_gram389_run0_eq : (box12112_7_gram381_right.bind (run row12112Orientation.signs 32 0xb263b372b362b263b372b362b263b372b263b372b362b263b372b362b263b372b362b263b372b362b263b372b263b372b362b263b372b362b12072857563b26372635132b38751867683b8738163b0638653b36291625162653261326032)) = box12112_7_gram389_run0 := by decide +kernel

private def box12112_7_gram389_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram389_run0.bind (run row12112Orientation.signs 15 0xb263b372b362b263b372b362b263b372b263b372b362b263b372b362b263))).map Grid.toRows)
private def box12112_7_gram389_run32 : Option (Grid 12) := box12112_7_gram389_run32Rows.map Grid.ofRows
private theorem box12112_7_gram389_run32_eq : (box12112_7_gram389_run0.bind (run row12112Orientation.signs 15 0xb263b372b362b263b372b362b263b372b263b372b362b263b372b362b263)) = box12112_7_gram389_run32 := by decide +kernel

private theorem box12112_7_gram389_run : box12112_7_gram381_right.bind (run row12112Orientation.signs 47 0xb263b372b362b263b372b362b263b372b263b372b362b263b372b362b263b372b362b263b372b362b263b372b263b372b362b263b372b362b12072857563b26372635132b38751867683b8738163b0638653b36291625162653261326032) = box12112_7_gram389_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0xb263b372b362b263b372b362b263b372b263b372b362b263b372b362b263b372b362b263b372b362b263b372b263b372b362b263b372b362b12072857563b26372635132b38751867683b8738163b0638653b36291625162653261326032 box12112_7_gram389_run0_eq (box12112_7_gram389_run32_eq)

private def box12112_7_gram389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram389_run32 0 0 2 8 (-134803401766389) false).map Grid.toRows)
private def box12112_7_gram389_left : Option (Grid 12) := box12112_7_gram389_leftRows.map Grid.ofRows
private theorem box12112_7_gram389_left_eq : splitChild? row12112Orientation.signs box12112_7_gram389_run32 0 0 2 8 (-134803401766389) false = box12112_7_gram389_left := by decide +kernel

private def box12112_7_gram389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram389_run32 0 0 2 8 (-134803401766389) true).map Grid.toRows)
private def box12112_7_gram389_right : Option (Grid 12) := box12112_7_gram389_rightRows.map Grid.ofRows
private theorem box12112_7_gram389_right_eq : splitChild? row12112Orientation.signs box12112_7_gram389_run32 0 0 2 8 (-134803401766389) true = box12112_7_gram389_right := by decide +kernel

private def box12112_7_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram389_left.bind (run row12112Orientation.signs 18 0xb263b372b362b263b372b362b263b372b362b263b372b263b372b362b263b37272857283))).map Grid.toRows)
private def box12112_7_gram390_run0 : Option (Grid 12) := box12112_7_gram390_run0Rows.map Grid.ofRows
private theorem box12112_7_gram390_run0_eq : (box12112_7_gram389_left.bind (run row12112Orientation.signs 18 0xb263b372b362b263b372b362b263b372b362b263b372b263b372b362b263b37272857283)) = box12112_7_gram390_run0 := by decide +kernel

private theorem box12112_7_gram390_run : box12112_7_gram389_left.bind (run row12112Orientation.signs 18 0xb263b372b362b263b372b362b263b372b362b263b372b263b372b362b263b37272857283) = box12112_7_gram390_run0 :=
  box12112_7_gram390_run0_eq

private def box12112_7_gram390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram390_run0 0 0 2 3 (62483031798634) false).map Grid.toRows)
private def box12112_7_gram390_left : Option (Grid 12) := box12112_7_gram390_leftRows.map Grid.ofRows
private theorem box12112_7_gram390_left_eq : splitChild? row12112Orientation.signs box12112_7_gram390_run0 0 0 2 3 (62483031798634) false = box12112_7_gram390_left := by decide +kernel

private def box12112_7_gram390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram390_run0 0 0 2 3 (62483031798634) true).map Grid.toRows)
private def box12112_7_gram390_right : Option (Grid 12) := box12112_7_gram390_rightRows.map Grid.ofRows
private theorem box12112_7_gram390_right_eq : splitChild? row12112Orientation.signs box12112_7_gram390_run0 0 0 2 3 (62483031798634) true = box12112_7_gram390_right := by decide +kernel

private def box12112_7_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram390_left.bind (run row12112Orientation.signs 27 0xb1626132b27161b721b7b1a57285a194b58372837183b873b5637563b263b372b172b362916281527632653281327132613251322130))).map Grid.toRows)
private def box12112_7_gram391_run0 : Option (Grid 12) := box12112_7_gram391_run0Rows.map Grid.ofRows
private theorem box12112_7_gram391_run0_eq : (box12112_7_gram390_left.bind (run row12112Orientation.signs 27 0xb1626132b27161b721b7b1a57285a194b58372837183b873b5637563b263b372b172b362916281527632653281327132613251322130)) = box12112_7_gram391_run0 := by decide +kernel

private theorem box12112_7_gram391_run : box12112_7_gram390_left.bind (run row12112Orientation.signs 27 0xb1626132b27161b721b7b1a57285a194b58372837183b873b5637563b263b372b172b362916281527632653281327132613251322130) = box12112_7_gram391_run0 :=
  box12112_7_gram391_run0_eq

def box12112_7_gram391 : Tree 12 := .close 27 0xb1626132b27161b721b7b1a57285a194b58372837183b873b5637563b263b372b172b362916281527632653281327132613251322130
private theorem box12112_7_gram391_checked : box12112_7_gram391.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram390_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram391_run (by decide +kernel)

private def box12112_7_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram390_right.bind (run row12112Orientation.signs 21 0x71b2b1a2a152a2b1a251b1a57285a1947183b5637563b263b172b3629162815265328132613251322130))).map Grid.toRows)
private def box12112_7_gram392_run0 : Option (Grid 12) := box12112_7_gram392_run0Rows.map Grid.ofRows
private theorem box12112_7_gram392_run0_eq : (box12112_7_gram390_right.bind (run row12112Orientation.signs 21 0x71b2b1a2a152a2b1a251b1a57285a1947183b5637563b263b172b3629162815265328132613251322130)) = box12112_7_gram392_run0 := by decide +kernel

private theorem box12112_7_gram392_run : box12112_7_gram390_right.bind (run row12112Orientation.signs 21 0x71b2b1a2a152a2b1a251b1a57285a1947183b5637563b263b172b3629162815265328132613251322130) = box12112_7_gram392_run0 :=
  box12112_7_gram392_run0_eq

def box12112_7_gram392 : Tree 12 := .close 21 0x71b2b1a2a152a2b1a251b1a57285a1947183b5637563b263b172b3629162815265328132613251322130
private theorem box12112_7_gram392_checked : box12112_7_gram392.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram390_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram392_run (by decide +kernel)

def box12112_7_gram390 : Tree 12 := .split 18 0xb263b372b362b263b372b362b263b372b362b263b372b263b372b362b263b37272857283 2 3 (62483031798634) box12112_7_gram391 box12112_7_gram392
private theorem box12112_7_gram390_checked : box12112_7_gram390.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram389_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram390_run box12112_7_gram390_left_eq box12112_7_gram390_right_eq box12112_7_gram391_checked box12112_7_gram392_checked

private def box12112_7_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram389_right.bind (run row12112Orientation.signs 32 0x51bab1a4a194b563b372b1729172a152b43271324391a941a2b8429793b6a8b542a5728572b3b873b5637563b26376b2b3729172b962b3629362a15271329271a2b8a8b5728572b3b873b5637563b263b372b362728576b37563b2637263b372b362728576b3b2637263b372b36275b8728576b3b873b563b2637263b372b36275b8728576b3b873b563b2637263b372b36275b8728576b3b873b563b263b372b36275b8b873b563b263b372b362b263b372b362b263b372b3627285b263b372b362))).map Grid.toRows)
private def box12112_7_gram393_run0 : Option (Grid 12) := box12112_7_gram393_run0Rows.map Grid.ofRows
private theorem box12112_7_gram393_run0_eq : (box12112_7_gram389_right.bind (run row12112Orientation.signs 32 0x51bab1a4a194b563b372b1729172a152b43271324391a941a2b8429793b6a8b542a5728572b3b873b5637563b26376b2b3729172b962b3629362a15271329271a2b8a8b5728572b3b873b5637563b263b372b362728576b37563b2637263b372b362728576b3b2637263b372b36275b8728576b3b873b563b2637263b372b36275b8728576b3b873b563b2637263b372b36275b8728576b3b873b563b263b372b36275b8b873b563b263b372b362b263b372b362b263b372b3627285b263b372b362)) = box12112_7_gram393_run0 := by decide +kernel

private def box12112_7_gram393_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram393_run0.bind (run row12112Orientation.signs 32 0x51bab1a4a194b563b372b1729172a152b43271324391a941a2b8429793b6a8b542a5728572b3b873b5637563b26376b2b3729172b962b3629362a15271329271a2b8a8b5728572b3b873b5637563b263b372b362728576b37563b2637263b372b362728576b3b2637263b372b36275b8728576b3b873b563b2637263b372b36275b8))).map Grid.toRows)
private def box12112_7_gram393_run32 : Option (Grid 12) := box12112_7_gram393_run32Rows.map Grid.ofRows
private theorem box12112_7_gram393_run32_eq : (box12112_7_gram393_run0.bind (run row12112Orientation.signs 32 0x51bab1a4a194b563b372b1729172a152b43271324391a941a2b8429793b6a8b542a5728572b3b873b5637563b26376b2b3729172b962b3629362a15271329271a2b8a8b5728572b3b873b5637563b263b372b362728576b37563b2637263b372b362728576b3b2637263b372b36275b8728576b3b873b563b2637263b372b36275b8)) = box12112_7_gram393_run32 := by decide +kernel

private def box12112_7_gram393_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram393_run32.bind (run row12112Orientation.signs 32 0x51bab1a4a194b563b372b1729172a152b43271324391a941a2b8429793b6a8b542a5728572b3b873b5637563b26376b2b3729172b962b3629362a15271329271a2b8))).map Grid.toRows)
private def box12112_7_gram393_run64 : Option (Grid 12) := box12112_7_gram393_run64Rows.map Grid.ofRows
private theorem box12112_7_gram393_run64_eq : (box12112_7_gram393_run32.bind (run row12112Orientation.signs 32 0x51bab1a4a194b563b372b1729172a152b43271324391a941a2b8429793b6a8b542a5728572b3b873b5637563b26376b2b3729172b962b3629362a15271329271a2b8)) = box12112_7_gram393_run64 := by decide +kernel

private def box12112_7_gram393_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram393_run64.bind (run row12112Orientation.signs 1 0x51ba))).map Grid.toRows)
private def box12112_7_gram393_run96 : Option (Grid 12) := box12112_7_gram393_run96Rows.map Grid.ofRows
private theorem box12112_7_gram393_run96_eq : (box12112_7_gram393_run64.bind (run row12112Orientation.signs 1 0x51ba)) = box12112_7_gram393_run96 := by decide +kernel

private theorem box12112_7_gram393_run : box12112_7_gram389_right.bind (run row12112Orientation.signs 97 0x51bab1a4a194b563b372b1729172a152b43271324391a941a2b8429793b6a8b542a5728572b3b873b5637563b26376b2b3729172b962b3629362a15271329271a2b8a8b5728572b3b873b5637563b263b372b362728576b37563b2637263b372b362728576b3b2637263b372b36275b8728576b3b873b563b2637263b372b36275b8728576b3b873b563b2637263b372b36275b8728576b3b873b563b263b372b36275b8b873b563b263b372b362b263b372b362b263b372b3627285b263b372b362) = box12112_7_gram393_run96 :=
  run_from_eq row12112Orientation.signs 32 65 0x51bab1a4a194b563b372b1729172a152b43271324391a941a2b8429793b6a8b542a5728572b3b873b5637563b26376b2b3729172b962b3629362a15271329271a2b8a8b5728572b3b873b5637563b263b372b362728576b37563b2637263b372b362728576b3b2637263b372b36275b8728576b3b873b563b2637263b372b36275b8728576b3b873b563b2637263b372b36275b8728576b3b873b563b263b372b36275b8b873b563b263b372b362b263b372b362b263b372b3627285b263b372b362 box12112_7_gram393_run0_eq (run_from_eq row12112Orientation.signs 32 33 0x51bab1a4a194b563b372b1729172a152b43271324391a941a2b8429793b6a8b542a5728572b3b873b5637563b26376b2b3729172b962b3629362a15271329271a2b8a8b5728572b3b873b5637563b263b372b362728576b37563b2637263b372b362728576b3b2637263b372b36275b8728576b3b873b563b2637263b372b36275b8 box12112_7_gram393_run32_eq (run_from_eq row12112Orientation.signs 32 1 0x51bab1a4a194b563b372b1729172a152b43271324391a941a2b8429793b6a8b542a5728572b3b873b5637563b26376b2b3729172b962b3629362a15271329271a2b8 box12112_7_gram393_run64_eq (box12112_7_gram393_run96_eq)))

private def box12112_7_gram393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram393_run96 0 0 2 3 (64903987122653) false).map Grid.toRows)
private def box12112_7_gram393_left : Option (Grid 12) := box12112_7_gram393_leftRows.map Grid.ofRows
private theorem box12112_7_gram393_left_eq : splitChild? row12112Orientation.signs box12112_7_gram393_run96 0 0 2 3 (64903987122653) false = box12112_7_gram393_left := by decide +kernel

private def box12112_7_gram393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram393_run96 0 0 2 3 (64903987122653) true).map Grid.toRows)
private def box12112_7_gram393_right : Option (Grid 12) := box12112_7_gram393_rightRows.map Grid.ofRows
private theorem box12112_7_gram393_right_eq : splitChild? row12112Orientation.signs box12112_7_gram393_run96 0 0 2 3 (64903987122653) true = box12112_7_gram393_right := by decide +kernel

private def box12112_7_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram393_left.bind (run row12112Orientation.signs 1 0x5231))).map Grid.toRows)
private def box12112_7_gram394_run0 : Option (Grid 12) := box12112_7_gram394_run0Rows.map Grid.ofRows
private theorem box12112_7_gram394_run0_eq : (box12112_7_gram393_left.bind (run row12112Orientation.signs 1 0x5231)) = box12112_7_gram394_run0 := by decide +kernel

private theorem box12112_7_gram394_run : box12112_7_gram393_left.bind (run row12112Orientation.signs 1 0x5231) = box12112_7_gram394_run0 :=
  box12112_7_gram394_run0_eq

def box12112_7_gram394 : Tree 12 := .close 1 0x5231
private theorem box12112_7_gram394_checked : box12112_7_gram394.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram393_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram394_run (by decide +kernel)

private def box12112_7_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram393_right.bind (run row12112Orientation.signs 3 0xa2b1a2512130))).map Grid.toRows)
private def box12112_7_gram395_run0 : Option (Grid 12) := box12112_7_gram395_run0Rows.map Grid.ofRows
private theorem box12112_7_gram395_run0_eq : (box12112_7_gram393_right.bind (run row12112Orientation.signs 3 0xa2b1a2512130)) = box12112_7_gram395_run0 := by decide +kernel

private theorem box12112_7_gram395_run : box12112_7_gram393_right.bind (run row12112Orientation.signs 3 0xa2b1a2512130) = box12112_7_gram395_run0 :=
  box12112_7_gram395_run0_eq

def box12112_7_gram395 : Tree 12 := .close 3 0xa2b1a2512130
private theorem box12112_7_gram395_checked : box12112_7_gram395.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram393_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram395_run (by decide +kernel)

def box12112_7_gram393 : Tree 12 := .split 97 0x51bab1a4a194b563b372b1729172a152b43271324391a941a2b8429793b6a8b542a5728572b3b873b5637563b26376b2b3729172b962b3629362a15271329271a2b8a8b5728572b3b873b5637563b263b372b362728576b37563b2637263b372b362728576b3b2637263b372b36275b8728576b3b873b563b2637263b372b36275b8728576b3b873b563b2637263b372b36275b8728576b3b873b563b263b372b36275b8b873b563b263b372b362b263b372b362b263b372b3627285b263b372b362 2 3 (64903987122653) box12112_7_gram394 box12112_7_gram395
private theorem box12112_7_gram393_checked : box12112_7_gram393.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram389_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram393_run box12112_7_gram393_left_eq box12112_7_gram393_right_eq box12112_7_gram394_checked box12112_7_gram395_checked

def box12112_7_gram389 : Tree 12 := .split 47 0xb263b372b362b263b372b362b263b372b263b372b362b263b372b362b263b372b362b263b372b362b263b372b263b372b362b263b372b362b12072857563b26372635132b38751867683b8738163b0638653b36291625162653261326032 2 8 (-134803401766389) box12112_7_gram390 box12112_7_gram393
private theorem box12112_7_gram389_checked : box12112_7_gram389.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram381_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram389_run box12112_7_gram389_left_eq box12112_7_gram389_right_eq box12112_7_gram390_checked box12112_7_gram393_checked

def box12112_7_gram381 : Tree 12 := .split 5 0x92717283b26372302130 3 6 (84636757684777) box12112_7_gram382 box12112_7_gram389
private theorem box12112_7_gram381_checked : box12112_7_gram381.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram377_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram381_run box12112_7_gram381_left_eq box12112_7_gram381_right_eq box12112_7_gram382_checked box12112_7_gram389_checked

def box12112_7_gram377 : Tree 12 := .split 1 0x6582 2 3 (47444141232409) box12112_7_gram378 box12112_7_gram381
private theorem box12112_7_gram377_checked : box12112_7_gram377.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram365_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram377_run box12112_7_gram377_left_eq box12112_7_gram377_right_eq box12112_7_gram378_checked box12112_7_gram381_checked

def box12112_7_gram365 : Tree 12 := .split 1 0x6130 2 8 (-158290810099674) box12112_7_gram366 box12112_7_gram377
theorem box12112_7_gram365_checked : box12112_7_gram365.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram307_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram365_run box12112_7_gram365_left_eq box12112_7_gram365_right_eq box12112_7_gram366_checked box12112_7_gram377_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
