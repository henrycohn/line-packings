module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box03.Bounds

/-! # Gram checks for row 12112 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_3_gram280_run : box12112_3_gram262_right.bind (run row12112Orientation.signs 0 0x0) = box12112_3_gram262_right :=
  run_from_zero row12112Orientation.signs 0 box12112_3_gram262_right

private def box12112_3_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram262_right 0 0 2 3 (46295951994433) false).map Grid.toRows)
private def box12112_3_gram280_left : Option (Grid 12) := box12112_3_gram280_leftRows.map Grid.ofRows
private theorem box12112_3_gram280_left_eq : splitChild? row12112Orientation.signs box12112_3_gram262_right 0 0 2 3 (46295951994433) false = box12112_3_gram280_left := by decide +kernel

private def box12112_3_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram262_right 0 0 2 3 (46295951994433) true).map Grid.toRows)
private def box12112_3_gram280_right : Option (Grid 12) := box12112_3_gram280_rightRows.map Grid.ofRows
private theorem box12112_3_gram280_right_eq : splitChild? row12112Orientation.signs box12112_3_gram262_right 0 0 2 3 (46295951994433) true = box12112_3_gram280_right := by decide +kernel

private def box12112_3_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram280_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_3_gram281_run0 : Option (Grid 12) := box12112_3_gram281_run0Rows.map Grid.ofRows
private theorem box12112_3_gram281_run0_eq : (box12112_3_gram280_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_3_gram281_run0 := by decide +kernel

private theorem box12112_3_gram281_run : box12112_3_gram280_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_3_gram281_run0 :=
  box12112_3_gram281_run0_eq

private def box12112_3_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram281_run0 0 0 3 6 (34890056494875) false).map Grid.toRows)
private def box12112_3_gram281_left : Option (Grid 12) := box12112_3_gram281_leftRows.map Grid.ofRows
private theorem box12112_3_gram281_left_eq : splitChild? row12112Orientation.signs box12112_3_gram281_run0 0 0 3 6 (34890056494875) false = box12112_3_gram281_left := by decide +kernel

private def box12112_3_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram281_run0 0 0 3 6 (34890056494875) true).map Grid.toRows)
private def box12112_3_gram281_right : Option (Grid 12) := box12112_3_gram281_rightRows.map Grid.ofRows
private theorem box12112_3_gram281_right_eq : splitChild? row12112Orientation.signs box12112_3_gram281_run0 0 0 3 6 (34890056494875) true = box12112_3_gram281_right := by decide +kernel

private def box12112_3_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram281_left.bind (run row12112Orientation.signs 8 0x75637683b26351635162653261326032))).map Grid.toRows)
private def box12112_3_gram282_run0 : Option (Grid 12) := box12112_3_gram282_run0Rows.map Grid.ofRows
private theorem box12112_3_gram282_run0_eq : (box12112_3_gram281_left.bind (run row12112Orientation.signs 8 0x75637683b26351635162653261326032)) = box12112_3_gram282_run0 := by decide +kernel

private theorem box12112_3_gram282_run : box12112_3_gram281_left.bind (run row12112Orientation.signs 8 0x75637683b26351635162653261326032) = box12112_3_gram282_run0 :=
  box12112_3_gram282_run0_eq

private def box12112_3_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram282_run0 0 0 2 8 (-133535555458156) false).map Grid.toRows)
private def box12112_3_gram282_left : Option (Grid 12) := box12112_3_gram282_leftRows.map Grid.ofRows
private theorem box12112_3_gram282_left_eq : splitChild? row12112Orientation.signs box12112_3_gram282_run0 0 0 2 8 (-133535555458156) false = box12112_3_gram282_left := by decide +kernel

private def box12112_3_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram282_run0 0 0 2 8 (-133535555458156) true).map Grid.toRows)
private def box12112_3_gram282_right : Option (Grid 12) := box12112_3_gram282_rightRows.map Grid.ofRows
private theorem box12112_3_gram282_right_eq : splitChild? row12112Orientation.signs box12112_3_gram282_run0 0 0 2 8 (-133535555458156) true = box12112_3_gram282_right := by decide +kernel

private def box12112_3_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram282_left.bind (run row12112Orientation.signs 2 0xa2857285))).map Grid.toRows)
private def box12112_3_gram283_run0 : Option (Grid 12) := box12112_3_gram283_run0Rows.map Grid.ofRows
private theorem box12112_3_gram283_run0_eq : (box12112_3_gram282_left.bind (run row12112Orientation.signs 2 0xa2857285)) = box12112_3_gram283_run0 := by decide +kernel

private theorem box12112_3_gram283_run : box12112_3_gram282_left.bind (run row12112Orientation.signs 2 0xa2857285) = box12112_3_gram283_run0 :=
  box12112_3_gram283_run0_eq

private def box12112_3_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram283_run0 0 0 2 3 (30756420814440) false).map Grid.toRows)
private def box12112_3_gram283_left : Option (Grid 12) := box12112_3_gram283_leftRows.map Grid.ofRows
private theorem box12112_3_gram283_left_eq : splitChild? row12112Orientation.signs box12112_3_gram283_run0 0 0 2 3 (30756420814440) false = box12112_3_gram283_left := by decide +kernel

private def box12112_3_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram283_run0 0 0 2 3 (30756420814440) true).map Grid.toRows)
private def box12112_3_gram283_right : Option (Grid 12) := box12112_3_gram283_rightRows.map Grid.ofRows
private theorem box12112_3_gram283_right_eq : splitChild? row12112Orientation.signs box12112_3_gram283_run0 0 0 2 3 (30756420814440) true = box12112_3_gram283_right := by decide +kernel

private def box12112_3_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram283_left.bind (run row12112Orientation.signs 32 0xb1a5b132a132a341a187a8b5a7b5a3b5b873b56343b2b37275326532813251324251b13054baa3b65386b863b563b2638163b063b372863242107283b263516386526532613251322130))).map Grid.toRows)
private def box12112_3_gram284_run0 : Option (Grid 12) := box12112_3_gram284_run0Rows.map Grid.ofRows
private theorem box12112_3_gram284_run0_eq : (box12112_3_gram283_left.bind (run row12112Orientation.signs 32 0xb1a5b132a132a341a187a8b5a7b5a3b5b873b56343b2b37275326532813251324251b13054baa3b65386b863b563b2638163b063b372863242107283b263516386526532613251322130)) = box12112_3_gram284_run0 := by decide +kernel

private def box12112_3_gram284_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram284_run0.bind (run row12112Orientation.signs 5 0xb1a5b132a132a341a187))).map Grid.toRows)
private def box12112_3_gram284_run32 : Option (Grid 12) := box12112_3_gram284_run32Rows.map Grid.ofRows
private theorem box12112_3_gram284_run32_eq : (box12112_3_gram284_run0.bind (run row12112Orientation.signs 5 0xb1a5b132a132a341a187)) = box12112_3_gram284_run32 := by decide +kernel

private theorem box12112_3_gram284_run : box12112_3_gram283_left.bind (run row12112Orientation.signs 37 0xb1a5b132a132a341a187a8b5a7b5a3b5b873b56343b2b37275326532813251324251b13054baa3b65386b863b563b2638163b063b372863242107283b263516386526532613251322130) = box12112_3_gram284_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0xb1a5b132a132a341a187a8b5a7b5a3b5b873b56343b2b37275326532813251324251b13054baa3b65386b863b563b2638163b063b372863242107283b263516386526532613251322130 box12112_3_gram284_run0_eq (box12112_3_gram284_run32_eq)

def box12112_3_gram284 : Tree 12 := .close 37 0xb1a5b132a132a341a187a8b5a7b5a3b5b873b56343b2b37275326532813251324251b13054baa3b65386b863b563b2638163b063b372863242107283b263516386526532613251322130
private theorem box12112_3_gram284_checked : box12112_3_gram284.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram283_left = true :=
  Tree.checkToFrom_close_eq box12112_3_gram284_run (by decide +kernel)

private def box12112_3_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram283_right.bind (run row12112Orientation.signs 32 0xb1a4b4a2a152a2b142b1425154bab1a5a152b132a2b1b1a5a194b563b263b3729172b13271327285b263b37275327285b263b37275327285b263b3727532728575327521728575217283b162653251322130))).map Grid.toRows)
private def box12112_3_gram285_run0 : Option (Grid 12) := box12112_3_gram285_run0Rows.map Grid.ofRows
private theorem box12112_3_gram285_run0_eq : (box12112_3_gram283_right.bind (run row12112Orientation.signs 32 0xb1a4b4a2a152a2b142b1425154bab1a5a152b132a2b1b1a5a194b563b263b3729172b13271327285b263b37275327285b263b37275327285b263b3727532728575327521728575217283b162653251322130)) = box12112_3_gram285_run0 := by decide +kernel

private def box12112_3_gram285_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram285_run0.bind (run row12112Orientation.signs 9 0xb1a4b4a2a152a2b142b1425154bab1a5a152))).map Grid.toRows)
private def box12112_3_gram285_run32 : Option (Grid 12) := box12112_3_gram285_run32Rows.map Grid.ofRows
private theorem box12112_3_gram285_run32_eq : (box12112_3_gram285_run0.bind (run row12112Orientation.signs 9 0xb1a4b4a2a152a2b142b1425154bab1a5a152)) = box12112_3_gram285_run32 := by decide +kernel

private theorem box12112_3_gram285_run : box12112_3_gram283_right.bind (run row12112Orientation.signs 41 0xb1a4b4a2a152a2b142b1425154bab1a5a152b132a2b1b1a5a194b563b263b3729172b13271327285b263b37275327285b263b37275327285b263b3727532728575327521728575217283b162653251322130) = box12112_3_gram285_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0xb1a4b4a2a152a2b142b1425154bab1a5a152b132a2b1b1a5a194b563b263b3729172b13271327285b263b37275327285b263b37275327285b263b3727532728575327521728575217283b162653251322130 box12112_3_gram285_run0_eq (box12112_3_gram285_run32_eq)

def box12112_3_gram285 : Tree 12 := .close 41 0xb1a4b4a2a152a2b142b1425154bab1a5a152b132a2b1b1a5a194b563b263b3729172b13271327285b263b37275327285b263b37275327285b263b3727532728575327521728575217283b162653251322130
private theorem box12112_3_gram285_checked : box12112_3_gram285.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram283_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram285_run (by decide +kernel)

def box12112_3_gram283 : Tree 12 := .split 2 0xa2857285 2 3 (30756420814440) box12112_3_gram284 box12112_3_gram285
private theorem box12112_3_gram283_checked : box12112_3_gram283.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram282_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram283_run box12112_3_gram283_left_eq box12112_3_gram283_right_eq box12112_3_gram284_checked box12112_3_gram285_checked

private def box12112_3_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram282_right.bind (run row12112Orientation.signs 32 0x21a521a3a163a253a6b2a352a231a310a0b8a187a8b5a7b5a3b5b873b5637563b263b063a052b8327532b3875386a385a285a26576b3b873b2635082b832b387a8b5b873b863b563b2635063b372653281325132538672838163863272858652))).map Grid.toRows)
private def box12112_3_gram286_run0 : Option (Grid 12) := box12112_3_gram286_run0Rows.map Grid.ofRows
private theorem box12112_3_gram286_run0_eq : (box12112_3_gram282_right.bind (run row12112Orientation.signs 32 0x21a521a3a163a253a6b2a352a231a310a0b8a187a8b5a7b5a3b5b873b5637563b263b063a052b8327532b3875386a385a285a26576b3b873b2635082b832b387a8b5b873b863b563b2635063b372653281325132538672838163863272858652)) = box12112_3_gram286_run0 := by decide +kernel

private def box12112_3_gram286_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram286_run0.bind (run row12112Orientation.signs 16 0x21a521a3a163a253a6b2a352a231a310a0b8a187a8b5a7b5a3b5b873b5637563))).map Grid.toRows)
private def box12112_3_gram286_run32 : Option (Grid 12) := box12112_3_gram286_run32Rows.map Grid.ofRows
private theorem box12112_3_gram286_run32_eq : (box12112_3_gram286_run0.bind (run row12112Orientation.signs 16 0x21a521a3a163a253a6b2a352a231a310a0b8a187a8b5a7b5a3b5b873b5637563)) = box12112_3_gram286_run32 := by decide +kernel

private theorem box12112_3_gram286_run : box12112_3_gram282_right.bind (run row12112Orientation.signs 48 0x21a521a3a163a253a6b2a352a231a310a0b8a187a8b5a7b5a3b5b873b5637563b263b063a052b8327532b3875386a385a285a26576b3b873b2635082b832b387a8b5b873b863b563b2635063b372653281325132538672838163863272858652) = box12112_3_gram286_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0x21a521a3a163a253a6b2a352a231a310a0b8a187a8b5a7b5a3b5b873b5637563b263b063a052b8327532b3875386a385a285a26576b3b873b2635082b832b387a8b5b873b863b563b2635063b372653281325132538672838163863272858652 box12112_3_gram286_run0_eq (box12112_3_gram286_run32_eq)

def box12112_3_gram286 : Tree 12 := .close 48 0x21a521a3a163a253a6b2a352a231a310a0b8a187a8b5a7b5a3b5b873b5637563b263b063a052b8327532b3875386a385a285a26576b3b873b2635082b832b387a8b5b873b863b563b2635063b372653281325132538672838163863272858652
private theorem box12112_3_gram286_checked : box12112_3_gram286.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram282_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram286_run (by decide +kernel)

def box12112_3_gram282 : Tree 12 := .split 8 0x75637683b26351635162653261326032 2 8 (-133535555458156) box12112_3_gram283 box12112_3_gram286
private theorem box12112_3_gram282_checked : box12112_3_gram282.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram281_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram282_run box12112_3_gram282_left_eq box12112_3_gram282_right_eq box12112_3_gram283_checked box12112_3_gram286_checked

private def box12112_3_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram281_right.bind (run row12112Orientation.signs 9 0x7285b16575637683b5635163516265326132))).map Grid.toRows)
private def box12112_3_gram287_run0 : Option (Grid 12) := box12112_3_gram287_run0Rows.map Grid.ofRows
private theorem box12112_3_gram287_run0_eq : (box12112_3_gram281_right.bind (run row12112Orientation.signs 9 0x7285b16575637683b5635163516265326132)) = box12112_3_gram287_run0 := by decide +kernel

private theorem box12112_3_gram287_run : box12112_3_gram281_right.bind (run row12112Orientation.signs 9 0x7285b16575637683b5635163516265326132) = box12112_3_gram287_run0 :=
  box12112_3_gram287_run0_eq

private def box12112_3_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram287_run0 0 0 2 8 (-133535555458156) false).map Grid.toRows)
private def box12112_3_gram287_left : Option (Grid 12) := box12112_3_gram287_leftRows.map Grid.ofRows
private theorem box12112_3_gram287_left_eq : splitChild? row12112Orientation.signs box12112_3_gram287_run0 0 0 2 8 (-133535555458156) false = box12112_3_gram287_left := by decide +kernel

private def box12112_3_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram287_run0 0 0 2 8 (-133535555458156) true).map Grid.toRows)
private def box12112_3_gram287_right : Option (Grid 12) := box12112_3_gram287_rightRows.map Grid.ofRows
private theorem box12112_3_gram287_right_eq : splitChild? row12112Orientation.signs box12112_3_gram287_run0 0 0 2 8 (-133535555458156) true = box12112_3_gram287_right := by decide +kernel

private def box12112_3_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram287_left.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b372b263b372a28572857283b263))).map Grid.toRows)
private def box12112_3_gram288_run0 : Option (Grid 12) := box12112_3_gram288_run0Rows.map Grid.ofRows
private theorem box12112_3_gram288_run0_eq : (box12112_3_gram287_left.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b372b263b372a28572857283b263)) = box12112_3_gram288_run0 := by decide +kernel

private theorem box12112_3_gram288_run : box12112_3_gram287_left.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b372b263b372a28572857283b263) = box12112_3_gram288_run0 :=
  box12112_3_gram288_run0_eq

private def box12112_3_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram288_run0 0 0 2 3 (30756420814440) false).map Grid.toRows)
private def box12112_3_gram288_left : Option (Grid 12) := box12112_3_gram288_leftRows.map Grid.ofRows
private theorem box12112_3_gram288_left_eq : splitChild? row12112Orientation.signs box12112_3_gram288_run0 0 0 2 3 (30756420814440) false = box12112_3_gram288_left := by decide +kernel

private def box12112_3_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram288_run0 0 0 2 3 (30756420814440) true).map Grid.toRows)
private def box12112_3_gram288_right : Option (Grid 12) := box12112_3_gram288_rightRows.map Grid.ofRows
private theorem box12112_3_gram288_right_eq : splitChild? row12112Orientation.signs box12112_3_gram288_run0 0 0 2 3 (30756420814440) true = box12112_3_gram288_right := by decide +kernel

private def box12112_3_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram288_left.bind (run row12112Orientation.signs 24 0x61a5a165a18281325132a6b8a2b8a8b5b873b5638163a6b2b372b362b83286327283b263b372b3628652653261322130))).map Grid.toRows)
private def box12112_3_gram289_run0 : Option (Grid 12) := box12112_3_gram289_run0Rows.map Grid.ofRows
private theorem box12112_3_gram289_run0_eq : (box12112_3_gram288_left.bind (run row12112Orientation.signs 24 0x61a5a165a18281325132a6b8a2b8a8b5b873b5638163a6b2b372b362b83286327283b263b372b3628652653261322130)) = box12112_3_gram289_run0 := by decide +kernel

private theorem box12112_3_gram289_run : box12112_3_gram288_left.bind (run row12112Orientation.signs 24 0x61a5a165a18281325132a6b8a2b8a8b5b873b5638163a6b2b372b362b83286327283b263b372b3628652653261322130) = box12112_3_gram289_run0 :=
  box12112_3_gram289_run0_eq

def box12112_3_gram289 : Tree 12 := .close 24 0x61a5a165a18281325132a6b8a2b8a8b5b873b5638163a6b2b372b362b83286327283b263b372b3628652653261322130
private theorem box12112_3_gram289_checked : box12112_3_gram289.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram288_left = true :=
  Tree.checkToFrom_close_eq box12112_3_gram289_run (by decide +kernel)

private def box12112_3_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram288_right.bind (run row12112Orientation.signs 32 0xb231b1a5a194b563b263b3729172a1527132a2b1b1a57285a194b563b263b37291727532b13271327285b263b37275327285b263b372753272857283b263b3727532653251322130))).map Grid.toRows)
private def box12112_3_gram290_run0 : Option (Grid 12) := box12112_3_gram290_run0Rows.map Grid.ofRows
private theorem box12112_3_gram290_run0_eq : (box12112_3_gram288_right.bind (run row12112Orientation.signs 32 0xb231b1a5a194b563b263b3729172a1527132a2b1b1a57285a194b563b263b37291727532b13271327285b263b37275327285b263b372753272857283b263b3727532653251322130)) = box12112_3_gram290_run0 := by decide +kernel

private def box12112_3_gram290_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram290_run0.bind (run row12112Orientation.signs 4 0xb231b1a5a194b563))).map Grid.toRows)
private def box12112_3_gram290_run32 : Option (Grid 12) := box12112_3_gram290_run32Rows.map Grid.ofRows
private theorem box12112_3_gram290_run32_eq : (box12112_3_gram290_run0.bind (run row12112Orientation.signs 4 0xb231b1a5a194b563)) = box12112_3_gram290_run32 := by decide +kernel

private theorem box12112_3_gram290_run : box12112_3_gram288_right.bind (run row12112Orientation.signs 36 0xb231b1a5a194b563b263b3729172a1527132a2b1b1a57285a194b563b263b37291727532b13271327285b263b37275327285b263b372753272857283b263b3727532653251322130) = box12112_3_gram290_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0xb231b1a5a194b563b263b3729172a1527132a2b1b1a57285a194b563b263b37291727532b13271327285b263b37275327285b263b372753272857283b263b3727532653251322130 box12112_3_gram290_run0_eq (box12112_3_gram290_run32_eq)

def box12112_3_gram290 : Tree 12 := .close 36 0xb231b1a5a194b563b263b3729172a1527132a2b1b1a57285a194b563b263b37291727532b13271327285b263b37275327285b263b372753272857283b263b3727532653251322130
private theorem box12112_3_gram290_checked : box12112_3_gram290.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram288_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram290_run (by decide +kernel)

def box12112_3_gram288 : Tree 12 := .split 12 0xb263b372b263b372b263b372b263b372a28572857283b263 2 3 (30756420814440) box12112_3_gram289 box12112_3_gram290
private theorem box12112_3_gram288_checked : box12112_3_gram288.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram287_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram288_run box12112_3_gram288_left_eq box12112_3_gram288_right_eq box12112_3_gram289_checked box12112_3_gram290_checked

private def box12112_3_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram287_right.bind (run row12112Orientation.signs 22 0xb1a5b563a152b13251322130a2b8b38753863286a8b5b873b863b563b263b37286327283b263726363828652))).map Grid.toRows)
private def box12112_3_gram291_run0 : Option (Grid 12) := box12112_3_gram291_run0Rows.map Grid.ofRows
private theorem box12112_3_gram291_run0_eq : (box12112_3_gram287_right.bind (run row12112Orientation.signs 22 0xb1a5b563a152b13251322130a2b8b38753863286a8b5b873b863b563b263b37286327283b263726363828652)) = box12112_3_gram291_run0 := by decide +kernel

private theorem box12112_3_gram291_run : box12112_3_gram287_right.bind (run row12112Orientation.signs 22 0xb1a5b563a152b13251322130a2b8b38753863286a8b5b873b863b563b263b37286327283b263726363828652) = box12112_3_gram291_run0 :=
  box12112_3_gram291_run0_eq

def box12112_3_gram291 : Tree 12 := .close 22 0xb1a5b563a152b13251322130a2b8b38753863286a8b5b873b863b563b263b37286327283b263726363828652
private theorem box12112_3_gram291_checked : box12112_3_gram291.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram287_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram291_run (by decide +kernel)

def box12112_3_gram287 : Tree 12 := .split 9 0x7285b16575637683b5635163516265326132 2 8 (-133535555458156) box12112_3_gram288 box12112_3_gram291
private theorem box12112_3_gram287_checked : box12112_3_gram287.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram281_right = true :=
  Tree.checkToFrom_split_eq box12112_3_gram287_run box12112_3_gram287_left_eq box12112_3_gram287_right_eq box12112_3_gram288_checked box12112_3_gram291_checked

def box12112_3_gram281 : Tree 12 := .split 1 0x2130 3 6 (34890056494875) box12112_3_gram282 box12112_3_gram287
private theorem box12112_3_gram281_checked : box12112_3_gram281.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram280_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram281_run box12112_3_gram281_left_eq box12112_3_gram281_right_eq box12112_3_gram282_checked box12112_3_gram287_checked

private def box12112_3_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram280_right.bind (run row12112Orientation.signs 7 0x5132512072835063653260322130))).map Grid.toRows)
private def box12112_3_gram292_run0 : Option (Grid 12) := box12112_3_gram292_run0Rows.map Grid.ofRows
private theorem box12112_3_gram292_run0_eq : (box12112_3_gram280_right.bind (run row12112Orientation.signs 7 0x5132512072835063653260322130)) = box12112_3_gram292_run0 := by decide +kernel

private theorem box12112_3_gram292_run : box12112_3_gram280_right.bind (run row12112Orientation.signs 7 0x5132512072835063653260322130) = box12112_3_gram292_run0 :=
  box12112_3_gram292_run0_eq

private def box12112_3_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram292_run0 0 0 3 6 (34890056494875) false).map Grid.toRows)
private def box12112_3_gram292_left : Option (Grid 12) := box12112_3_gram292_leftRows.map Grid.ofRows
private theorem box12112_3_gram292_left_eq : splitChild? row12112Orientation.signs box12112_3_gram292_run0 0 0 3 6 (34890056494875) false = box12112_3_gram292_left := by decide +kernel

private def box12112_3_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram292_run0 0 0 3 6 (34890056494875) true).map Grid.toRows)
private def box12112_3_gram292_right : Option (Grid 12) := box12112_3_gram292_rightRows.map Grid.ofRows
private theorem box12112_3_gram292_right_eq : splitChild? row12112Orientation.signs box12112_3_gram292_run0 0 0 3 6 (34890056494875) true = box12112_3_gram292_right := by decide +kernel

private def box12112_3_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram292_left.bind (run row12112Orientation.signs 3 0xb162b2636132))).map Grid.toRows)
private def box12112_3_gram293_run0 : Option (Grid 12) := box12112_3_gram293_run0Rows.map Grid.ofRows
private theorem box12112_3_gram293_run0_eq : (box12112_3_gram292_left.bind (run row12112Orientation.signs 3 0xb162b2636132)) = box12112_3_gram293_run0 := by decide +kernel

private theorem box12112_3_gram293_run : box12112_3_gram292_left.bind (run row12112Orientation.signs 3 0xb162b2636132) = box12112_3_gram293_run0 :=
  box12112_3_gram293_run0_eq

private def box12112_3_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram293_run0 0 0 2 8 (-133535555458156) false).map Grid.toRows)
private def box12112_3_gram293_left : Option (Grid 12) := box12112_3_gram293_leftRows.map Grid.ofRows
private theorem box12112_3_gram293_left_eq : splitChild? row12112Orientation.signs box12112_3_gram293_run0 0 0 2 8 (-133535555458156) false = box12112_3_gram293_left := by decide +kernel

private def box12112_3_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram293_run0 0 0 2 8 (-133535555458156) true).map Grid.toRows)
private def box12112_3_gram293_right : Option (Grid 12) := box12112_3_gram293_rightRows.map Grid.ofRows
private theorem box12112_3_gram293_right_eq : splitChild? row12112Orientation.signs box12112_3_gram293_run0 0 0 2 8 (-133535555458156) true = box12112_3_gram293_right := by decide +kernel

private def box12112_3_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram293_left.bind (run row12112Orientation.signs 5 0x72857521728575217283))).map Grid.toRows)
private def box12112_3_gram294_run0 : Option (Grid 12) := box12112_3_gram294_run0Rows.map Grid.ofRows
private theorem box12112_3_gram294_run0_eq : (box12112_3_gram293_left.bind (run row12112Orientation.signs 5 0x72857521728575217283)) = box12112_3_gram294_run0 := by decide +kernel

private theorem box12112_3_gram294_run : box12112_3_gram293_left.bind (run row12112Orientation.signs 5 0x72857521728575217283) = box12112_3_gram294_run0 :=
  box12112_3_gram294_run0_eq

private def box12112_3_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram294_run0 0 0 2 3 (61835483174425) false).map Grid.toRows)
private def box12112_3_gram294_left : Option (Grid 12) := box12112_3_gram294_leftRows.map Grid.ofRows
private theorem box12112_3_gram294_left_eq : splitChild? row12112Orientation.signs box12112_3_gram294_run0 0 0 2 3 (61835483174425) false = box12112_3_gram294_left := by decide +kernel

private def box12112_3_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram294_run0 0 0 2 3 (61835483174425) true).map Grid.toRows)
private def box12112_3_gram294_right : Option (Grid 12) := box12112_3_gram294_rightRows.map Grid.ofRows
private theorem box12112_3_gram294_right_eq : splitChild? row12112Orientation.signs box12112_3_gram294_run0 0 0 2 3 (61835483174425) true = box12112_3_gram294_right := by decide +kernel

private def box12112_3_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram294_left.bind (run row12112Orientation.signs 32 0x91a49183817371b29362a152a2b1b1a57285b563b263b372b1727532713292717285b263b37275217285a194728391837183b26393628152753265328132513292712130))).map Grid.toRows)
private def box12112_3_gram295_run0 : Option (Grid 12) := box12112_3_gram295_run0Rows.map Grid.ofRows
private theorem box12112_3_gram295_run0_eq : (box12112_3_gram294_left.bind (run row12112Orientation.signs 32 0x91a49183817371b29362a152a2b1b1a57285b563b263b372b1727532713292717285b263b37275217285a194728391837183b26393628152753265328132513292712130)) = box12112_3_gram295_run0 := by decide +kernel

private def box12112_3_gram295_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram295_run0.bind (run row12112Orientation.signs 2 0x91a49183))).map Grid.toRows)
private def box12112_3_gram295_run32 : Option (Grid 12) := box12112_3_gram295_run32Rows.map Grid.ofRows
private theorem box12112_3_gram295_run32_eq : (box12112_3_gram295_run0.bind (run row12112Orientation.signs 2 0x91a49183)) = box12112_3_gram295_run32 := by decide +kernel

private theorem box12112_3_gram295_run : box12112_3_gram294_left.bind (run row12112Orientation.signs 34 0x91a49183817371b29362a152a2b1b1a57285b563b263b372b1727532713292717285b263b37275217285a194728391837183b26393628152753265328132513292712130) = box12112_3_gram295_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0x91a49183817371b29362a152a2b1b1a57285b563b263b372b1727532713292717285b263b37275217285a194728391837183b26393628152753265328132513292712130 box12112_3_gram295_run0_eq (box12112_3_gram295_run32_eq)

def box12112_3_gram295 : Tree 12 := .close 34 0x91a49183817371b29362a152a2b1b1a57285b563b263b372b1727532713292717285b263b37275217285a194728391837183b26393628152753265328132513292712130
private theorem box12112_3_gram295_checked : box12112_3_gram295.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram294_left = true :=
  Tree.checkToFrom_close_eq box12112_3_gram295_run (by decide +kernel)

private def box12112_3_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram294_right.bind (run row12112Orientation.signs 28 0x9164649164818690648061989183869293628491927190717283918371839362906281528052863281326132513270326032503292712130))).map Grid.toRows)
private def box12112_3_gram296_run0 : Option (Grid 12) := box12112_3_gram296_run0Rows.map Grid.ofRows
private theorem box12112_3_gram296_run0_eq : (box12112_3_gram294_right.bind (run row12112Orientation.signs 28 0x9164649164818690648061989183869293628491927190717283918371839362906281528052863281326132513270326032503292712130)) = box12112_3_gram296_run0 := by decide +kernel

private theorem box12112_3_gram296_run : box12112_3_gram294_right.bind (run row12112Orientation.signs 28 0x9164649164818690648061989183869293628491927190717283918371839362906281528052863281326132513270326032503292712130) = box12112_3_gram296_run0 :=
  box12112_3_gram296_run0_eq

def box12112_3_gram296 : Tree 12 := .close 28 0x9164649164818690648061989183869293628491927190717283918371839362906281528052863281326132513270326032503292712130
private theorem box12112_3_gram296_checked : box12112_3_gram296.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram294_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram296_run (by decide +kernel)

def box12112_3_gram294 : Tree 12 := .split 5 0x72857521728575217283 2 3 (61835483174425) box12112_3_gram295 box12112_3_gram296
private theorem box12112_3_gram294_checked : box12112_3_gram294.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram293_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram294_run box12112_3_gram294_left_eq box12112_3_gram294_right_eq box12112_3_gram295_checked box12112_3_gram296_checked

private theorem box12112_3_gram297_run : box12112_3_gram293_right.bind (run row12112Orientation.signs 0 0x0) = box12112_3_gram293_right :=
  run_from_zero row12112Orientation.signs 0 box12112_3_gram293_right

private def box12112_3_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram293_right 0 0 2 3 (61835483174425) false).map Grid.toRows)
private def box12112_3_gram297_left : Option (Grid 12) := box12112_3_gram297_leftRows.map Grid.ofRows
private theorem box12112_3_gram297_left_eq : splitChild? row12112Orientation.signs box12112_3_gram293_right 0 0 2 3 (61835483174425) false = box12112_3_gram297_left := by decide +kernel

private def box12112_3_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram293_right 0 0 2 3 (61835483174425) true).map Grid.toRows)
private def box12112_3_gram297_right : Option (Grid 12) := box12112_3_gram297_rightRows.map Grid.ofRows
private theorem box12112_3_gram297_right_eq : splitChild? row12112Orientation.signs box12112_3_gram293_right 0 0 2 3 (61835483174425) true = box12112_3_gram297_right := by decide +kernel

private def box12112_3_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram297_left.bind (run row12112Orientation.signs 18 0xb273b321b1a5b563b263b37265327283b263b3727281a194918281328152513292712130))).map Grid.toRows)
private def box12112_3_gram298_run0 : Option (Grid 12) := box12112_3_gram298_run0Rows.map Grid.ofRows
private theorem box12112_3_gram298_run0_eq : (box12112_3_gram297_left.bind (run row12112Orientation.signs 18 0xb273b321b1a5b563b263b37265327283b263b3727281a194918281328152513292712130)) = box12112_3_gram298_run0 := by decide +kernel

private theorem box12112_3_gram298_run : box12112_3_gram297_left.bind (run row12112Orientation.signs 18 0xb273b321b1a5b563b263b37265327283b263b3727281a194918281328152513292712130) = box12112_3_gram298_run0 :=
  box12112_3_gram298_run0_eq

def box12112_3_gram298 : Tree 12 := .close 18 0xb273b321b1a5b563b263b37265327283b263b3727281a194918281328152513292712130
private theorem box12112_3_gram298_checked : box12112_3_gram298.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram297_left = true :=
  Tree.checkToFrom_close_eq box12112_3_gram298_run (by decide +kernel)

private def box12112_3_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram297_right.bind (run row12112Orientation.signs 20 0x86909271907170327285918393629271752172857521728390628652813251326032927172302130))).map Grid.toRows)
private def box12112_3_gram299_run0 : Option (Grid 12) := box12112_3_gram299_run0Rows.map Grid.ofRows
private theorem box12112_3_gram299_run0_eq : (box12112_3_gram297_right.bind (run row12112Orientation.signs 20 0x86909271907170327285918393629271752172857521728390628652813251326032927172302130)) = box12112_3_gram299_run0 := by decide +kernel

private theorem box12112_3_gram299_run : box12112_3_gram297_right.bind (run row12112Orientation.signs 20 0x86909271907170327285918393629271752172857521728390628652813251326032927172302130) = box12112_3_gram299_run0 :=
  box12112_3_gram299_run0_eq

private def box12112_3_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram299_run0 0 0 3 6 (22773149462196) false).map Grid.toRows)
private def box12112_3_gram299_left : Option (Grid 12) := box12112_3_gram299_leftRows.map Grid.ofRows
private theorem box12112_3_gram299_left_eq : splitChild? row12112Orientation.signs box12112_3_gram299_run0 0 0 3 6 (22773149462196) false = box12112_3_gram299_left := by decide +kernel

private def box12112_3_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram299_run0 0 0 3 6 (22773149462196) true).map Grid.toRows)
private def box12112_3_gram299_right : Option (Grid 12) := box12112_3_gram299_rightRows.map Grid.ofRows
private theorem box12112_3_gram299_right_eq : splitChild? row12112Orientation.signs box12112_3_gram299_run0 0 0 3 6 (22773149462196) true = box12112_3_gram299_right := by decide +kernel

private def box12112_3_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram299_left.bind (run row12112Orientation.signs 32 0xb762763272b1b271b1a57683b563b2637263b372713286907683b26372638063b372907186907683b26372638063b372713286907683726380639071869076838063706390718690a19476839183b263806393629062863265326032))).map Grid.toRows)
private def box12112_3_gram300_run0 : Option (Grid 12) := box12112_3_gram300_run0Rows.map Grid.ofRows
private theorem box12112_3_gram300_run0_eq : (box12112_3_gram299_left.bind (run row12112Orientation.signs 32 0xb762763272b1b271b1a57683b563b2637263b372713286907683b26372638063b372907186907683b26372638063b372713286907683726380639071869076838063706390718690a19476839183b263806393629062863265326032)) = box12112_3_gram300_run0 := by decide +kernel

private def box12112_3_gram300_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram300_run0.bind (run row12112Orientation.signs 14 0xb762763272b1b271b1a57683b563b2637263b372713286907683b263))).map Grid.toRows)
private def box12112_3_gram300_run32 : Option (Grid 12) := box12112_3_gram300_run32Rows.map Grid.ofRows
private theorem box12112_3_gram300_run32_eq : (box12112_3_gram300_run0.bind (run row12112Orientation.signs 14 0xb762763272b1b271b1a57683b563b2637263b372713286907683b263)) = box12112_3_gram300_run32 := by decide +kernel

private theorem box12112_3_gram300_run : box12112_3_gram299_left.bind (run row12112Orientation.signs 46 0xb762763272b1b271b1a57683b563b2637263b372713286907683b26372638063b372907186907683b26372638063b372713286907683726380639071869076838063706390718690a19476839183b263806393629062863265326032) = box12112_3_gram300_run32 :=
  run_from_eq row12112Orientation.signs 32 14 0xb762763272b1b271b1a57683b563b2637263b372713286907683b26372638063b372907186907683b26372638063b372713286907683726380639071869076838063706390718690a19476839183b263806393629062863265326032 box12112_3_gram300_run0_eq (box12112_3_gram300_run32_eq)

def box12112_3_gram300 : Tree 12 := .close 46 0xb762763272b1b271b1a57683b563b2637263b372713286907683b26372638063b372907186907683b26372638063b372713286907683726380639071869076838063706390718690a19476839183b263806393629062863265326032
private theorem box12112_3_gram300_checked : box12112_3_gram300.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram299_left = true :=
  Tree.checkToFrom_close_eq box12112_3_gram300_run (by decide +kernel)

private def box12112_3_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram299_right.bind (run row12112Orientation.signs 32 0xb873b863b37272b1b271b3218690b1a57285b563b2638063b372b1727132b321869075bab1a57285b563b263b372b172907175bab563b2637063b372a721b263b372a251a19476839183b263936265326032))).map Grid.toRows)
private def box12112_3_gram301_run0 : Option (Grid 12) := box12112_3_gram301_run0Rows.map Grid.ofRows
private theorem box12112_3_gram301_run0_eq : (box12112_3_gram299_right.bind (run row12112Orientation.signs 32 0xb873b863b37272b1b271b3218690b1a57285b563b2638063b372b1727132b321869075bab1a57285b563b263b372b172907175bab563b2637063b372a721b263b372a251a19476839183b263936265326032)) = box12112_3_gram301_run0 := by decide +kernel

private def box12112_3_gram301_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram301_run0.bind (run row12112Orientation.signs 9 0xb873b863b37272b1b271b3218690b1a57285))).map Grid.toRows)
private def box12112_3_gram301_run32 : Option (Grid 12) := box12112_3_gram301_run32Rows.map Grid.ofRows
private theorem box12112_3_gram301_run32_eq : (box12112_3_gram301_run0.bind (run row12112Orientation.signs 9 0xb873b863b37272b1b271b3218690b1a57285)) = box12112_3_gram301_run32 := by decide +kernel

private theorem box12112_3_gram301_run : box12112_3_gram299_right.bind (run row12112Orientation.signs 41 0xb873b863b37272b1b271b3218690b1a57285b563b2638063b372b1727132b321869075bab1a57285b563b263b372b172907175bab563b2637063b372a721b263b372a251a19476839183b263936265326032) = box12112_3_gram301_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0xb873b863b37272b1b271b3218690b1a57285b563b2638063b372b1727132b321869075bab1a57285b563b263b372b172907175bab563b2637063b372a721b263b372a251a19476839183b263936265326032 box12112_3_gram301_run0_eq (box12112_3_gram301_run32_eq)

def box12112_3_gram301 : Tree 12 := .close 41 0xb873b863b37272b1b271b3218690b1a57285b563b2638063b372b1727132b321869075bab1a57285b563b263b372b172907175bab563b2637063b372a721b263b372a251a19476839183b263936265326032
private theorem box12112_3_gram301_checked : box12112_3_gram301.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram299_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram301_run (by decide +kernel)

def box12112_3_gram299 : Tree 12 := .split 20 0x86909271907170327285918393629271752172857521728390628652813251326032927172302130 3 6 (22773149462196) box12112_3_gram300 box12112_3_gram301
private theorem box12112_3_gram299_checked : box12112_3_gram299.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram297_right = true :=
  Tree.checkToFrom_split_eq box12112_3_gram299_run box12112_3_gram299_left_eq box12112_3_gram299_right_eq box12112_3_gram300_checked box12112_3_gram301_checked

def box12112_3_gram297 : Tree 12 := .split 0 0x0 2 3 (61835483174425) box12112_3_gram298 box12112_3_gram299
private theorem box12112_3_gram297_checked : box12112_3_gram297.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram293_right = true :=
  Tree.checkToFrom_split_eq box12112_3_gram297_run box12112_3_gram297_left_eq box12112_3_gram297_right_eq box12112_3_gram298_checked box12112_3_gram299_checked

def box12112_3_gram293 : Tree 12 := .split 3 0xb162b2636132 2 8 (-133535555458156) box12112_3_gram294 box12112_3_gram297
private theorem box12112_3_gram293_checked : box12112_3_gram293.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram292_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram293_run box12112_3_gram293_left_eq box12112_3_gram293_right_eq box12112_3_gram294_checked box12112_3_gram297_checked

private def box12112_3_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram292_right.bind (run row12112Orientation.signs 6 0x7563b1657683b563b2636132))).map Grid.toRows)
private def box12112_3_gram302_run0 : Option (Grid 12) := box12112_3_gram302_run0Rows.map Grid.ofRows
private theorem box12112_3_gram302_run0_eq : (box12112_3_gram292_right.bind (run row12112Orientation.signs 6 0x7563b1657683b563b2636132)) = box12112_3_gram302_run0 := by decide +kernel

private theorem box12112_3_gram302_run : box12112_3_gram292_right.bind (run row12112Orientation.signs 6 0x7563b1657683b563b2636132) = box12112_3_gram302_run0 :=
  box12112_3_gram302_run0_eq

private def box12112_3_gram302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram302_run0 0 0 2 8 (-133535555458156) false).map Grid.toRows)
private def box12112_3_gram302_left : Option (Grid 12) := box12112_3_gram302_leftRows.map Grid.ofRows
private theorem box12112_3_gram302_left_eq : splitChild? row12112Orientation.signs box12112_3_gram302_run0 0 0 2 8 (-133535555458156) false = box12112_3_gram302_left := by decide +kernel

private def box12112_3_gram302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram302_run0 0 0 2 8 (-133535555458156) true).map Grid.toRows)
private def box12112_3_gram302_right : Option (Grid 12) := box12112_3_gram302_rightRows.map Grid.ofRows
private theorem box12112_3_gram302_right_eq : splitChild? row12112Orientation.signs box12112_3_gram302_run0 0 0 2 8 (-133535555458156) true = box12112_3_gram302_right := by decide +kernel

private def box12112_3_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram302_left.bind (run row12112Orientation.signs 6 0x728575217285752172857283))).map Grid.toRows)
private def box12112_3_gram303_run0 : Option (Grid 12) := box12112_3_gram303_run0Rows.map Grid.ofRows
private theorem box12112_3_gram303_run0_eq : (box12112_3_gram302_left.bind (run row12112Orientation.signs 6 0x728575217285752172857283)) = box12112_3_gram303_run0 := by decide +kernel

private theorem box12112_3_gram303_run : box12112_3_gram302_left.bind (run row12112Orientation.signs 6 0x728575217285752172857283) = box12112_3_gram303_run0 :=
  box12112_3_gram303_run0_eq

private def box12112_3_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram303_run0 0 0 2 3 (61835483174425) false).map Grid.toRows)
private def box12112_3_gram303_left : Option (Grid 12) := box12112_3_gram303_leftRows.map Grid.ofRows
private theorem box12112_3_gram303_left_eq : splitChild? row12112Orientation.signs box12112_3_gram303_run0 0 0 2 3 (61835483174425) false = box12112_3_gram303_left := by decide +kernel

private def box12112_3_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram303_run0 0 0 2 3 (61835483174425) true).map Grid.toRows)
private def box12112_3_gram303_right : Option (Grid 12) := box12112_3_gram303_rightRows.map Grid.ofRows
private theorem box12112_3_gram303_right_eq : splitChild? row12112Orientation.signs box12112_3_gram303_run0 0 0 2 3 (61835483174425) true = box12112_3_gram303_right := by decide +kernel

private def box12112_3_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram303_left.bind (run row12112Orientation.signs 29 0xb1a5a194b583b873b563b372b1729172a1527132a2b1b321b1a57285a194b563b263b372b1729172753272857283b263b3727532653251322130))).map Grid.toRows)
private def box12112_3_gram304_run0 : Option (Grid 12) := box12112_3_gram304_run0Rows.map Grid.ofRows
private theorem box12112_3_gram304_run0_eq : (box12112_3_gram303_left.bind (run row12112Orientation.signs 29 0xb1a5a194b583b873b563b372b1729172a1527132a2b1b321b1a57285a194b563b263b372b1729172753272857283b263b3727532653251322130)) = box12112_3_gram304_run0 := by decide +kernel

private theorem box12112_3_gram304_run : box12112_3_gram303_left.bind (run row12112Orientation.signs 29 0xb1a5a194b583b873b563b372b1729172a1527132a2b1b321b1a57285a194b563b263b372b1729172753272857283b263b3727532653251322130) = box12112_3_gram304_run0 :=
  box12112_3_gram304_run0_eq

def box12112_3_gram304 : Tree 12 := .close 29 0xb1a5a194b583b873b563b372b1729172a1527132a2b1b321b1a57285a194b563b263b372b1729172753272857283b263b3727532653251322130
private theorem box12112_3_gram304_checked : box12112_3_gram304.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram303_left = true :=
  Tree.checkToFrom_close_eq box12112_3_gram304_run (by decide +kernel)

private def box12112_3_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram303_right.bind (run row12112Orientation.signs 23 0x21b7b1a5a194b563b263b372a9417285b263b372a172a2517521a194728391837183936281528132513292712130))).map Grid.toRows)
private def box12112_3_gram305_run0 : Option (Grid 12) := box12112_3_gram305_run0Rows.map Grid.ofRows
private theorem box12112_3_gram305_run0_eq : (box12112_3_gram303_right.bind (run row12112Orientation.signs 23 0x21b7b1a5a194b563b263b372a9417285b263b372a172a2517521a194728391837183936281528132513292712130)) = box12112_3_gram305_run0 := by decide +kernel

private theorem box12112_3_gram305_run : box12112_3_gram303_right.bind (run row12112Orientation.signs 23 0x21b7b1a5a194b563b263b372a9417285b263b372a172a2517521a194728391837183936281528132513292712130) = box12112_3_gram305_run0 :=
  box12112_3_gram305_run0_eq

def box12112_3_gram305 : Tree 12 := .close 23 0x21b7b1a5a194b563b263b372a9417285b263b372a172a2517521a194728391837183936281528132513292712130
private theorem box12112_3_gram305_checked : box12112_3_gram305.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram303_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram305_run (by decide +kernel)

def box12112_3_gram303 : Tree 12 := .split 6 0x728575217285752172857283 2 3 (61835483174425) box12112_3_gram304 box12112_3_gram305
private theorem box12112_3_gram303_checked : box12112_3_gram303.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram302_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram303_run box12112_3_gram303_left_eq box12112_3_gram303_right_eq box12112_3_gram304_checked box12112_3_gram305_checked

private def box12112_3_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram302_right.bind (run row12112Orientation.signs 2 0x91727285))).map Grid.toRows)
private def box12112_3_gram306_run0 : Option (Grid 12) := box12112_3_gram306_run0Rows.map Grid.ofRows
private theorem box12112_3_gram306_run0_eq : (box12112_3_gram302_right.bind (run row12112Orientation.signs 2 0x91727285)) = box12112_3_gram306_run0 := by decide +kernel

private theorem box12112_3_gram306_run : box12112_3_gram302_right.bind (run row12112Orientation.signs 2 0x91727285) = box12112_3_gram306_run0 :=
  box12112_3_gram306_run0_eq

private def box12112_3_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram306_run0 0 0 2 3 (61835483174425) false).map Grid.toRows)
private def box12112_3_gram306_left : Option (Grid 12) := box12112_3_gram306_leftRows.map Grid.ofRows
private theorem box12112_3_gram306_left_eq : splitChild? row12112Orientation.signs box12112_3_gram306_run0 0 0 2 3 (61835483174425) false = box12112_3_gram306_left := by decide +kernel

private def box12112_3_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram306_run0 0 0 2 3 (61835483174425) true).map Grid.toRows)
private def box12112_3_gram306_right : Option (Grid 12) := box12112_3_gram306_rightRows.map Grid.ofRows
private theorem box12112_3_gram306_right_eq : splitChild? row12112Orientation.signs box12112_3_gram306_run0 0 0 2 3 (61835483174425) true = box12112_3_gram306_right := by decide +kernel

private def box12112_3_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram306_left.bind (run row12112Orientation.signs 16 0x21b7b1a5b563b263b372713272837285a1947563916265326132513292712130))).map Grid.toRows)
private def box12112_3_gram307_run0 : Option (Grid 12) := box12112_3_gram307_run0Rows.map Grid.ofRows
private theorem box12112_3_gram307_run0_eq : (box12112_3_gram306_left.bind (run row12112Orientation.signs 16 0x21b7b1a5b563b263b372713272837285a1947563916265326132513292712130)) = box12112_3_gram307_run0 := by decide +kernel

private theorem box12112_3_gram307_run : box12112_3_gram306_left.bind (run row12112Orientation.signs 16 0x21b7b1a5b563b263b372713272837285a1947563916265326132513292712130) = box12112_3_gram307_run0 :=
  box12112_3_gram307_run0_eq

def box12112_3_gram307 : Tree 12 := .close 16 0x21b7b1a5b563b263b372713272837285a1947563916265326132513292712130
private theorem box12112_3_gram307_checked : box12112_3_gram307.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram306_left = true :=
  Tree.checkToFrom_close_eq box12112_3_gram307_run (by decide +kernel)

private def box12112_3_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram306_right.bind (run row12112Orientation.signs 32 0xb1a2b172a152a2b1a25151bab1a5b563b263b372b172a152a2b17285b263b372b172b32175bab1a5b563b263b372b263b372b263b372a7217285a25175217285a19472837563916265326132513292712130))).map Grid.toRows)
private def box12112_3_gram308_run0 : Option (Grid 12) := box12112_3_gram308_run0Rows.map Grid.ofRows
private theorem box12112_3_gram308_run0_eq : (box12112_3_gram306_right.bind (run row12112Orientation.signs 32 0xb1a2b172a152a2b1a25151bab1a5b563b263b372b172a152a2b17285b263b372b172b32175bab1a5b563b263b372b263b372b263b372a7217285a25175217285a19472837563916265326132513292712130)) = box12112_3_gram308_run0 := by decide +kernel

private def box12112_3_gram308_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram308_run0.bind (run row12112Orientation.signs 9 0xb1a2b172a152a2b1a25151bab1a5b563b263))).map Grid.toRows)
private def box12112_3_gram308_run32 : Option (Grid 12) := box12112_3_gram308_run32Rows.map Grid.ofRows
private theorem box12112_3_gram308_run32_eq : (box12112_3_gram308_run0.bind (run row12112Orientation.signs 9 0xb1a2b172a152a2b1a25151bab1a5b563b263)) = box12112_3_gram308_run32 := by decide +kernel

private theorem box12112_3_gram308_run : box12112_3_gram306_right.bind (run row12112Orientation.signs 41 0xb1a2b172a152a2b1a25151bab1a5b563b263b372b172a152a2b17285b263b372b172b32175bab1a5b563b263b372b263b372b263b372a7217285a25175217285a19472837563916265326132513292712130) = box12112_3_gram308_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0xb1a2b172a152a2b1a25151bab1a5b563b263b372b172a152a2b17285b263b372b172b32175bab1a5b563b263b372b263b372b263b372a7217285a25175217285a19472837563916265326132513292712130 box12112_3_gram308_run0_eq (box12112_3_gram308_run32_eq)

def box12112_3_gram308 : Tree 12 := .close 41 0xb1a2b172a152a2b1a25151bab1a5b563b263b372b172a152a2b17285b263b372b172b32175bab1a5b563b263b372b263b372b263b372a7217285a25175217285a19472837563916265326132513292712130
private theorem box12112_3_gram308_checked : box12112_3_gram308.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram306_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram308_run (by decide +kernel)

def box12112_3_gram306 : Tree 12 := .split 2 0x91727285 2 3 (61835483174425) box12112_3_gram307 box12112_3_gram308
private theorem box12112_3_gram306_checked : box12112_3_gram306.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram302_right = true :=
  Tree.checkToFrom_split_eq box12112_3_gram306_run box12112_3_gram306_left_eq box12112_3_gram306_right_eq box12112_3_gram307_checked box12112_3_gram308_checked

def box12112_3_gram302 : Tree 12 := .split 6 0x7563b1657683b563b2636132 2 8 (-133535555458156) box12112_3_gram303 box12112_3_gram306
private theorem box12112_3_gram302_checked : box12112_3_gram302.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram292_right = true :=
  Tree.checkToFrom_split_eq box12112_3_gram302_run box12112_3_gram302_left_eq box12112_3_gram302_right_eq box12112_3_gram303_checked box12112_3_gram306_checked

def box12112_3_gram292 : Tree 12 := .split 7 0x5132512072835063653260322130 3 6 (34890056494875) box12112_3_gram293 box12112_3_gram302
private theorem box12112_3_gram292_checked : box12112_3_gram292.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram280_right = true :=
  Tree.checkToFrom_split_eq box12112_3_gram292_run box12112_3_gram292_left_eq box12112_3_gram292_right_eq box12112_3_gram293_checked box12112_3_gram302_checked

def box12112_3_gram280 : Tree 12 := .split 0 0x0 2 3 (46295951994433) box12112_3_gram281 box12112_3_gram292
theorem box12112_3_gram280_checked : box12112_3_gram280.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram262_right = true :=
  Tree.checkToFrom_split_eq box12112_3_gram280_run box12112_3_gram280_left_eq box12112_3_gram280_right_eq box12112_3_gram281_checked box12112_3_gram292_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
