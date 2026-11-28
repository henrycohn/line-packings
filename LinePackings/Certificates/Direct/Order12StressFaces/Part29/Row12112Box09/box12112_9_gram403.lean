module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box09.Bounds

/-! # Gram checks for row 12112 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_9_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram337_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
private def box12112_9_gram403_run0 : Option (Grid 12) := box12112_9_gram403_run0Rows.map Grid.ofRows
private theorem box12112_9_gram403_run0_eq : (box12112_9_gram337_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_9_gram403_run0 := by decide +kernel

private theorem box12112_9_gram403_run : box12112_9_gram337_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_9_gram403_run0 :=
  box12112_9_gram403_run0_eq

private def box12112_9_gram403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram403_run0 0 0 2 8 (-158837298165004) false).map Grid.toRows)
private def box12112_9_gram403_left : Option (Grid 12) := box12112_9_gram403_leftRows.map Grid.ofRows
private theorem box12112_9_gram403_left_eq : splitChild? row12112Orientation.signs box12112_9_gram403_run0 0 0 2 8 (-158837298165004) false = box12112_9_gram403_left := by decide +kernel

private def box12112_9_gram403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram403_run0 0 0 2 8 (-158837298165004) true).map Grid.toRows)
private def box12112_9_gram403_right : Option (Grid 12) := box12112_9_gram403_rightRows.map Grid.ofRows
private theorem box12112_9_gram403_right_eq : splitChild? row12112Orientation.signs box12112_9_gram403_run0 0 0 2 8 (-158837298165004) true = box12112_9_gram403_right := by decide +kernel

private def box12112_9_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram403_left.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_9_gram404_run0 : Option (Grid 12) := box12112_9_gram404_run0Rows.map Grid.ofRows
private theorem box12112_9_gram404_run0_eq : (box12112_9_gram403_left.bind (run row12112Orientation.signs 1 0x8652)) = box12112_9_gram404_run0 := by decide +kernel

private theorem box12112_9_gram404_run : box12112_9_gram403_left.bind (run row12112Orientation.signs 1 0x8652) = box12112_9_gram404_run0 :=
  box12112_9_gram404_run0_eq

private def box12112_9_gram404_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram404_run0 0 0 2 3 (47839715449381) false).map Grid.toRows)
private def box12112_9_gram404_left : Option (Grid 12) := box12112_9_gram404_leftRows.map Grid.ofRows
private theorem box12112_9_gram404_left_eq : splitChild? row12112Orientation.signs box12112_9_gram404_run0 0 0 2 3 (47839715449381) false = box12112_9_gram404_left := by decide +kernel

private def box12112_9_gram404_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram404_run0 0 0 2 3 (47839715449381) true).map Grid.toRows)
private def box12112_9_gram404_right : Option (Grid 12) := box12112_9_gram404_rightRows.map Grid.ofRows
private theorem box12112_9_gram404_right_eq : splitChild? row12112Orientation.signs box12112_9_gram404_run0 0 0 2 3 (47839715449381) true = box12112_9_gram404_right := by decide +kernel

private def box12112_9_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram404_left.bind (run row12112Orientation.signs 3 0x7283b2632130))).map Grid.toRows)
private def box12112_9_gram405_run0 : Option (Grid 12) := box12112_9_gram405_run0Rows.map Grid.ofRows
private theorem box12112_9_gram405_run0_eq : (box12112_9_gram404_left.bind (run row12112Orientation.signs 3 0x7283b2632130)) = box12112_9_gram405_run0 := by decide +kernel

private theorem box12112_9_gram405_run : box12112_9_gram404_left.bind (run row12112Orientation.signs 3 0x7283b2632130) = box12112_9_gram405_run0 :=
  box12112_9_gram405_run0_eq

private def box12112_9_gram405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram405_run0 0 0 3 6 (85280263787593) false).map Grid.toRows)
private def box12112_9_gram405_left : Option (Grid 12) := box12112_9_gram405_leftRows.map Grid.ofRows
private theorem box12112_9_gram405_left_eq : splitChild? row12112Orientation.signs box12112_9_gram405_run0 0 0 3 6 (85280263787593) false = box12112_9_gram405_left := by decide +kernel

private def box12112_9_gram405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram405_run0 0 0 3 6 (85280263787593) true).map Grid.toRows)
private def box12112_9_gram405_right : Option (Grid 12) := box12112_9_gram405_rightRows.map Grid.ofRows
private theorem box12112_9_gram405_right_eq : splitChild? row12112Orientation.signs box12112_9_gram405_run0 0 0 3 6 (85280263787593) true = box12112_9_gram405_right := by decide +kernel

private def box12112_9_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram405_left.bind (run row12112Orientation.signs 13 0xb387b873b362b387b873b1737563b263b3877683b873b3626532))).map Grid.toRows)
private def box12112_9_gram406_run0 : Option (Grid 12) := box12112_9_gram406_run0Rows.map Grid.ofRows
private theorem box12112_9_gram406_run0_eq : (box12112_9_gram405_left.bind (run row12112Orientation.signs 13 0xb387b873b362b387b873b1737563b263b3877683b873b3626532)) = box12112_9_gram406_run0 := by decide +kernel

private theorem box12112_9_gram406_run : box12112_9_gram405_left.bind (run row12112Orientation.signs 13 0xb387b873b362b387b873b1737563b263b3877683b873b3626532) = box12112_9_gram406_run0 :=
  box12112_9_gram406_run0_eq

private def box12112_9_gram406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram406_run0 0 0 2 8 (-182236180419091) false).map Grid.toRows)
private def box12112_9_gram406_left : Option (Grid 12) := box12112_9_gram406_leftRows.map Grid.ofRows
private theorem box12112_9_gram406_left_eq : splitChild? row12112Orientation.signs box12112_9_gram406_run0 0 0 2 8 (-182236180419091) false = box12112_9_gram406_left := by decide +kernel

private def box12112_9_gram406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram406_run0 0 0 2 8 (-182236180419091) true).map Grid.toRows)
private def box12112_9_gram406_right : Option (Grid 12) := box12112_9_gram406_rightRows.map Grid.ofRows
private theorem box12112_9_gram406_right_eq : splitChild? row12112Orientation.signs box12112_9_gram406_run0 0 0 2 8 (-182236180419091) true = box12112_9_gram406_right := by decide +kernel

private def box12112_9_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram406_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_9_gram407_run0 : Option (Grid 12) := box12112_9_gram407_run0Rows.map Grid.ofRows
private theorem box12112_9_gram407_run0_eq : (box12112_9_gram406_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_9_gram407_run0 := by decide +kernel

private theorem box12112_9_gram407_run : box12112_9_gram406_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_9_gram407_run0 :=
  box12112_9_gram407_run0_eq

def box12112_9_gram407 : Tree 12 := .close 1 0x8120
private theorem box12112_9_gram407_checked : box12112_9_gram407.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram406_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram407_run (by decide +kernel)

private def box12112_9_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram406_right.bind (run row12112Orientation.signs 32 0xa8b57285b8737563b26376b251b2b372b3627285b5637563b26376b2b372b362b13272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b362b263b372b362b263b3727285b263))).map Grid.toRows)
private def box12112_9_gram408_run0 : Option (Grid 12) := box12112_9_gram408_run0Rows.map Grid.ofRows
private theorem box12112_9_gram408_run0_eq : (box12112_9_gram406_right.bind (run row12112Orientation.signs 32 0xa8b57285b8737563b26376b251b2b372b3627285b5637563b26376b2b372b362b13272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b362b263b372b362b263b3727285b263)) = box12112_9_gram408_run0 := by decide +kernel

private def box12112_9_gram408_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram408_run0.bind (run row12112Orientation.signs 32 0xa8b57285b8737563b26376b251b2b372b3627285b5637563b26376b2b372b362b13272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372))).map Grid.toRows)
private def box12112_9_gram408_run32 : Option (Grid 12) := box12112_9_gram408_run32Rows.map Grid.ofRows
private theorem box12112_9_gram408_run32_eq : (box12112_9_gram408_run0.bind (run row12112Orientation.signs 32 0xa8b57285b8737563b26376b251b2b372b3627285b5637563b26376b2b372b362b13272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372)) = box12112_9_gram408_run32 := by decide +kernel

private def box12112_9_gram408_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram408_run32.bind (run row12112Orientation.signs 2 0xa8b57285))).map Grid.toRows)
private def box12112_9_gram408_run64 : Option (Grid 12) := box12112_9_gram408_run64Rows.map Grid.ofRows
private theorem box12112_9_gram408_run64_eq : (box12112_9_gram408_run32.bind (run row12112Orientation.signs 2 0xa8b57285)) = box12112_9_gram408_run64 := by decide +kernel

private theorem box12112_9_gram408_run : box12112_9_gram406_right.bind (run row12112Orientation.signs 66 0xa8b57285b8737563b26376b251b2b372b3627285b5637563b26376b2b372b362b13272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b362b263b372b362b263b3727285b263) = box12112_9_gram408_run64 :=
  run_from_eq row12112Orientation.signs 32 34 0xa8b57285b8737563b26376b251b2b372b3627285b5637563b26376b2b372b362b13272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b362b263b372b362b263b3727285b263 box12112_9_gram408_run0_eq (run_from_eq row12112Orientation.signs 32 2 0xa8b57285b8737563b26376b251b2b372b3627285b5637563b26376b2b372b362b13272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372 box12112_9_gram408_run32_eq (box12112_9_gram408_run64_eq))

private def box12112_9_gram408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram408_run64 0 0 2 3 (33141860044932) false).map Grid.toRows)
private def box12112_9_gram408_left : Option (Grid 12) := box12112_9_gram408_leftRows.map Grid.ofRows
private theorem box12112_9_gram408_left_eq : splitChild? row12112Orientation.signs box12112_9_gram408_run64 0 0 2 3 (33141860044932) false = box12112_9_gram408_left := by decide +kernel

private def box12112_9_gram408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram408_run64 0 0 2 3 (33141860044932) true).map Grid.toRows)
private def box12112_9_gram408_right : Option (Grid 12) := box12112_9_gram408_rightRows.map Grid.ofRows
private theorem box12112_9_gram408_right_eq : splitChild? row12112Orientation.signs box12112_9_gram408_run64 0 0 2 3 (33141860044932) true = box12112_9_gram408_right := by decide +kernel

private def box12112_9_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram408_left.bind (run row12112Orientation.signs 32 0x21ba21a7a7b5a2b5b1a521a5728575b372b3b583b873b263a253b372b362b532b132a1327132a721a3b853b8a2b8a8b5a285728572b3b583b8737563b26376b2b372b362a852a152b53265327132513253b8a2b8a3b6a8b5a285728572b3b583b873b5637563b263516376b2b372b362653261322130))).map Grid.toRows)
private def box12112_9_gram409_run0 : Option (Grid 12) := box12112_9_gram409_run0Rows.map Grid.ofRows
private theorem box12112_9_gram409_run0_eq : (box12112_9_gram408_left.bind (run row12112Orientation.signs 32 0x21ba21a7a7b5a2b5b1a521a5728575b372b3b583b873b263a253b372b362b532b132a1327132a721a3b853b8a2b8a8b5a285728572b3b583b8737563b26376b2b372b362a852a152b53265327132513253b8a2b8a3b6a8b5a285728572b3b583b873b5637563b263516376b2b372b362653261322130)) = box12112_9_gram409_run0 := by decide +kernel

private def box12112_9_gram409_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram409_run0.bind (run row12112Orientation.signs 27 0x21ba21a7a7b5a2b5b1a521a5728575b372b3b583b873b263a253b372b362b532b132a1327132a721a3b853b8a2b8a8b5a285728572b3))).map Grid.toRows)
private def box12112_9_gram409_run32 : Option (Grid 12) := box12112_9_gram409_run32Rows.map Grid.ofRows
private theorem box12112_9_gram409_run32_eq : (box12112_9_gram409_run0.bind (run row12112Orientation.signs 27 0x21ba21a7a7b5a2b5b1a521a5728575b372b3b583b873b263a253b372b362b532b132a1327132a721a3b853b8a2b8a8b5a285728572b3)) = box12112_9_gram409_run32 := by decide +kernel

private theorem box12112_9_gram409_run : box12112_9_gram408_left.bind (run row12112Orientation.signs 59 0x21ba21a7a7b5a2b5b1a521a5728575b372b3b583b873b263a253b372b362b532b132a1327132a721a3b853b8a2b8a8b5a285728572b3b583b8737563b26376b2b372b362a852a152b53265327132513253b8a2b8a3b6a8b5a285728572b3b583b873b5637563b263516376b2b372b362653261322130) = box12112_9_gram409_run32 :=
  run_from_eq row12112Orientation.signs 32 27 0x21ba21a7a7b5a2b5b1a521a5728575b372b3b583b873b263a253b372b362b532b132a1327132a721a3b853b8a2b8a8b5a285728572b3b583b8737563b26376b2b372b362a852a152b53265327132513253b8a2b8a3b6a8b5a285728572b3b583b873b5637563b263516376b2b372b362653261322130 box12112_9_gram409_run0_eq (box12112_9_gram409_run32_eq)

def box12112_9_gram409 : Tree 12 := .close 59 0x21ba21a7a7b5a2b5b1a521a5728575b372b3b583b873b263a253b372b362b532b132a1327132a721a3b853b8a2b8a8b5a285728572b3b583b8737563b26376b2b372b362a852a152b53265327132513253b8a2b8a3b6a8b5a285728572b3b583b873b5637563b263516376b2b372b362653261322130
private theorem box12112_9_gram409_checked : box12112_9_gram409.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram408_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram409_run (by decide +kernel)

private def box12112_9_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram408_right.bind (run row12112Orientation.signs 18 0x51bab1a5a1949172a152a2b1b1a57285a194a17291727532b1327132a285728351322130))).map Grid.toRows)
private def box12112_9_gram410_run0 : Option (Grid 12) := box12112_9_gram410_run0Rows.map Grid.ofRows
private theorem box12112_9_gram410_run0_eq : (box12112_9_gram408_right.bind (run row12112Orientation.signs 18 0x51bab1a5a1949172a152a2b1b1a57285a194a17291727532b1327132a285728351322130)) = box12112_9_gram410_run0 := by decide +kernel

private theorem box12112_9_gram410_run : box12112_9_gram408_right.bind (run row12112Orientation.signs 18 0x51bab1a5a1949172a152a2b1b1a57285a194a17291727532b1327132a285728351322130) = box12112_9_gram410_run0 :=
  box12112_9_gram410_run0_eq

def box12112_9_gram410 : Tree 12 := .close 18 0x51bab1a5a1949172a152a2b1b1a57285a194a17291727532b1327132a285728351322130
private theorem box12112_9_gram410_checked : box12112_9_gram410.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram408_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram410_run (by decide +kernel)

def box12112_9_gram408 : Tree 12 := .split 66 0xa8b57285b8737563b26376b251b2b372b3627285b5637563b26376b2b372b362b13272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b362b263b372b362b263b3727285b263 2 3 (33141860044932) box12112_9_gram409 box12112_9_gram410
private theorem box12112_9_gram408_checked : box12112_9_gram408.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram406_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram408_run box12112_9_gram408_left_eq box12112_9_gram408_right_eq box12112_9_gram409_checked box12112_9_gram410_checked

def box12112_9_gram406 : Tree 12 := .split 13 0xb387b873b362b387b873b1737563b263b3877683b873b3626532 2 8 (-182236180419091) box12112_9_gram407 box12112_9_gram408
private theorem box12112_9_gram406_checked : box12112_9_gram406.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram405_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram406_run box12112_9_gram406_left_eq box12112_9_gram406_right_eq box12112_9_gram407_checked box12112_9_gram408_checked

private def box12112_9_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram405_right.bind (run row12112Orientation.signs 32 0xa3b853b8b387a8b576b3b583b873b563b263b362653253b8b387b873b563b263b362653253b8b387b873b563b263b362a3b7b387b873b263b362a7b8b387a8b5a285b873b563b2636532b387b873b362b263b387b873b362))).map Grid.toRows)
private def box12112_9_gram411_run0 : Option (Grid 12) := box12112_9_gram411_run0Rows.map Grid.ofRows
private theorem box12112_9_gram411_run0_eq : (box12112_9_gram405_right.bind (run row12112Orientation.signs 32 0xa3b853b8b387a8b576b3b583b873b563b263b362653253b8b387b873b563b263b362653253b8b387b873b563b263b362a3b7b387b873b263b362a7b8b387a8b5a285b873b563b2636532b387b873b362b263b387b873b362)) = box12112_9_gram411_run0 := by decide +kernel

private def box12112_9_gram411_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram411_run0.bind (run row12112Orientation.signs 12 0xa3b853b8b387a8b576b3b583b873b563b263b362653253b8))).map Grid.toRows)
private def box12112_9_gram411_run32 : Option (Grid 12) := box12112_9_gram411_run32Rows.map Grid.ofRows
private theorem box12112_9_gram411_run32_eq : (box12112_9_gram411_run0.bind (run row12112Orientation.signs 12 0xa3b853b8b387a8b576b3b583b873b563b263b362653253b8)) = box12112_9_gram411_run32 := by decide +kernel

private theorem box12112_9_gram411_run : box12112_9_gram405_right.bind (run row12112Orientation.signs 44 0xa3b853b8b387a8b576b3b583b873b563b263b362653253b8b387b873b563b263b362653253b8b387b873b563b263b362a3b7b387b873b263b362a7b8b387a8b5a285b873b563b2636532b387b873b362b263b387b873b362) = box12112_9_gram411_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0xa3b853b8b387a8b576b3b583b873b563b263b362653253b8b387b873b563b263b362653253b8b387b873b563b263b362a3b7b387b873b263b362a7b8b387a8b5a285b873b563b2636532b387b873b362b263b387b873b362 box12112_9_gram411_run0_eq (box12112_9_gram411_run32_eq)

private def box12112_9_gram411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram411_run32 0 0 2 8 (-182236180419091) false).map Grid.toRows)
private def box12112_9_gram411_left : Option (Grid 12) := box12112_9_gram411_leftRows.map Grid.ofRows
private theorem box12112_9_gram411_left_eq : splitChild? row12112Orientation.signs box12112_9_gram411_run32 0 0 2 8 (-182236180419091) false = box12112_9_gram411_left := by decide +kernel

private def box12112_9_gram411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram411_run32 0 0 2 8 (-182236180419091) true).map Grid.toRows)
private def box12112_9_gram411_right : Option (Grid 12) := box12112_9_gram411_rightRows.map Grid.ofRows
private theorem box12112_9_gram411_right_eq : splitChild? row12112Orientation.signs box12112_9_gram411_run32 0 0 2 8 (-182236180419091) true = box12112_9_gram411_right := by decide +kernel

private def box12112_9_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram411_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_9_gram412_run0 : Option (Grid 12) := box12112_9_gram412_run0Rows.map Grid.ofRows
private theorem box12112_9_gram412_run0_eq : (box12112_9_gram411_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_9_gram412_run0 := by decide +kernel

private theorem box12112_9_gram412_run : box12112_9_gram411_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_9_gram412_run0 :=
  box12112_9_gram412_run0_eq

def box12112_9_gram412 : Tree 12 := .close 1 0x8120
private theorem box12112_9_gram412_checked : box12112_9_gram412.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram411_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram412_run (by decide +kernel)

private def box12112_9_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram411_right.bind (run row12112Orientation.signs 31 0xa165a1949172653271326132513292712130a6b853b832b6a8b551a472b3b583b873b372a632a132a2b8a3b57285b583b873b56375638653a253b3626532))).map Grid.toRows)
private def box12112_9_gram413_run0 : Option (Grid 12) := box12112_9_gram413_run0Rows.map Grid.ofRows
private theorem box12112_9_gram413_run0_eq : (box12112_9_gram411_right.bind (run row12112Orientation.signs 31 0xa165a1949172653271326132513292712130a6b853b832b6a8b551a472b3b583b873b372a632a132a2b8a3b57285b583b873b56375638653a253b3626532)) = box12112_9_gram413_run0 := by decide +kernel

private theorem box12112_9_gram413_run : box12112_9_gram411_right.bind (run row12112Orientation.signs 31 0xa165a1949172653271326132513292712130a6b853b832b6a8b551a472b3b583b873b372a632a132a2b8a3b57285b583b873b56375638653a253b3626532) = box12112_9_gram413_run0 :=
  box12112_9_gram413_run0_eq

def box12112_9_gram413 : Tree 12 := .close 31 0xa165a1949172653271326132513292712130a6b853b832b6a8b551a472b3b583b873b372a632a132a2b8a3b57285b583b873b56375638653a253b3626532
private theorem box12112_9_gram413_checked : box12112_9_gram413.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram411_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram413_run (by decide +kernel)

def box12112_9_gram411 : Tree 12 := .split 44 0xa3b853b8b387a8b576b3b583b873b563b263b362653253b8b387b873b563b263b362653253b8b387b873b563b263b362a3b7b387b873b263b362a7b8b387a8b5a285b873b563b2636532b387b873b362b263b387b873b362 2 8 (-182236180419091) box12112_9_gram412 box12112_9_gram413
private theorem box12112_9_gram411_checked : box12112_9_gram411.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram405_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram411_run box12112_9_gram411_left_eq box12112_9_gram411_right_eq box12112_9_gram412_checked box12112_9_gram413_checked

def box12112_9_gram405 : Tree 12 := .split 3 0x7283b2632130 3 6 (85280263787593) box12112_9_gram406 box12112_9_gram411
private theorem box12112_9_gram405_checked : box12112_9_gram405.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram404_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram405_run box12112_9_gram405_left_eq box12112_9_gram405_right_eq box12112_9_gram406_checked box12112_9_gram411_checked

private def box12112_9_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram404_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_9_gram414_run0 : Option (Grid 12) := box12112_9_gram414_run0Rows.map Grid.ofRows
private theorem box12112_9_gram414_run0_eq : (box12112_9_gram404_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_9_gram414_run0 := by decide +kernel

private theorem box12112_9_gram414_run : box12112_9_gram404_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_9_gram414_run0 :=
  box12112_9_gram414_run0_eq

def box12112_9_gram414 : Tree 12 := .close 1 0x8032
private theorem box12112_9_gram414_checked : box12112_9_gram414.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram404_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram414_run (by decide +kernel)

def box12112_9_gram404 : Tree 12 := .split 1 0x8652 2 3 (47839715449381) box12112_9_gram405 box12112_9_gram414
private theorem box12112_9_gram404_checked : box12112_9_gram404.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram403_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram404_run box12112_9_gram404_left_eq box12112_9_gram404_right_eq box12112_9_gram405_checked box12112_9_gram414_checked

private def box12112_9_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram403_right.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_9_gram415_run0 : Option (Grid 12) := box12112_9_gram415_run0Rows.map Grid.ofRows
private theorem box12112_9_gram415_run0_eq : (box12112_9_gram403_right.bind (run row12112Orientation.signs 1 0x6582)) = box12112_9_gram415_run0 := by decide +kernel

private theorem box12112_9_gram415_run : box12112_9_gram403_right.bind (run row12112Orientation.signs 1 0x6582) = box12112_9_gram415_run0 :=
  box12112_9_gram415_run0_eq

private def box12112_9_gram415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram415_run0 0 0 2 3 (48014432735374) false).map Grid.toRows)
private def box12112_9_gram415_left : Option (Grid 12) := box12112_9_gram415_leftRows.map Grid.ofRows
private theorem box12112_9_gram415_left_eq : splitChild? row12112Orientation.signs box12112_9_gram415_run0 0 0 2 3 (48014432735374) false = box12112_9_gram415_left := by decide +kernel

private def box12112_9_gram415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram415_run0 0 0 2 3 (48014432735374) true).map Grid.toRows)
private def box12112_9_gram415_right : Option (Grid 12) := box12112_9_gram415_rightRows.map Grid.ofRows
private theorem box12112_9_gram415_right_eq : splitChild? row12112Orientation.signs box12112_9_gram415_run0 0 0 2 3 (48014432735374) true = box12112_9_gram415_right := by decide +kernel

private def box12112_9_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram415_left.bind (run row12112Orientation.signs 7 0xb387b873b387b873b362b2632130))).map Grid.toRows)
private def box12112_9_gram416_run0 : Option (Grid 12) := box12112_9_gram416_run0Rows.map Grid.ofRows
private theorem box12112_9_gram416_run0_eq : (box12112_9_gram415_left.bind (run row12112Orientation.signs 7 0xb387b873b387b873b362b2632130)) = box12112_9_gram416_run0 := by decide +kernel

private theorem box12112_9_gram416_run : box12112_9_gram415_left.bind (run row12112Orientation.signs 7 0xb387b873b387b873b362b2632130) = box12112_9_gram416_run0 :=
  box12112_9_gram416_run0_eq

private def box12112_9_gram416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram416_run0 0 0 3 6 (85280263787593) false).map Grid.toRows)
private def box12112_9_gram416_left : Option (Grid 12) := box12112_9_gram416_leftRows.map Grid.ofRows
private theorem box12112_9_gram416_left_eq : splitChild? row12112Orientation.signs box12112_9_gram416_run0 0 0 3 6 (85280263787593) false = box12112_9_gram416_left := by decide +kernel

private def box12112_9_gram416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram416_run0 0 0 3 6 (85280263787593) true).map Grid.toRows)
private def box12112_9_gram416_right : Option (Grid 12) := box12112_9_gram416_rightRows.map Grid.ofRows
private theorem box12112_9_gram416_right_eq : splitChild? row12112Orientation.signs box12112_9_gram416_run0 0 0 3 6 (85280263787593) true = box12112_9_gram416_right := by decide +kernel

private def box12112_9_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram416_left.bind (run row12112Orientation.signs 32 0xb1a5a194b563b3729172a152b532b132713251322130a2b832b6a285728582b372b3b8737563b26376b2b372b362728582b372b3b8737563b2637263b372728576b37263516351b2b372b362b13275b8728576b382b3b873b563b263b372b36275b8a8b57285b873b563b263b372b36275b8b873b563b263b372b362b263b372b3627285b1737563b2637263b372b362728576837563b263726365326132))).map Grid.toRows)
private def box12112_9_gram417_run0 : Option (Grid 12) := box12112_9_gram417_run0Rows.map Grid.ofRows
private theorem box12112_9_gram417_run0_eq : (box12112_9_gram416_left.bind (run row12112Orientation.signs 32 0xb1a5a194b563b3729172a152b532b132713251322130a2b832b6a285728582b372b3b8737563b26376b2b372b362728582b372b3b8737563b2637263b372728576b37263516351b2b372b362b13275b8728576b382b3b873b563b263b372b36275b8a8b57285b873b563b263b372b36275b8b873b563b263b372b362b263b372b3627285b1737563b2637263b372b362728576837563b263726365326132)) = box12112_9_gram417_run0 := by decide +kernel

private def box12112_9_gram417_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram417_run0.bind (run row12112Orientation.signs 32 0xb1a5a194b563b3729172a152b532b132713251322130a2b832b6a285728582b372b3b8737563b26376b2b372b362728582b372b3b8737563b2637263b372728576b37263516351b2b372b362b13275b8728576b382b3b873b563b263b372))).map Grid.toRows)
private def box12112_9_gram417_run32 : Option (Grid 12) := box12112_9_gram417_run32Rows.map Grid.ofRows
private theorem box12112_9_gram417_run32_eq : (box12112_9_gram417_run0.bind (run row12112Orientation.signs 32 0xb1a5a194b563b3729172a152b532b132713251322130a2b832b6a285728582b372b3b8737563b26376b2b372b362728582b372b3b8737563b2637263b372728576b37263516351b2b372b362b13275b8728576b382b3b873b563b263b372)) = box12112_9_gram417_run32 := by decide +kernel

private def box12112_9_gram417_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram417_run32.bind (run row12112Orientation.signs 15 0xb1a5a194b563b3729172a152b532b132713251322130a2b832b6a2857285))).map Grid.toRows)
private def box12112_9_gram417_run64 : Option (Grid 12) := box12112_9_gram417_run64Rows.map Grid.ofRows
private theorem box12112_9_gram417_run64_eq : (box12112_9_gram417_run32.bind (run row12112Orientation.signs 15 0xb1a5a194b563b3729172a152b532b132713251322130a2b832b6a2857285)) = box12112_9_gram417_run64 := by decide +kernel

private theorem box12112_9_gram417_run : box12112_9_gram416_left.bind (run row12112Orientation.signs 79 0xb1a5a194b563b3729172a152b532b132713251322130a2b832b6a285728582b372b3b8737563b26376b2b372b362728582b372b3b8737563b2637263b372728576b37263516351b2b372b362b13275b8728576b382b3b873b563b263b372b36275b8a8b57285b873b563b263b372b36275b8b873b563b263b372b362b263b372b3627285b1737563b2637263b372b362728576837563b263726365326132) = box12112_9_gram417_run64 :=
  run_from_eq row12112Orientation.signs 32 47 0xb1a5a194b563b3729172a152b532b132713251322130a2b832b6a285728582b372b3b8737563b26376b2b372b362728582b372b3b8737563b2637263b372728576b37263516351b2b372b362b13275b8728576b382b3b873b563b263b372b36275b8a8b57285b873b563b263b372b36275b8b873b563b263b372b362b263b372b3627285b1737563b2637263b372b362728576837563b263726365326132 box12112_9_gram417_run0_eq (run_from_eq row12112Orientation.signs 32 15 0xb1a5a194b563b3729172a152b532b132713251322130a2b832b6a285728582b372b3b8737563b26376b2b372b362728582b372b3b8737563b2637263b372728576b37263516351b2b372b362b13275b8728576b382b3b873b563b263b372 box12112_9_gram417_run32_eq (box12112_9_gram417_run64_eq))

def box12112_9_gram417 : Tree 12 := .close 79 0xb1a5a194b563b3729172a152b532b132713251322130a2b832b6a285728582b372b3b8737563b26376b2b372b362728582b372b3b8737563b2637263b372728576b37263516351b2b372b362b13275b8728576b382b3b873b563b263b372b36275b8a8b57285b873b563b263b372b36275b8b873b563b263b372b362b263b372b3627285b1737563b2637263b372b362728576837563b263726365326132
private theorem box12112_9_gram417_checked : box12112_9_gram417.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram416_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram417_run (by decide +kernel)

private def box12112_9_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram416_right.bind (run row12112Orientation.signs 15 0x32b6b273b372b36272857563b263b372b362728576837563b26372636532))).map Grid.toRows)
private def box12112_9_gram418_run0 : Option (Grid 12) := box12112_9_gram418_run0Rows.map Grid.ofRows
private theorem box12112_9_gram418_run0_eq : (box12112_9_gram416_right.bind (run row12112Orientation.signs 15 0x32b6b273b372b36272857563b263b372b362728576837563b26372636532)) = box12112_9_gram418_run0 := by decide +kernel

private theorem box12112_9_gram418_run : box12112_9_gram416_right.bind (run row12112Orientation.signs 15 0x32b6b273b372b36272857563b263b372b362728576837563b26372636532) = box12112_9_gram418_run0 :=
  box12112_9_gram418_run0_eq

def box12112_9_gram418 : Tree 12 := .close 15 0x32b6b273b372b36272857563b263b372b362728576837563b26372636532
private theorem box12112_9_gram418_checked : box12112_9_gram418.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram416_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram418_run (by decide +kernel)

def box12112_9_gram416 : Tree 12 := .split 7 0xb387b873b387b873b362b2632130 3 6 (85280263787593) box12112_9_gram417 box12112_9_gram418
private theorem box12112_9_gram416_checked : box12112_9_gram416.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram415_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram416_run box12112_9_gram416_left_eq box12112_9_gram416_right_eq box12112_9_gram417_checked box12112_9_gram418_checked

private def box12112_9_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram415_right.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_9_gram419_run0 : Option (Grid 12) := box12112_9_gram419_run0Rows.map Grid.ofRows
private theorem box12112_9_gram419_run0_eq : (box12112_9_gram415_right.bind (run row12112Orientation.signs 1 0x2130)) = box12112_9_gram419_run0 := by decide +kernel

private theorem box12112_9_gram419_run : box12112_9_gram415_right.bind (run row12112Orientation.signs 1 0x2130) = box12112_9_gram419_run0 :=
  box12112_9_gram419_run0_eq

private def box12112_9_gram419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram419_run0 0 0 3 6 (85280263787593) false).map Grid.toRows)
private def box12112_9_gram419_left : Option (Grid 12) := box12112_9_gram419_leftRows.map Grid.ofRows
private theorem box12112_9_gram419_left_eq : splitChild? row12112Orientation.signs box12112_9_gram419_run0 0 0 3 6 (85280263787593) false = box12112_9_gram419_left := by decide +kernel

private def box12112_9_gram419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram419_run0 0 0 3 6 (85280263787593) true).map Grid.toRows)
private def box12112_9_gram419_right : Option (Grid 12) := box12112_9_gram419_rightRows.map Grid.ofRows
private theorem box12112_9_gram419_right_eq : splitChild? row12112Orientation.signs box12112_9_gram419_run0 0 0 3 6 (85280263787593) true = box12112_9_gram419_right := by decide +kernel

private def box12112_9_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram419_left.bind (run row12112Orientation.signs 7 0x7563726351327683516265326132))).map Grid.toRows)
private def box12112_9_gram420_run0 : Option (Grid 12) := box12112_9_gram420_run0Rows.map Grid.ofRows
private theorem box12112_9_gram420_run0_eq : (box12112_9_gram419_left.bind (run row12112Orientation.signs 7 0x7563726351327683516265326132)) = box12112_9_gram420_run0 := by decide +kernel

private theorem box12112_9_gram420_run : box12112_9_gram419_left.bind (run row12112Orientation.signs 7 0x7563726351327683516265326132) = box12112_9_gram420_run0 :=
  box12112_9_gram420_run0_eq

private def box12112_9_gram420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram420_run0 0 0 2 8 (-135438415910918) false).map Grid.toRows)
private def box12112_9_gram420_left : Option (Grid 12) := box12112_9_gram420_leftRows.map Grid.ofRows
private theorem box12112_9_gram420_left_eq : splitChild? row12112Orientation.signs box12112_9_gram420_run0 0 0 2 8 (-135438415910918) false = box12112_9_gram420_left := by decide +kernel

private def box12112_9_gram420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram420_run0 0 0 2 8 (-135438415910918) true).map Grid.toRows)
private def box12112_9_gram420_right : Option (Grid 12) := box12112_9_gram420_rightRows.map Grid.ofRows
private theorem box12112_9_gram420_right_eq : splitChild? row12112Orientation.signs box12112_9_gram420_run0 0 0 2 8 (-135438415910918) true = box12112_9_gram420_right := by decide +kernel

private def box12112_9_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram420_left.bind (run row12112Orientation.signs 28 0xb263b372b263b372b263b372b263b372b263b3727285b263b37275217285b263b372b263b37275217285b263b372b162b263752172857283))).map Grid.toRows)
private def box12112_9_gram421_run0 : Option (Grid 12) := box12112_9_gram421_run0Rows.map Grid.ofRows
private theorem box12112_9_gram421_run0_eq : (box12112_9_gram420_left.bind (run row12112Orientation.signs 28 0xb263b372b263b372b263b372b263b372b263b3727285b263b37275217285b263b372b263b37275217285b263b372b162b263752172857283)) = box12112_9_gram421_run0 := by decide +kernel

private theorem box12112_9_gram421_run : box12112_9_gram420_left.bind (run row12112Orientation.signs 28 0xb263b372b263b372b263b372b263b372b263b3727285b263b37275217285b263b372b263b37275217285b263b372b162b263752172857283) = box12112_9_gram421_run0 :=
  box12112_9_gram421_run0_eq

private def box12112_9_gram421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram421_run0 0 0 2 3 (62799646782819) false).map Grid.toRows)
private def box12112_9_gram421_left : Option (Grid 12) := box12112_9_gram421_leftRows.map Grid.ofRows
private theorem box12112_9_gram421_left_eq : splitChild? row12112Orientation.signs box12112_9_gram421_run0 0 0 2 3 (62799646782819) false = box12112_9_gram421_left := by decide +kernel

private def box12112_9_gram421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram421_run0 0 0 2 3 (62799646782819) true).map Grid.toRows)
private def box12112_9_gram421_right : Option (Grid 12) := box12112_9_gram421_rightRows.map Grid.ofRows
private theorem box12112_9_gram421_right_eq : splitChild? row12112Orientation.signs box12112_9_gram421_run0 0 0 2 3 (62799646782819) true = box12112_9_gram421_right := by decide +kernel

private def box12112_9_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram421_left.bind (run row12112Orientation.signs 26 0x51bab1a5b583b873b563b372a152a2b1a251b321b1a57285a1947283b563b263b372b172b3629162753265326132513292712130))).map Grid.toRows)
private def box12112_9_gram422_run0 : Option (Grid 12) := box12112_9_gram422_run0Rows.map Grid.ofRows
private theorem box12112_9_gram422_run0_eq : (box12112_9_gram421_left.bind (run row12112Orientation.signs 26 0x51bab1a5b583b873b563b372a152a2b1a251b321b1a57285a1947283b563b263b372b172b3629162753265326132513292712130)) = box12112_9_gram422_run0 := by decide +kernel

private theorem box12112_9_gram422_run : box12112_9_gram421_left.bind (run row12112Orientation.signs 26 0x51bab1a5b583b873b563b372a152a2b1a251b321b1a57285a1947283b563b263b372b172b3629162753265326132513292712130) = box12112_9_gram422_run0 :=
  box12112_9_gram422_run0_eq

def box12112_9_gram422 : Tree 12 := .close 26 0x51bab1a5b583b873b563b372a152a2b1a251b321b1a57285a1947283b563b263b372b172b3629162753265326132513292712130
private theorem box12112_9_gram422_checked : box12112_9_gram422.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram421_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram422_run (by decide +kernel)

private def box12112_9_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram421_right.bind (run row12112Orientation.signs 25 0xb1a2a152a2b1a25151bab1a5b563b263b372a152a2b1b321b1a57285a1947283b563b263b172916261325132927175212130))).map Grid.toRows)
private def box12112_9_gram423_run0 : Option (Grid 12) := box12112_9_gram423_run0Rows.map Grid.ofRows
private theorem box12112_9_gram423_run0_eq : (box12112_9_gram421_right.bind (run row12112Orientation.signs 25 0xb1a2a152a2b1a25151bab1a5b563b263b372a152a2b1b321b1a57285a1947283b563b263b172916261325132927175212130)) = box12112_9_gram423_run0 := by decide +kernel

private theorem box12112_9_gram423_run : box12112_9_gram421_right.bind (run row12112Orientation.signs 25 0xb1a2a152a2b1a25151bab1a5b563b263b372a152a2b1b321b1a57285a1947283b563b263b172916261325132927175212130) = box12112_9_gram423_run0 :=
  box12112_9_gram423_run0_eq

def box12112_9_gram423 : Tree 12 := .close 25 0xb1a2a152a2b1a25151bab1a5b563b263b372a152a2b1b321b1a57285a1947283b563b263b172916261325132927175212130
private theorem box12112_9_gram423_checked : box12112_9_gram423.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram421_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram423_run (by decide +kernel)

def box12112_9_gram421 : Tree 12 := .split 28 0xb263b372b263b372b263b372b263b372b263b3727285b263b37275217285b263b372b263b37275217285b263b372b162b263752172857283 2 3 (62799646782819) box12112_9_gram422 box12112_9_gram423
private theorem box12112_9_gram421_checked : box12112_9_gram421.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram420_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram421_run box12112_9_gram421_left_eq box12112_9_gram421_right_eq box12112_9_gram422_checked box12112_9_gram423_checked

private def box12112_9_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram420_right.bind (run row12112Orientation.signs 10 0xb263b372b263b372b263b372b263b372b2637285))).map Grid.toRows)
private def box12112_9_gram424_run0 : Option (Grid 12) := box12112_9_gram424_run0Rows.map Grid.ofRows
private theorem box12112_9_gram424_run0_eq : (box12112_9_gram420_right.bind (run row12112Orientation.signs 10 0xb263b372b263b372b263b372b263b372b2637285)) = box12112_9_gram424_run0 := by decide +kernel

private theorem box12112_9_gram424_run : box12112_9_gram420_right.bind (run row12112Orientation.signs 10 0xb263b372b263b372b263b372b263b372b2637285) = box12112_9_gram424_run0 :=
  box12112_9_gram424_run0_eq

private def box12112_9_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram424_run0 0 0 2 3 (62799646782819) false).map Grid.toRows)
private def box12112_9_gram424_left : Option (Grid 12) := box12112_9_gram424_leftRows.map Grid.ofRows
private theorem box12112_9_gram424_left_eq : splitChild? row12112Orientation.signs box12112_9_gram424_run0 0 0 2 3 (62799646782819) false = box12112_9_gram424_left := by decide +kernel

private def box12112_9_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram424_run0 0 0 2 3 (62799646782819) true).map Grid.toRows)
private def box12112_9_gram424_right : Option (Grid 12) := box12112_9_gram424_rightRows.map Grid.ofRows
private theorem box12112_9_gram424_right_eq : splitChild? row12112Orientation.signs box12112_9_gram424_run0 0 0 2 3 (62799646782819) true = box12112_9_gram424_right := by decide +kernel

private def box12112_9_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram424_left.bind (run row12112Orientation.signs 15 0x21b7b1a5b563b263b3727132a1947283b162916265326132513292712130))).map Grid.toRows)
private def box12112_9_gram425_run0 : Option (Grid 12) := box12112_9_gram425_run0Rows.map Grid.ofRows
private theorem box12112_9_gram425_run0_eq : (box12112_9_gram424_left.bind (run row12112Orientation.signs 15 0x21b7b1a5b563b263b3727132a1947283b162916265326132513292712130)) = box12112_9_gram425_run0 := by decide +kernel

private theorem box12112_9_gram425_run : box12112_9_gram424_left.bind (run row12112Orientation.signs 15 0x21b7b1a5b563b263b3727132a1947283b162916265326132513292712130) = box12112_9_gram425_run0 :=
  box12112_9_gram425_run0_eq

def box12112_9_gram425 : Tree 12 := .close 15 0x21b7b1a5b563b263b3727132a1947283b162916265326132513292712130
private theorem box12112_9_gram425_checked : box12112_9_gram425.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram424_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram425_run (by decide +kernel)

private def box12112_9_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram424_right.bind (run row12112Orientation.signs 32 0xb372b36272b1b2a1a25151bab1a572b3b563b263b372b172a1527132a2b1b321b1a57285b563b263b372b172b32175bab1a5b563b263b372a7217285b263b372a25175217285a194728371837563b263b372b172b16291628152653281326132513292712130))).map Grid.toRows)
private def box12112_9_gram426_run0 : Option (Grid 12) := box12112_9_gram426_run0Rows.map Grid.ofRows
private theorem box12112_9_gram426_run0_eq : (box12112_9_gram424_right.bind (run row12112Orientation.signs 32 0xb372b36272b1b2a1a25151bab1a572b3b563b263b372b172a1527132a2b1b321b1a57285b563b263b372b172b32175bab1a5b563b263b372a7217285b263b372a25175217285a194728371837563b263b372b172b16291628152653281326132513292712130)) = box12112_9_gram426_run0 := by decide +kernel

private def box12112_9_gram426_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram426_run0.bind (run row12112Orientation.signs 19 0xb372b36272b1b2a1a25151bab1a572b3b563b263b372b172a1527132a2b1b321b1a57285b563))).map Grid.toRows)
private def box12112_9_gram426_run32 : Option (Grid 12) := box12112_9_gram426_run32Rows.map Grid.ofRows
private theorem box12112_9_gram426_run32_eq : (box12112_9_gram426_run0.bind (run row12112Orientation.signs 19 0xb372b36272b1b2a1a25151bab1a572b3b563b263b372b172a1527132a2b1b321b1a57285b563)) = box12112_9_gram426_run32 := by decide +kernel

private theorem box12112_9_gram426_run : box12112_9_gram424_right.bind (run row12112Orientation.signs 51 0xb372b36272b1b2a1a25151bab1a572b3b563b263b372b172a1527132a2b1b321b1a57285b563b263b372b172b32175bab1a5b563b263b372a7217285b263b372a25175217285a194728371837563b263b372b172b16291628152653281326132513292712130) = box12112_9_gram426_run32 :=
  run_from_eq row12112Orientation.signs 32 19 0xb372b36272b1b2a1a25151bab1a572b3b563b263b372b172a1527132a2b1b321b1a57285b563b263b372b172b32175bab1a5b563b263b372a7217285b263b372a25175217285a194728371837563b263b372b172b16291628152653281326132513292712130 box12112_9_gram426_run0_eq (box12112_9_gram426_run32_eq)

def box12112_9_gram426 : Tree 12 := .close 51 0xb372b36272b1b2a1a25151bab1a572b3b563b263b372b172a1527132a2b1b321b1a57285b563b263b372b172b32175bab1a5b563b263b372a7217285b263b372a25175217285a194728371837563b263b372b172b16291628152653281326132513292712130
private theorem box12112_9_gram426_checked : box12112_9_gram426.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram424_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram426_run (by decide +kernel)

def box12112_9_gram424 : Tree 12 := .split 10 0xb263b372b263b372b263b372b263b372b2637285 2 3 (62799646782819) box12112_9_gram425 box12112_9_gram426
private theorem box12112_9_gram424_checked : box12112_9_gram424.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram420_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram424_run box12112_9_gram424_left_eq box12112_9_gram424_right_eq box12112_9_gram425_checked box12112_9_gram426_checked

def box12112_9_gram420 : Tree 12 := .split 7 0x7563726351327683516265326132 2 8 (-135438415910918) box12112_9_gram421 box12112_9_gram424
private theorem box12112_9_gram420_checked : box12112_9_gram420.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram419_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram420_run box12112_9_gram420_left_eq box12112_9_gram420_right_eq box12112_9_gram421_checked box12112_9_gram424_checked

private def box12112_9_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram419_right.bind (run row12112Orientation.signs 9 0xb12075637263b06376835162653261326032))).map Grid.toRows)
private def box12112_9_gram427_run0 : Option (Grid 12) := box12112_9_gram427_run0Rows.map Grid.ofRows
private theorem box12112_9_gram427_run0_eq : (box12112_9_gram419_right.bind (run row12112Orientation.signs 9 0xb12075637263b06376835162653261326032)) = box12112_9_gram427_run0 := by decide +kernel

private theorem box12112_9_gram427_run : box12112_9_gram419_right.bind (run row12112Orientation.signs 9 0xb12075637263b06376835162653261326032) = box12112_9_gram427_run0 :=
  box12112_9_gram427_run0_eq

private def box12112_9_gram427_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram427_run0 0 0 2 8 (-135438415910918) false).map Grid.toRows)
private def box12112_9_gram427_left : Option (Grid 12) := box12112_9_gram427_leftRows.map Grid.ofRows
private theorem box12112_9_gram427_left_eq : splitChild? row12112Orientation.signs box12112_9_gram427_run0 0 0 2 8 (-135438415910918) false = box12112_9_gram427_left := by decide +kernel

private def box12112_9_gram427_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram427_run0 0 0 2 8 (-135438415910918) true).map Grid.toRows)
private def box12112_9_gram427_right : Option (Grid 12) := box12112_9_gram427_rightRows.map Grid.ofRows
private theorem box12112_9_gram427_right_eq : splitChild? row12112Orientation.signs box12112_9_gram427_run0 0 0 2 8 (-135438415910918) true = box12112_9_gram427_right := by decide +kernel

private def box12112_9_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram427_left.bind (run row12112Orientation.signs 15 0xb263b372b362b263b372b263b372b362b263b372b263b37272857283b263))).map Grid.toRows)
private def box12112_9_gram428_run0 : Option (Grid 12) := box12112_9_gram428_run0Rows.map Grid.ofRows
private theorem box12112_9_gram428_run0_eq : (box12112_9_gram427_left.bind (run row12112Orientation.signs 15 0xb263b372b362b263b372b263b372b362b263b372b263b37272857283b263)) = box12112_9_gram428_run0 := by decide +kernel

private theorem box12112_9_gram428_run : box12112_9_gram427_left.bind (run row12112Orientation.signs 15 0xb263b372b362b263b372b263b372b362b263b372b263b37272857283b263) = box12112_9_gram428_run0 :=
  box12112_9_gram428_run0_eq

private def box12112_9_gram428_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram428_run0 0 0 2 3 (62799646782819) false).map Grid.toRows)
private def box12112_9_gram428_left : Option (Grid 12) := box12112_9_gram428_leftRows.map Grid.ofRows
private theorem box12112_9_gram428_left_eq : splitChild? row12112Orientation.signs box12112_9_gram428_run0 0 0 2 3 (62799646782819) false = box12112_9_gram428_left := by decide +kernel

private def box12112_9_gram428_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram428_run0 0 0 2 3 (62799646782819) true).map Grid.toRows)
private def box12112_9_gram428_right : Option (Grid 12) := box12112_9_gram428_rightRows.map Grid.ofRows
private theorem box12112_9_gram428_right_eq : splitChild? row12112Orientation.signs box12112_9_gram428_run0 0 0 2 3 (62799646782819) true = box12112_9_gram428_right := by decide +kernel

private def box12112_9_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram428_left.bind (run row12112Orientation.signs 30 0xb183b873817371b2b1a2b372a152a2b172b1a251b321b1a57285a194b583b873b5637563b263b372b172b36291628152653271326132513292712130))).map Grid.toRows)
private def box12112_9_gram429_run0 : Option (Grid 12) := box12112_9_gram429_run0Rows.map Grid.ofRows
private theorem box12112_9_gram429_run0_eq : (box12112_9_gram428_left.bind (run row12112Orientation.signs 30 0xb183b873817371b2b1a2b372a152a2b172b1a251b321b1a57285a194b583b873b5637563b263b372b172b36291628152653271326132513292712130)) = box12112_9_gram429_run0 := by decide +kernel

private theorem box12112_9_gram429_run : box12112_9_gram428_left.bind (run row12112Orientation.signs 30 0xb183b873817371b2b1a2b372a152a2b172b1a251b321b1a57285a194b583b873b5637563b263b372b172b36291628152653271326132513292712130) = box12112_9_gram429_run0 :=
  box12112_9_gram429_run0_eq

def box12112_9_gram429 : Tree 12 := .close 30 0xb183b873817371b2b1a2b372a152a2b172b1a251b321b1a57285a194b583b873b5637563b263b372b172b36291628152653271326132513292712130
private theorem box12112_9_gram429_checked : box12112_9_gram429.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram428_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram429_run (by decide +kernel)

private def box12112_9_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram428_right.bind (run row12112Orientation.signs 25 0x51baa1b2b172a152a2b1a251b1a57285a19472837183b5637563b263b372b172b36291628152653281326132513292712130))).map Grid.toRows)
private def box12112_9_gram430_run0 : Option (Grid 12) := box12112_9_gram430_run0Rows.map Grid.ofRows
private theorem box12112_9_gram430_run0_eq : (box12112_9_gram428_right.bind (run row12112Orientation.signs 25 0x51baa1b2b172a152a2b1a251b1a57285a19472837183b5637563b263b372b172b36291628152653281326132513292712130)) = box12112_9_gram430_run0 := by decide +kernel

private theorem box12112_9_gram430_run : box12112_9_gram428_right.bind (run row12112Orientation.signs 25 0x51baa1b2b172a152a2b1a251b1a57285a19472837183b5637563b263b372b172b36291628152653281326132513292712130) = box12112_9_gram430_run0 :=
  box12112_9_gram430_run0_eq

def box12112_9_gram430 : Tree 12 := .close 25 0x51baa1b2b172a152a2b1a251b1a57285a19472837183b5637563b263b372b172b36291628152653281326132513292712130
private theorem box12112_9_gram430_checked : box12112_9_gram430.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram428_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram430_run (by decide +kernel)

def box12112_9_gram428 : Tree 12 := .split 15 0xb263b372b362b263b372b263b372b362b263b372b263b37272857283b263 2 3 (62799646782819) box12112_9_gram429 box12112_9_gram430
private theorem box12112_9_gram428_checked : box12112_9_gram428.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram427_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram428_run box12112_9_gram428_left_eq box12112_9_gram428_right_eq box12112_9_gram429_checked box12112_9_gram430_checked

private def box12112_9_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram427_right.bind (run row12112Orientation.signs 12 0xb263b372b362b263b372b263b372b263b372b362b2637285))).map Grid.toRows)
private def box12112_9_gram431_run0 : Option (Grid 12) := box12112_9_gram431_run0Rows.map Grid.ofRows
private theorem box12112_9_gram431_run0_eq : (box12112_9_gram427_right.bind (run row12112Orientation.signs 12 0xb263b372b362b263b372b263b372b263b372b362b2637285)) = box12112_9_gram431_run0 := by decide +kernel

private theorem box12112_9_gram431_run : box12112_9_gram427_right.bind (run row12112Orientation.signs 12 0xb263b372b362b263b372b263b372b263b372b362b2637285) = box12112_9_gram431_run0 :=
  box12112_9_gram431_run0_eq

private def box12112_9_gram431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram431_run0 0 0 2 3 (62799646782819) false).map Grid.toRows)
private def box12112_9_gram431_left : Option (Grid 12) := box12112_9_gram431_leftRows.map Grid.ofRows
private theorem box12112_9_gram431_left_eq : splitChild? row12112Orientation.signs box12112_9_gram431_run0 0 0 2 3 (62799646782819) false = box12112_9_gram431_left := by decide +kernel

private def box12112_9_gram431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram431_run0 0 0 2 3 (62799646782819) true).map Grid.toRows)
private def box12112_9_gram431_right : Option (Grid 12) := box12112_9_gram431_rightRows.map Grid.ofRows
private theorem box12112_9_gram431_right_eq : splitChild? row12112Orientation.signs box12112_9_gram431_run0 0 0 2 3 (62799646782819) true = box12112_9_gram431_right := by decide +kernel

private def box12112_9_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram431_left.bind (run row12112Orientation.signs 5 0x72b37283b263b372b362))).map Grid.toRows)
private def box12112_9_gram432_run0 : Option (Grid 12) := box12112_9_gram432_run0Rows.map Grid.ofRows
private theorem box12112_9_gram432_run0_eq : (box12112_9_gram431_left.bind (run row12112Orientation.signs 5 0x72b37283b263b372b362)) = box12112_9_gram432_run0 := by decide +kernel

private theorem box12112_9_gram432_run : box12112_9_gram431_left.bind (run row12112Orientation.signs 5 0x72b37283b263b372b362) = box12112_9_gram432_run0 :=
  box12112_9_gram432_run0_eq

def box12112_9_gram432 : Tree 12 := .close 5 0x72b37283b263b372b362
private theorem box12112_9_gram432_checked : box12112_9_gram432.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram431_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram432_run (by decide +kernel)

private def box12112_9_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram431_right.bind (run row12112Orientation.signs 25 0x51bab1a5b563a1b2b372b172a152a2b1a251b321b1a57285a194b5637563b263b372b172b362916265326132513292712130))).map Grid.toRows)
private def box12112_9_gram433_run0 : Option (Grid 12) := box12112_9_gram433_run0Rows.map Grid.ofRows
private theorem box12112_9_gram433_run0_eq : (box12112_9_gram431_right.bind (run row12112Orientation.signs 25 0x51bab1a5b563a1b2b372b172a152a2b1a251b321b1a57285a194b5637563b263b372b172b362916265326132513292712130)) = box12112_9_gram433_run0 := by decide +kernel

private theorem box12112_9_gram433_run : box12112_9_gram431_right.bind (run row12112Orientation.signs 25 0x51bab1a5b563a1b2b372b172a152a2b1a251b321b1a57285a194b5637563b263b372b172b362916265326132513292712130) = box12112_9_gram433_run0 :=
  box12112_9_gram433_run0_eq

def box12112_9_gram433 : Tree 12 := .close 25 0x51bab1a5b563a1b2b372b172a152a2b1a251b321b1a57285a194b5637563b263b372b172b362916265326132513292712130
private theorem box12112_9_gram433_checked : box12112_9_gram433.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram431_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram433_run (by decide +kernel)

def box12112_9_gram431 : Tree 12 := .split 12 0xb263b372b362b263b372b263b372b263b372b362b2637285 2 3 (62799646782819) box12112_9_gram432 box12112_9_gram433
private theorem box12112_9_gram431_checked : box12112_9_gram431.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram427_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram431_run box12112_9_gram431_left_eq box12112_9_gram431_right_eq box12112_9_gram432_checked box12112_9_gram433_checked

def box12112_9_gram427 : Tree 12 := .split 9 0xb12075637263b06376835162653261326032 2 8 (-135438415910918) box12112_9_gram428 box12112_9_gram431
private theorem box12112_9_gram427_checked : box12112_9_gram427.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram419_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram427_run box12112_9_gram427_left_eq box12112_9_gram427_right_eq box12112_9_gram428_checked box12112_9_gram431_checked

def box12112_9_gram419 : Tree 12 := .split 1 0x2130 3 6 (85280263787593) box12112_9_gram420 box12112_9_gram427
private theorem box12112_9_gram419_checked : box12112_9_gram419.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram415_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram419_run box12112_9_gram419_left_eq box12112_9_gram419_right_eq box12112_9_gram420_checked box12112_9_gram427_checked

def box12112_9_gram415 : Tree 12 := .split 1 0x6582 2 3 (48014432735374) box12112_9_gram416 box12112_9_gram419
private theorem box12112_9_gram415_checked : box12112_9_gram415.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram403_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram415_run box12112_9_gram415_left_eq box12112_9_gram415_right_eq box12112_9_gram416_checked box12112_9_gram419_checked

def box12112_9_gram403 : Tree 12 := .split 1 0x6130 2 8 (-158837298165004) box12112_9_gram404 box12112_9_gram415
theorem box12112_9_gram403_checked : box12112_9_gram403.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram337_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram403_run box12112_9_gram403_left_eq box12112_9_gram403_right_eq box12112_9_gram404_checked box12112_9_gram415_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
