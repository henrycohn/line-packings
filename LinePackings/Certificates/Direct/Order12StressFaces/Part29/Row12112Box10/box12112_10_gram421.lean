module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box10.Bounds

/-! # Gram checks for row 12112 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_10_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram349_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
private def box12112_10_gram421_run0 : Option (Grid 12) := box12112_10_gram421_run0Rows.map Grid.ofRows
private theorem box12112_10_gram421_run0_eq : (box12112_10_gram349_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_10_gram421_run0 := by decide +kernel

private theorem box12112_10_gram421_run : box12112_10_gram349_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_10_gram421_run0 :=
  box12112_10_gram421_run0_eq

private def box12112_10_gram421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram421_run0 0 0 2 8 (-159110724029404) false).map Grid.toRows)
private def box12112_10_gram421_left : Option (Grid 12) := box12112_10_gram421_leftRows.map Grid.ofRows
private theorem box12112_10_gram421_left_eq : splitChild? row12112Orientation.signs box12112_10_gram421_run0 0 0 2 8 (-159110724029404) false = box12112_10_gram421_left := by decide +kernel

private def box12112_10_gram421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram421_run0 0 0 2 8 (-159110724029404) true).map Grid.toRows)
private def box12112_10_gram421_right : Option (Grid 12) := box12112_10_gram421_rightRows.map Grid.ofRows
private theorem box12112_10_gram421_right_eq : splitChild? row12112Orientation.signs box12112_10_gram421_run0 0 0 2 8 (-159110724029404) true = box12112_10_gram421_right := by decide +kernel

private theorem box12112_10_gram422_run : box12112_10_gram421_left.bind (run row12112Orientation.signs 0 0x0) = box12112_10_gram421_left :=
  run_from_zero row12112Orientation.signs 0 box12112_10_gram421_left

private def box12112_10_gram422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram421_left 0 0 2 3 (47817726452701) false).map Grid.toRows)
private def box12112_10_gram422_left : Option (Grid 12) := box12112_10_gram422_leftRows.map Grid.ofRows
private theorem box12112_10_gram422_left_eq : splitChild? row12112Orientation.signs box12112_10_gram421_left 0 0 2 3 (47817726452701) false = box12112_10_gram422_left := by decide +kernel

private def box12112_10_gram422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram421_left 0 0 2 3 (47817726452701) true).map Grid.toRows)
private def box12112_10_gram422_right : Option (Grid 12) := box12112_10_gram422_rightRows.map Grid.ofRows
private theorem box12112_10_gram422_right_eq : splitChild? row12112Orientation.signs box12112_10_gram421_left 0 0 2 3 (47817726452701) true = box12112_10_gram422_right := by decide +kernel

private def box12112_10_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram422_left.bind (run row12112Orientation.signs 3 0xb26372832130))).map Grid.toRows)
private def box12112_10_gram423_run0 : Option (Grid 12) := box12112_10_gram423_run0Rows.map Grid.ofRows
private theorem box12112_10_gram423_run0_eq : (box12112_10_gram422_left.bind (run row12112Orientation.signs 3 0xb26372832130)) = box12112_10_gram423_run0 := by decide +kernel

private theorem box12112_10_gram423_run : box12112_10_gram422_left.bind (run row12112Orientation.signs 3 0xb26372832130) = box12112_10_gram423_run0 :=
  box12112_10_gram423_run0_eq

private def box12112_10_gram423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram423_run0 0 0 3 6 (85603011320107) false).map Grid.toRows)
private def box12112_10_gram423_left : Option (Grid 12) := box12112_10_gram423_leftRows.map Grid.ofRows
private theorem box12112_10_gram423_left_eq : splitChild? row12112Orientation.signs box12112_10_gram423_run0 0 0 3 6 (85603011320107) false = box12112_10_gram423_left := by decide +kernel

private def box12112_10_gram423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram423_run0 0 0 3 6 (85603011320107) true).map Grid.toRows)
private def box12112_10_gram423_right : Option (Grid 12) := box12112_10_gram423_rightRows.map Grid.ofRows
private theorem box12112_10_gram423_right_eq : splitChild? row12112Orientation.signs box12112_10_gram423_run0 0 0 3 6 (85603011320107) true = box12112_10_gram423_right := by decide +kernel

private def box12112_10_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram423_left.bind (run row12112Orientation.signs 7 0xb1737563b3877683b873b3626532))).map Grid.toRows)
private def box12112_10_gram424_run0 : Option (Grid 12) := box12112_10_gram424_run0Rows.map Grid.ofRows
private theorem box12112_10_gram424_run0_eq : (box12112_10_gram423_left.bind (run row12112Orientation.signs 7 0xb1737563b3877683b873b3626532)) = box12112_10_gram424_run0 := by decide +kernel

private theorem box12112_10_gram424_run : box12112_10_gram423_left.bind (run row12112Orientation.signs 7 0xb1737563b3877683b873b3626532) = box12112_10_gram424_run0 :=
  box12112_10_gram424_run0_eq

private def box12112_10_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram424_run0 0 0 2 8 (-182465252328024) false).map Grid.toRows)
private def box12112_10_gram424_left : Option (Grid 12) := box12112_10_gram424_leftRows.map Grid.ofRows
private theorem box12112_10_gram424_left_eq : splitChild? row12112Orientation.signs box12112_10_gram424_run0 0 0 2 8 (-182465252328024) false = box12112_10_gram424_left := by decide +kernel

private def box12112_10_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram424_run0 0 0 2 8 (-182465252328024) true).map Grid.toRows)
private def box12112_10_gram424_right : Option (Grid 12) := box12112_10_gram424_rightRows.map Grid.ofRows
private theorem box12112_10_gram424_right_eq : splitChild? row12112Orientation.signs box12112_10_gram424_run0 0 0 2 8 (-182465252328024) true = box12112_10_gram424_right := by decide +kernel

private def box12112_10_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram424_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_10_gram425_run0 : Option (Grid 12) := box12112_10_gram425_run0Rows.map Grid.ofRows
private theorem box12112_10_gram425_run0_eq : (box12112_10_gram424_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_10_gram425_run0 := by decide +kernel

private theorem box12112_10_gram425_run : box12112_10_gram424_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_10_gram425_run0 :=
  box12112_10_gram425_run0_eq

def box12112_10_gram425 : Tree 12 := .close 1 0x8120
private theorem box12112_10_gram425_checked : box12112_10_gram425.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram424_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram425_run (by decide +kernel)

private def box12112_10_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram424_right.bind (run row12112Orientation.signs 32 0x51b2b132a8b5b873b563b263b372b36272857563b26376b2b372b36272857563b26376b2b37272857563b26376b2b37272857563b26376b2b37272857563b26376b2b372b362b263b372b3627285b263b372b36275327285b263b3627532b3877285b873b263))).map Grid.toRows)
private def box12112_10_gram426_run0 : Option (Grid 12) := box12112_10_gram426_run0Rows.map Grid.ofRows
private theorem box12112_10_gram426_run0_eq : (box12112_10_gram424_right.bind (run row12112Orientation.signs 32 0x51b2b132a8b5b873b563b263b372b36272857563b26376b2b372b36272857563b26376b2b37272857563b26376b2b37272857563b26376b2b37272857563b26376b2b372b362b263b372b3627285b263b372b36275327285b263b3627532b3877285b873b263)) = box12112_10_gram426_run0 := by decide +kernel

private def box12112_10_gram426_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram426_run0.bind (run row12112Orientation.signs 19 0x51b2b132a8b5b873b563b263b372b36272857563b26376b2b372b36272857563b26376b2b372))).map Grid.toRows)
private def box12112_10_gram426_run32 : Option (Grid 12) := box12112_10_gram426_run32Rows.map Grid.ofRows
private theorem box12112_10_gram426_run32_eq : (box12112_10_gram426_run0.bind (run row12112Orientation.signs 19 0x51b2b132a8b5b873b563b263b372b36272857563b26376b2b372b36272857563b26376b2b372)) = box12112_10_gram426_run32 := by decide +kernel

private theorem box12112_10_gram426_run : box12112_10_gram424_right.bind (run row12112Orientation.signs 51 0x51b2b132a8b5b873b563b263b372b36272857563b26376b2b372b36272857563b26376b2b37272857563b26376b2b37272857563b26376b2b37272857563b26376b2b372b362b263b372b3627285b263b372b36275327285b263b3627532b3877285b873b263) = box12112_10_gram426_run32 :=
  run_from_eq row12112Orientation.signs 32 19 0x51b2b132a8b5b873b563b263b372b36272857563b26376b2b372b36272857563b26376b2b37272857563b26376b2b37272857563b26376b2b37272857563b26376b2b372b362b263b372b3627285b263b372b36275327285b263b3627532b3877285b873b263 box12112_10_gram426_run0_eq (box12112_10_gram426_run32_eq)

private def box12112_10_gram426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram426_run32 0 0 2 3 (33400640345193) false).map Grid.toRows)
private def box12112_10_gram426_left : Option (Grid 12) := box12112_10_gram426_leftRows.map Grid.ofRows
private theorem box12112_10_gram426_left_eq : splitChild? row12112Orientation.signs box12112_10_gram426_run32 0 0 2 3 (33400640345193) false = box12112_10_gram426_left := by decide +kernel

private def box12112_10_gram426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram426_run32 0 0 2 3 (33400640345193) true).map Grid.toRows)
private def box12112_10_gram426_right : Option (Grid 12) := box12112_10_gram426_rightRows.map Grid.ofRows
private theorem box12112_10_gram426_right_eq : splitChild? row12112Orientation.signs box12112_10_gram426_run32 0 0 2 3 (33400640345193) true = box12112_10_gram426_right := by decide +kernel

private def box12112_10_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram426_left.bind (run row12112Orientation.signs 24 0x51bab132a1325132a3b853b8a2b8a8b5b583b873b563b372b362a3b6a2857285b2635163b372b3627532653261322130))).map Grid.toRows)
private def box12112_10_gram427_run0 : Option (Grid 12) := box12112_10_gram427_run0Rows.map Grid.ofRows
private theorem box12112_10_gram427_run0_eq : (box12112_10_gram426_left.bind (run row12112Orientation.signs 24 0x51bab132a1325132a3b853b8a2b8a8b5b583b873b563b372b362a3b6a2857285b2635163b372b3627532653261322130)) = box12112_10_gram427_run0 := by decide +kernel

private theorem box12112_10_gram427_run : box12112_10_gram426_left.bind (run row12112Orientation.signs 24 0x51bab132a1325132a3b853b8a2b8a8b5b583b873b563b372b362a3b6a2857285b2635163b372b3627532653261322130) = box12112_10_gram427_run0 :=
  box12112_10_gram427_run0_eq

def box12112_10_gram427 : Tree 12 := .close 24 0x51bab132a1325132a3b853b8a2b8a8b5b583b873b563b372b362a3b6a2857285b2635163b372b3627532653261322130
private theorem box12112_10_gram427_checked : box12112_10_gram427.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram426_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram427_run (by decide +kernel)

private def box12112_10_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram426_right.bind (run row12112Orientation.signs 27 0x51bab1a5a194b563b3729172a152a2b1b1a57285a194b5637563b26376b2b372a1729172a2857283718381526532b132813251322130))).map Grid.toRows)
private def box12112_10_gram428_run0 : Option (Grid 12) := box12112_10_gram428_run0Rows.map Grid.ofRows
private theorem box12112_10_gram428_run0_eq : (box12112_10_gram426_right.bind (run row12112Orientation.signs 27 0x51bab1a5a194b563b3729172a152a2b1b1a57285a194b5637563b26376b2b372a1729172a2857283718381526532b132813251322130)) = box12112_10_gram428_run0 := by decide +kernel

private theorem box12112_10_gram428_run : box12112_10_gram426_right.bind (run row12112Orientation.signs 27 0x51bab1a5a194b563b3729172a152a2b1b1a57285a194b5637563b26376b2b372a1729172a2857283718381526532b132813251322130) = box12112_10_gram428_run0 :=
  box12112_10_gram428_run0_eq

def box12112_10_gram428 : Tree 12 := .close 27 0x51bab1a5a194b563b3729172a152a2b1b1a57285a194b5637563b26376b2b372a1729172a2857283718381526532b132813251322130
private theorem box12112_10_gram428_checked : box12112_10_gram428.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram426_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram428_run (by decide +kernel)

def box12112_10_gram426 : Tree 12 := .split 51 0x51b2b132a8b5b873b563b263b372b36272857563b26376b2b372b36272857563b26376b2b37272857563b26376b2b37272857563b26376b2b37272857563b26376b2b372b362b263b372b3627285b263b372b36275327285b263b3627532b3877285b873b263 2 3 (33400640345193) box12112_10_gram427 box12112_10_gram428
private theorem box12112_10_gram426_checked : box12112_10_gram426.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram424_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram426_run box12112_10_gram426_left_eq box12112_10_gram426_right_eq box12112_10_gram427_checked box12112_10_gram428_checked

def box12112_10_gram424 : Tree 12 := .split 7 0xb1737563b3877683b873b3626532 2 8 (-182465252328024) box12112_10_gram425 box12112_10_gram426
private theorem box12112_10_gram424_checked : box12112_10_gram424.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram423_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram424_run box12112_10_gram424_left_eq box12112_10_gram424_right_eq box12112_10_gram425_checked box12112_10_gram426_checked

private def box12112_10_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram423_right.bind (run row12112Orientation.signs 32 0xa3b853b8b387a8b5b583b873b563b263b362653253b8b38776b3b873b563b263b362653253b8b387b873b563b263b362b387b873b263b362a3b7b387b873b263b362a7b8b387b873b263b387a8b5a285b873b362b387b873b563b263b362b387b873b263b3626532))).map Grid.toRows)
private def box12112_10_gram429_run0 : Option (Grid 12) := box12112_10_gram429_run0Rows.map Grid.ofRows
private theorem box12112_10_gram429_run0_eq : (box12112_10_gram423_right.bind (run row12112Orientation.signs 32 0xa3b853b8b387a8b5b583b873b563b263b362653253b8b38776b3b873b563b263b362653253b8b387b873b563b263b362b387b873b263b362a3b7b387b873b263b362a7b8b387b873b263b387a8b5a285b873b362b387b873b563b263b362b387b873b263b3626532)) = box12112_10_gram429_run0 := by decide +kernel

private def box12112_10_gram429_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram429_run0.bind (run row12112Orientation.signs 20 0xa3b853b8b387a8b5b583b873b563b263b362653253b8b38776b3b873b563b263b362653253b8b387))).map Grid.toRows)
private def box12112_10_gram429_run32 : Option (Grid 12) := box12112_10_gram429_run32Rows.map Grid.ofRows
private theorem box12112_10_gram429_run32_eq : (box12112_10_gram429_run0.bind (run row12112Orientation.signs 20 0xa3b853b8b387a8b5b583b873b563b263b362653253b8b38776b3b873b563b263b362653253b8b387)) = box12112_10_gram429_run32 := by decide +kernel

private theorem box12112_10_gram429_run : box12112_10_gram423_right.bind (run row12112Orientation.signs 52 0xa3b853b8b387a8b5b583b873b563b263b362653253b8b38776b3b873b563b263b362653253b8b387b873b563b263b362b387b873b263b362a3b7b387b873b263b362a7b8b387b873b263b387a8b5a285b873b362b387b873b563b263b362b387b873b263b3626532) = box12112_10_gram429_run32 :=
  run_from_eq row12112Orientation.signs 32 20 0xa3b853b8b387a8b5b583b873b563b263b362653253b8b38776b3b873b563b263b362653253b8b387b873b563b263b362b387b873b263b362a3b7b387b873b263b362a7b8b387b873b263b387a8b5a285b873b362b387b873b563b263b362b387b873b263b3626532 box12112_10_gram429_run0_eq (box12112_10_gram429_run32_eq)

private def box12112_10_gram429_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram429_run32 0 0 2 8 (-182465252328024) false).map Grid.toRows)
private def box12112_10_gram429_left : Option (Grid 12) := box12112_10_gram429_leftRows.map Grid.ofRows
private theorem box12112_10_gram429_left_eq : splitChild? row12112Orientation.signs box12112_10_gram429_run32 0 0 2 8 (-182465252328024) false = box12112_10_gram429_left := by decide +kernel

private def box12112_10_gram429_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram429_run32 0 0 2 8 (-182465252328024) true).map Grid.toRows)
private def box12112_10_gram429_right : Option (Grid 12) := box12112_10_gram429_rightRows.map Grid.ofRows
private theorem box12112_10_gram429_right_eq : splitChild? row12112Orientation.signs box12112_10_gram429_run32 0 0 2 8 (-182465252328024) true = box12112_10_gram429_right := by decide +kernel

private def box12112_10_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram429_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_10_gram430_run0 : Option (Grid 12) := box12112_10_gram430_run0Rows.map Grid.ofRows
private theorem box12112_10_gram430_run0_eq : (box12112_10_gram429_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_10_gram430_run0 := by decide +kernel

private theorem box12112_10_gram430_run : box12112_10_gram429_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_10_gram430_run0 :=
  box12112_10_gram430_run0_eq

def box12112_10_gram430 : Tree 12 := .close 1 0x8120
private theorem box12112_10_gram430_checked : box12112_10_gram430.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram429_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram430_run (by decide +kernel)

private def box12112_10_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram429_right.bind (run row12112Orientation.signs 27 0x21a5a194917251329271213053b8a2b832b6a8b551a472b3b583b873b563b263b372a132a3b57285b583b873b5637563a253b3626532))).map Grid.toRows)
private def box12112_10_gram431_run0 : Option (Grid 12) := box12112_10_gram431_run0Rows.map Grid.ofRows
private theorem box12112_10_gram431_run0_eq : (box12112_10_gram429_right.bind (run row12112Orientation.signs 27 0x21a5a194917251329271213053b8a2b832b6a8b551a472b3b583b873b563b263b372a132a3b57285b583b873b5637563a253b3626532)) = box12112_10_gram431_run0 := by decide +kernel

private theorem box12112_10_gram431_run : box12112_10_gram429_right.bind (run row12112Orientation.signs 27 0x21a5a194917251329271213053b8a2b832b6a8b551a472b3b583b873b563b263b372a132a3b57285b583b873b5637563a253b3626532) = box12112_10_gram431_run0 :=
  box12112_10_gram431_run0_eq

def box12112_10_gram431 : Tree 12 := .close 27 0x21a5a194917251329271213053b8a2b832b6a8b551a472b3b583b873b563b263b372a132a3b57285b583b873b5637563a253b3626532
private theorem box12112_10_gram431_checked : box12112_10_gram431.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram429_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram431_run (by decide +kernel)

def box12112_10_gram429 : Tree 12 := .split 52 0xa3b853b8b387a8b5b583b873b563b263b362653253b8b38776b3b873b563b263b362653253b8b387b873b563b263b362b387b873b263b362a3b7b387b873b263b362a7b8b387b873b263b387a8b5a285b873b362b387b873b563b263b362b387b873b263b3626532 2 8 (-182465252328024) box12112_10_gram430 box12112_10_gram431
private theorem box12112_10_gram429_checked : box12112_10_gram429.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram423_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram429_run box12112_10_gram429_left_eq box12112_10_gram429_right_eq box12112_10_gram430_checked box12112_10_gram431_checked

def box12112_10_gram423 : Tree 12 := .split 3 0xb26372832130 3 6 (85603011320107) box12112_10_gram424 box12112_10_gram429
private theorem box12112_10_gram423_checked : box12112_10_gram423.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram422_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram423_run box12112_10_gram423_left_eq box12112_10_gram423_right_eq box12112_10_gram424_checked box12112_10_gram429_checked

private def box12112_10_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram422_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_10_gram432_run0 : Option (Grid 12) := box12112_10_gram432_run0Rows.map Grid.ofRows
private theorem box12112_10_gram432_run0_eq : (box12112_10_gram422_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_10_gram432_run0 := by decide +kernel

private theorem box12112_10_gram432_run : box12112_10_gram422_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_10_gram432_run0 :=
  box12112_10_gram432_run0_eq

def box12112_10_gram432 : Tree 12 := .close 1 0x8032
private theorem box12112_10_gram432_checked : box12112_10_gram432.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram422_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram432_run (by decide +kernel)

def box12112_10_gram422 : Tree 12 := .split 0 0x0 2 3 (47817726452701) box12112_10_gram423 box12112_10_gram432
private theorem box12112_10_gram422_checked : box12112_10_gram422.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram421_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram422_run box12112_10_gram422_left_eq box12112_10_gram422_right_eq box12112_10_gram423_checked box12112_10_gram432_checked

private def box12112_10_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram421_right.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_10_gram433_run0 : Option (Grid 12) := box12112_10_gram433_run0Rows.map Grid.ofRows
private theorem box12112_10_gram433_run0_eq : (box12112_10_gram421_right.bind (run row12112Orientation.signs 1 0x6582)) = box12112_10_gram433_run0 := by decide +kernel

private theorem box12112_10_gram433_run : box12112_10_gram421_right.bind (run row12112Orientation.signs 1 0x6582) = box12112_10_gram433_run0 :=
  box12112_10_gram433_run0_eq

private def box12112_10_gram433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram433_run0 0 0 2 3 (48298547019773) false).map Grid.toRows)
private def box12112_10_gram433_left : Option (Grid 12) := box12112_10_gram433_leftRows.map Grid.ofRows
private theorem box12112_10_gram433_left_eq : splitChild? row12112Orientation.signs box12112_10_gram433_run0 0 0 2 3 (48298547019773) false = box12112_10_gram433_left := by decide +kernel

private def box12112_10_gram433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram433_run0 0 0 2 3 (48298547019773) true).map Grid.toRows)
private def box12112_10_gram433_right : Option (Grid 12) := box12112_10_gram433_rightRows.map Grid.ofRows
private theorem box12112_10_gram433_right_eq : splitChild? row12112Orientation.signs box12112_10_gram433_run0 0 0 2 3 (48298547019773) true = box12112_10_gram433_right := by decide +kernel

private def box12112_10_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram433_left.bind (run row12112Orientation.signs 8 0xb387b873b387b873b263b362b2632130))).map Grid.toRows)
private def box12112_10_gram434_run0 : Option (Grid 12) := box12112_10_gram434_run0Rows.map Grid.ofRows
private theorem box12112_10_gram434_run0_eq : (box12112_10_gram433_left.bind (run row12112Orientation.signs 8 0xb387b873b387b873b263b362b2632130)) = box12112_10_gram434_run0 := by decide +kernel

private theorem box12112_10_gram434_run : box12112_10_gram433_left.bind (run row12112Orientation.signs 8 0xb387b873b387b873b263b362b2632130) = box12112_10_gram434_run0 :=
  box12112_10_gram434_run0_eq

private def box12112_10_gram434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram434_run0 0 0 3 6 (85603011320107) false).map Grid.toRows)
private def box12112_10_gram434_left : Option (Grid 12) := box12112_10_gram434_leftRows.map Grid.ofRows
private theorem box12112_10_gram434_left_eq : splitChild? row12112Orientation.signs box12112_10_gram434_run0 0 0 3 6 (85603011320107) false = box12112_10_gram434_left := by decide +kernel

private def box12112_10_gram434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram434_run0 0 0 3 6 (85603011320107) true).map Grid.toRows)
private def box12112_10_gram434_right : Option (Grid 12) := box12112_10_gram434_rightRows.map Grid.ofRows
private theorem box12112_10_gram434_right_eq : splitChild? row12112Orientation.signs box12112_10_gram434_run0 0 0 3 6 (85603011320107) true = box12112_10_gram434_right := by decide +kernel

private def box12112_10_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram434_left.bind (run row12112Orientation.signs 32 0x51bab1a5a194b563b3729172a152b532b132713251322130a2b832b6a8b5728582b372b3b873b5637563b26376b2b372728582b372b3b8737563b2637263b372728576b382b3b873b2637263516351b2b372b362b13275b8728576b382b3b873b563b2637263b372b36275b8728576b3b873b563b263b372b36275b8b873b563b263b372b362b263b372b362b263b37272857563b26372637683b17365326132))).map Grid.toRows)
private def box12112_10_gram435_run0 : Option (Grid 12) := box12112_10_gram435_run0Rows.map Grid.ofRows
private theorem box12112_10_gram435_run0_eq : (box12112_10_gram434_left.bind (run row12112Orientation.signs 32 0x51bab1a5a194b563b3729172a152b532b132713251322130a2b832b6a8b5728582b372b3b873b5637563b26376b2b372728582b372b3b8737563b2637263b372728576b382b3b873b2637263516351b2b372b362b13275b8728576b382b3b873b563b2637263b372b36275b8728576b3b873b563b263b372b36275b8b873b563b263b372b362b263b372b362b263b37272857563b26372637683b17365326132)) = box12112_10_gram435_run0 := by decide +kernel

private def box12112_10_gram435_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram435_run0.bind (run row12112Orientation.signs 32 0x51bab1a5a194b563b3729172a152b532b132713251322130a2b832b6a8b5728582b372b3b873b5637563b26376b2b372728582b372b3b8737563b2637263b372728576b382b3b873b2637263516351b2b372b362b13275b8728576b382b3b873))).map Grid.toRows)
private def box12112_10_gram435_run32 : Option (Grid 12) := box12112_10_gram435_run32Rows.map Grid.ofRows
private theorem box12112_10_gram435_run32_eq : (box12112_10_gram435_run0.bind (run row12112Orientation.signs 32 0x51bab1a5a194b563b3729172a152b532b132713251322130a2b832b6a8b5728582b372b3b873b5637563b26376b2b372728582b372b3b8737563b2637263b372728576b382b3b873b2637263516351b2b372b362b13275b8728576b382b3b873)) = box12112_10_gram435_run32 := by decide +kernel

private def box12112_10_gram435_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram435_run32.bind (run row12112Orientation.signs 16 0x51bab1a5a194b563b3729172a152b532b132713251322130a2b832b6a8b57285))).map Grid.toRows)
private def box12112_10_gram435_run64 : Option (Grid 12) := box12112_10_gram435_run64Rows.map Grid.ofRows
private theorem box12112_10_gram435_run64_eq : (box12112_10_gram435_run32.bind (run row12112Orientation.signs 16 0x51bab1a5a194b563b3729172a152b532b132713251322130a2b832b6a8b57285)) = box12112_10_gram435_run64 := by decide +kernel

private theorem box12112_10_gram435_run : box12112_10_gram434_left.bind (run row12112Orientation.signs 80 0x51bab1a5a194b563b3729172a152b532b132713251322130a2b832b6a8b5728582b372b3b873b5637563b26376b2b372728582b372b3b8737563b2637263b372728576b382b3b873b2637263516351b2b372b362b13275b8728576b382b3b873b563b2637263b372b36275b8728576b3b873b563b263b372b36275b8b873b563b263b372b362b263b372b362b263b37272857563b26372637683b17365326132) = box12112_10_gram435_run64 :=
  run_from_eq row12112Orientation.signs 32 48 0x51bab1a5a194b563b3729172a152b532b132713251322130a2b832b6a8b5728582b372b3b873b5637563b26376b2b372728582b372b3b8737563b2637263b372728576b382b3b873b2637263516351b2b372b362b13275b8728576b382b3b873b563b2637263b372b36275b8728576b3b873b563b263b372b36275b8b873b563b263b372b362b263b372b362b263b37272857563b26372637683b17365326132 box12112_10_gram435_run0_eq (run_from_eq row12112Orientation.signs 32 16 0x51bab1a5a194b563b3729172a152b532b132713251322130a2b832b6a8b5728582b372b3b873b5637563b26376b2b372728582b372b3b8737563b2637263b372728576b382b3b873b2637263516351b2b372b362b13275b8728576b382b3b873 box12112_10_gram435_run32_eq (box12112_10_gram435_run64_eq))

def box12112_10_gram435 : Tree 12 := .close 80 0x51bab1a5a194b563b3729172a152b532b132713251322130a2b832b6a8b5728582b372b3b873b5637563b26376b2b372728582b372b3b8737563b2637263b372728576b382b3b873b2637263516351b2b372b362b13275b8728576b382b3b873b563b2637263b372b36275b8728576b3b873b563b263b372b36275b8b873b563b263b372b362b263b372b362b263b37272857563b26372637683b17365326132
private theorem box12112_10_gram435_checked : box12112_10_gram435.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram434_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram435_run (by decide +kernel)

private def box12112_10_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram434_right.bind (run row12112Orientation.signs 17 0x32b6b273b372b36272857563b2637263b372b362728576837563b2637263b3626532))).map Grid.toRows)
private def box12112_10_gram436_run0 : Option (Grid 12) := box12112_10_gram436_run0Rows.map Grid.ofRows
private theorem box12112_10_gram436_run0_eq : (box12112_10_gram434_right.bind (run row12112Orientation.signs 17 0x32b6b273b372b36272857563b2637263b372b362728576837563b2637263b3626532)) = box12112_10_gram436_run0 := by decide +kernel

private theorem box12112_10_gram436_run : box12112_10_gram434_right.bind (run row12112Orientation.signs 17 0x32b6b273b372b36272857563b2637263b372b362728576837563b2637263b3626532) = box12112_10_gram436_run0 :=
  box12112_10_gram436_run0_eq

def box12112_10_gram436 : Tree 12 := .close 17 0x32b6b273b372b36272857563b2637263b372b362728576837563b2637263b3626532
private theorem box12112_10_gram436_checked : box12112_10_gram436.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram434_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram436_run (by decide +kernel)

def box12112_10_gram434 : Tree 12 := .split 8 0xb387b873b387b873b263b362b2632130 3 6 (85603011320107) box12112_10_gram435 box12112_10_gram436
private theorem box12112_10_gram434_checked : box12112_10_gram434.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram433_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram434_run box12112_10_gram434_left_eq box12112_10_gram434_right_eq box12112_10_gram435_checked box12112_10_gram436_checked

private def box12112_10_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram433_right.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_10_gram437_run0 : Option (Grid 12) := box12112_10_gram437_run0Rows.map Grid.ofRows
private theorem box12112_10_gram437_run0_eq : (box12112_10_gram433_right.bind (run row12112Orientation.signs 1 0x2130)) = box12112_10_gram437_run0 := by decide +kernel

private theorem box12112_10_gram437_run : box12112_10_gram433_right.bind (run row12112Orientation.signs 1 0x2130) = box12112_10_gram437_run0 :=
  box12112_10_gram437_run0_eq

private def box12112_10_gram437_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram437_run0 0 0 3 6 (85603011320107) false).map Grid.toRows)
private def box12112_10_gram437_left : Option (Grid 12) := box12112_10_gram437_leftRows.map Grid.ofRows
private theorem box12112_10_gram437_left_eq : splitChild? row12112Orientation.signs box12112_10_gram437_run0 0 0 3 6 (85603011320107) false = box12112_10_gram437_left := by decide +kernel

private def box12112_10_gram437_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram437_run0 0 0 3 6 (85603011320107) true).map Grid.toRows)
private def box12112_10_gram437_right : Option (Grid 12) := box12112_10_gram437_rightRows.map Grid.ofRows
private theorem box12112_10_gram437_right_eq : splitChild? row12112Orientation.signs box12112_10_gram437_run0 0 0 3 6 (85603011320107) true = box12112_10_gram437_right := by decide +kernel

private def box12112_10_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram437_left.bind (run row12112Orientation.signs 7 0x7563726351327683516265326132))).map Grid.toRows)
private def box12112_10_gram438_run0 : Option (Grid 12) := box12112_10_gram438_run0Rows.map Grid.ofRows
private theorem box12112_10_gram438_run0_eq : (box12112_10_gram437_left.bind (run row12112Orientation.signs 7 0x7563726351327683516265326132)) = box12112_10_gram438_run0 := by decide +kernel

private theorem box12112_10_gram438_run : box12112_10_gram437_left.bind (run row12112Orientation.signs 7 0x7563726351327683516265326132) = box12112_10_gram438_run0 :=
  box12112_10_gram438_run0_eq

private def box12112_10_gram438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram438_run0 0 0 2 8 (-135756195730785) false).map Grid.toRows)
private def box12112_10_gram438_left : Option (Grid 12) := box12112_10_gram438_leftRows.map Grid.ofRows
private theorem box12112_10_gram438_left_eq : splitChild? row12112Orientation.signs box12112_10_gram438_run0 0 0 2 8 (-135756195730785) false = box12112_10_gram438_left := by decide +kernel

private def box12112_10_gram438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram438_run0 0 0 2 8 (-135756195730785) true).map Grid.toRows)
private def box12112_10_gram438_right : Option (Grid 12) := box12112_10_gram438_rightRows.map Grid.ofRows
private theorem box12112_10_gram438_right_eq : splitChild? row12112Orientation.signs box12112_10_gram438_run0 0 0 2 8 (-135756195730785) true = box12112_10_gram438_right := by decide +kernel

private def box12112_10_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram438_left.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b3727285b263b372b16275217285b263752172857283))).map Grid.toRows)
private def box12112_10_gram439_run0 : Option (Grid 12) := box12112_10_gram439_run0Rows.map Grid.ofRows
private theorem box12112_10_gram439_run0_eq : (box12112_10_gram438_left.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b3727285b263b372b16275217285b263752172857283)) = box12112_10_gram439_run0 := by decide +kernel

private theorem box12112_10_gram439_run : box12112_10_gram438_left.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b3727285b263b372b16275217285b263752172857283) = box12112_10_gram439_run0 :=
  box12112_10_gram439_run0_eq

private def box12112_10_gram439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram439_run0 0 0 2 3 (62956043410817) false).map Grid.toRows)
private def box12112_10_gram439_left : Option (Grid 12) := box12112_10_gram439_leftRows.map Grid.ofRows
private theorem box12112_10_gram439_left_eq : splitChild? row12112Orientation.signs box12112_10_gram439_run0 0 0 2 3 (62956043410817) false = box12112_10_gram439_left := by decide +kernel

private def box12112_10_gram439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram439_run0 0 0 2 3 (62956043410817) true).map Grid.toRows)
private def box12112_10_gram439_right : Option (Grid 12) := box12112_10_gram439_rightRows.map Grid.ofRows
private theorem box12112_10_gram439_right_eq : splitChild? row12112Orientation.signs box12112_10_gram439_run0 0 0 2 3 (62956043410817) true = box12112_10_gram439_right := by decide +kernel

private def box12112_10_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram439_left.bind (run row12112Orientation.signs 23 0xb1a2a152a2b1a25151bab172a152a2b1b1a57285a1947283b563b263b372b1729162753265326132513292712130))).map Grid.toRows)
private def box12112_10_gram440_run0 : Option (Grid 12) := box12112_10_gram440_run0Rows.map Grid.ofRows
private theorem box12112_10_gram440_run0_eq : (box12112_10_gram439_left.bind (run row12112Orientation.signs 23 0xb1a2a152a2b1a25151bab172a152a2b1b1a57285a1947283b563b263b372b1729162753265326132513292712130)) = box12112_10_gram440_run0 := by decide +kernel

private theorem box12112_10_gram440_run : box12112_10_gram439_left.bind (run row12112Orientation.signs 23 0xb1a2a152a2b1a25151bab172a152a2b1b1a57285a1947283b563b263b372b1729162753265326132513292712130) = box12112_10_gram440_run0 :=
  box12112_10_gram440_run0_eq

def box12112_10_gram440 : Tree 12 := .close 23 0xb1a2a152a2b1a25151bab172a152a2b1b1a57285a1947283b563b263b372b1729162753265326132513292712130
private theorem box12112_10_gram440_checked : box12112_10_gram440.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram439_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram440_run (by decide +kernel)

private def box12112_10_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram439_right.bind (run row12112Orientation.signs 30 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b321b1a57285a19472837183b563b263b172916281527532653281326132513292712130))).map Grid.toRows)
private def box12112_10_gram441_run0 : Option (Grid 12) := box12112_10_gram441_run0Rows.map Grid.ofRows
private theorem box12112_10_gram441_run0_eq : (box12112_10_gram439_right.bind (run row12112Orientation.signs 30 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b321b1a57285a19472837183b563b263b172916281527532653281326132513292712130)) = box12112_10_gram441_run0 := by decide +kernel

private theorem box12112_10_gram441_run : box12112_10_gram439_right.bind (run row12112Orientation.signs 30 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b321b1a57285a19472837183b563b263b172916281527532653281326132513292712130) = box12112_10_gram441_run0 :=
  box12112_10_gram441_run0_eq

def box12112_10_gram441 : Tree 12 := .close 30 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b321b1a57285a19472837183b563b263b172916281527532653281326132513292712130
private theorem box12112_10_gram441_checked : box12112_10_gram441.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram439_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram441_run (by decide +kernel)

def box12112_10_gram439 : Tree 12 := .split 18 0xb263b372b263b372b263b372b263b3727285b263b372b16275217285b263752172857283 2 3 (62956043410817) box12112_10_gram440 box12112_10_gram441
private theorem box12112_10_gram439_checked : box12112_10_gram439.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram438_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram439_run box12112_10_gram439_left_eq box12112_10_gram439_right_eq box12112_10_gram440_checked box12112_10_gram441_checked

private def box12112_10_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram438_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_10_gram442_run0 : Option (Grid 12) := box12112_10_gram442_run0Rows.map Grid.ofRows
private theorem box12112_10_gram442_run0_eq : (box12112_10_gram438_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_10_gram442_run0 := by decide +kernel

private theorem box12112_10_gram442_run : box12112_10_gram438_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_10_gram442_run0 :=
  box12112_10_gram442_run0_eq

private def box12112_10_gram442_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram442_run0 0 0 2 3 (62956043410817) false).map Grid.toRows)
private def box12112_10_gram442_left : Option (Grid 12) := box12112_10_gram442_leftRows.map Grid.ofRows
private theorem box12112_10_gram442_left_eq : splitChild? row12112Orientation.signs box12112_10_gram442_run0 0 0 2 3 (62956043410817) false = box12112_10_gram442_left := by decide +kernel

private def box12112_10_gram442_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram442_run0 0 0 2 3 (62956043410817) true).map Grid.toRows)
private def box12112_10_gram442_right : Option (Grid 12) := box12112_10_gram442_rightRows.map Grid.ofRows
private theorem box12112_10_gram442_right_eq : splitChild? row12112Orientation.signs box12112_10_gram442_run0 0 0 2 3 (62956043410817) true = box12112_10_gram442_right := by decide +kernel

private def box12112_10_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram442_left.bind (run row12112Orientation.signs 17 0x21b7b1a5b563b263b3727132a1947283b2637263b162916265326132513292712130))).map Grid.toRows)
private def box12112_10_gram443_run0 : Option (Grid 12) := box12112_10_gram443_run0Rows.map Grid.ofRows
private theorem box12112_10_gram443_run0_eq : (box12112_10_gram442_left.bind (run row12112Orientation.signs 17 0x21b7b1a5b563b263b3727132a1947283b2637263b162916265326132513292712130)) = box12112_10_gram443_run0 := by decide +kernel

private theorem box12112_10_gram443_run : box12112_10_gram442_left.bind (run row12112Orientation.signs 17 0x21b7b1a5b563b263b3727132a1947283b2637263b162916265326132513292712130) = box12112_10_gram443_run0 :=
  box12112_10_gram443_run0_eq

def box12112_10_gram443 : Tree 12 := .close 17 0x21b7b1a5b563b263b3727132a1947283b2637263b162916265326132513292712130
private theorem box12112_10_gram443_checked : box12112_10_gram443.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram442_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram443_run (by decide +kernel)

private def box12112_10_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram442_right.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b321b1a5b563b263b372b172b263b3727285b263b3727521b160a1947283b263b0639162653261325132603292712130))).map Grid.toRows)
private def box12112_10_gram444_run0 : Option (Grid 12) := box12112_10_gram444_run0Rows.map Grid.ofRows
private theorem box12112_10_gram444_run0_eq : (box12112_10_gram442_right.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b321b1a5b563b263b372b172b263b3727285b263b3727521b160a1947283b263b0639162653261325132603292712130)) = box12112_10_gram444_run0 := by decide +kernel

private def box12112_10_gram444_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram444_run0.bind (run row12112Orientation.signs 4 0xb1a2a152a2b1a251))).map Grid.toRows)
private def box12112_10_gram444_run32 : Option (Grid 12) := box12112_10_gram444_run32Rows.map Grid.ofRows
private theorem box12112_10_gram444_run32_eq : (box12112_10_gram444_run0.bind (run row12112Orientation.signs 4 0xb1a2a152a2b1a251)) = box12112_10_gram444_run32 := by decide +kernel

private theorem box12112_10_gram444_run : box12112_10_gram442_right.bind (run row12112Orientation.signs 36 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b321b1a5b563b263b372b172b263b3727285b263b3727521b160a1947283b263b0639162653261325132603292712130) = box12112_10_gram444_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b321b1a5b563b263b372b172b263b3727285b263b3727521b160a1947283b263b0639162653261325132603292712130 box12112_10_gram444_run0_eq (box12112_10_gram444_run32_eq)

def box12112_10_gram444 : Tree 12 := .close 36 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b321b1a5b563b263b372b172b263b3727285b263b3727521b160a1947283b263b0639162653261325132603292712130
private theorem box12112_10_gram444_checked : box12112_10_gram444.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram442_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram444_run (by decide +kernel)

def box12112_10_gram442 : Tree 12 := .split 1 0x7285 2 3 (62956043410817) box12112_10_gram443 box12112_10_gram444
private theorem box12112_10_gram442_checked : box12112_10_gram442.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram438_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram442_run box12112_10_gram442_left_eq box12112_10_gram442_right_eq box12112_10_gram443_checked box12112_10_gram444_checked

def box12112_10_gram438 : Tree 12 := .split 7 0x7563726351327683516265326132 2 8 (-135756195730785) box12112_10_gram439 box12112_10_gram442
private theorem box12112_10_gram438_checked : box12112_10_gram438.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram437_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram438_run box12112_10_gram438_left_eq box12112_10_gram438_right_eq box12112_10_gram439_checked box12112_10_gram442_checked

private def box12112_10_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram437_right.bind (run row12112Orientation.signs 9 0xb12075637263b06376835162653261326032))).map Grid.toRows)
private def box12112_10_gram445_run0 : Option (Grid 12) := box12112_10_gram445_run0Rows.map Grid.ofRows
private theorem box12112_10_gram445_run0_eq : (box12112_10_gram437_right.bind (run row12112Orientation.signs 9 0xb12075637263b06376835162653261326032)) = box12112_10_gram445_run0 := by decide +kernel

private theorem box12112_10_gram445_run : box12112_10_gram437_right.bind (run row12112Orientation.signs 9 0xb12075637263b06376835162653261326032) = box12112_10_gram445_run0 :=
  box12112_10_gram445_run0_eq

private def box12112_10_gram445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram445_run0 0 0 2 8 (-135756195730785) false).map Grid.toRows)
private def box12112_10_gram445_left : Option (Grid 12) := box12112_10_gram445_leftRows.map Grid.ofRows
private theorem box12112_10_gram445_left_eq : splitChild? row12112Orientation.signs box12112_10_gram445_run0 0 0 2 8 (-135756195730785) false = box12112_10_gram445_left := by decide +kernel

private def box12112_10_gram445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram445_run0 0 0 2 8 (-135756195730785) true).map Grid.toRows)
private def box12112_10_gram445_right : Option (Grid 12) := box12112_10_gram445_rightRows.map Grid.ofRows
private theorem box12112_10_gram445_right_eq : splitChild? row12112Orientation.signs box12112_10_gram445_run0 0 0 2 8 (-135756195730785) true = box12112_10_gram445_right := by decide +kernel

private def box12112_10_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram445_left.bind (run row12112Orientation.signs 19 0xb263b372b362b263b372b362b263b372b362b263b372b263b372b362b263b372b26372857283))).map Grid.toRows)
private def box12112_10_gram446_run0 : Option (Grid 12) := box12112_10_gram446_run0Rows.map Grid.ofRows
private theorem box12112_10_gram446_run0_eq : (box12112_10_gram445_left.bind (run row12112Orientation.signs 19 0xb263b372b362b263b372b362b263b372b362b263b372b263b372b362b263b372b26372857283)) = box12112_10_gram446_run0 := by decide +kernel

private theorem box12112_10_gram446_run : box12112_10_gram445_left.bind (run row12112Orientation.signs 19 0xb263b372b362b263b372b362b263b372b362b263b372b263b372b362b263b372b26372857283) = box12112_10_gram446_run0 :=
  box12112_10_gram446_run0_eq

private def box12112_10_gram446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram446_run0 0 0 2 3 (62956043410817) false).map Grid.toRows)
private def box12112_10_gram446_left : Option (Grid 12) := box12112_10_gram446_leftRows.map Grid.ofRows
private theorem box12112_10_gram446_left_eq : splitChild? row12112Orientation.signs box12112_10_gram446_run0 0 0 2 3 (62956043410817) false = box12112_10_gram446_left := by decide +kernel

private def box12112_10_gram446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram446_run0 0 0 2 3 (62956043410817) true).map Grid.toRows)
private def box12112_10_gram446_right : Option (Grid 12) := box12112_10_gram446_rightRows.map Grid.ofRows
private theorem box12112_10_gram446_right_eq : splitChild? row12112Orientation.signs box12112_10_gram446_run0 0 0 2 3 (62956043410817) true = box12112_10_gram446_right := by decide +kernel

private def box12112_10_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram446_left.bind (run row12112Orientation.signs 22 0xb1a5a194b583b873b372b1729172a152b53271325132a2b8a8b5728572b3b873b5637563b263b372b3626532))).map Grid.toRows)
private def box12112_10_gram447_run0 : Option (Grid 12) := box12112_10_gram447_run0Rows.map Grid.ofRows
private theorem box12112_10_gram447_run0_eq : (box12112_10_gram446_left.bind (run row12112Orientation.signs 22 0xb1a5a194b583b873b372b1729172a152b53271325132a2b8a8b5728572b3b873b5637563b263b372b3626532)) = box12112_10_gram447_run0 := by decide +kernel

private theorem box12112_10_gram447_run : box12112_10_gram446_left.bind (run row12112Orientation.signs 22 0xb1a5a194b583b873b372b1729172a152b53271325132a2b8a8b5728572b3b873b5637563b263b372b3626532) = box12112_10_gram447_run0 :=
  box12112_10_gram447_run0_eq

def box12112_10_gram447 : Tree 12 := .close 22 0xb1a5a194b583b873b372b1729172a152b53271325132a2b8a8b5728572b3b873b5637563b263b372b3626532
private theorem box12112_10_gram447_checked : box12112_10_gram447.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram446_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram447_run (by decide +kernel)

private def box12112_10_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram446_right.bind (run row12112Orientation.signs 32 0xb2a1a25151bab1a5b563b263a1b2b372b172a152a2b1a251b321b1a57285a19472837183b5637563b263b372b172b36291628152653281326132513292712130))).map Grid.toRows)
private def box12112_10_gram448_run0 : Option (Grid 12) := box12112_10_gram448_run0Rows.map Grid.ofRows
private theorem box12112_10_gram448_run0_eq : (box12112_10_gram446_right.bind (run row12112Orientation.signs 32 0xb2a1a25151bab1a5b563b263a1b2b372b172a152a2b1a251b321b1a57285a19472837183b5637563b263b372b172b36291628152653281326132513292712130)) = box12112_10_gram448_run0 := by decide +kernel

private theorem box12112_10_gram448_run : box12112_10_gram446_right.bind (run row12112Orientation.signs 32 0xb2a1a25151bab1a5b563b263a1b2b372b172a152a2b1a251b321b1a57285a19472837183b5637563b263b372b172b36291628152653281326132513292712130) = box12112_10_gram448_run0 :=
  box12112_10_gram448_run0_eq

def box12112_10_gram448 : Tree 12 := .close 32 0xb2a1a25151bab1a5b563b263a1b2b372b172a152a2b1a251b321b1a57285a19472837183b5637563b263b372b172b36291628152653281326132513292712130
private theorem box12112_10_gram448_checked : box12112_10_gram448.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram446_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram448_run (by decide +kernel)

def box12112_10_gram446 : Tree 12 := .split 19 0xb263b372b362b263b372b362b263b372b362b263b372b263b372b362b263b372b26372857283 2 3 (62956043410817) box12112_10_gram447 box12112_10_gram448
private theorem box12112_10_gram446_checked : box12112_10_gram446.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram445_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram446_run box12112_10_gram446_left_eq box12112_10_gram446_right_eq box12112_10_gram447_checked box12112_10_gram448_checked

private def box12112_10_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram445_right.bind (run row12112Orientation.signs 13 0xb263b372b362b263b372b362b263b372b263b372b362b2637285))).map Grid.toRows)
private def box12112_10_gram449_run0 : Option (Grid 12) := box12112_10_gram449_run0Rows.map Grid.ofRows
private theorem box12112_10_gram449_run0_eq : (box12112_10_gram445_right.bind (run row12112Orientation.signs 13 0xb263b372b362b263b372b362b263b372b263b372b362b2637285)) = box12112_10_gram449_run0 := by decide +kernel

private theorem box12112_10_gram449_run : box12112_10_gram445_right.bind (run row12112Orientation.signs 13 0xb263b372b362b263b372b362b263b372b263b372b362b2637285) = box12112_10_gram449_run0 :=
  box12112_10_gram449_run0_eq

private def box12112_10_gram449_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram449_run0 0 0 2 3 (62956043410817) false).map Grid.toRows)
private def box12112_10_gram449_left : Option (Grid 12) := box12112_10_gram449_leftRows.map Grid.ofRows
private theorem box12112_10_gram449_left_eq : splitChild? row12112Orientation.signs box12112_10_gram449_run0 0 0 2 3 (62956043410817) false = box12112_10_gram449_left := by decide +kernel

private def box12112_10_gram449_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram449_run0 0 0 2 3 (62956043410817) true).map Grid.toRows)
private def box12112_10_gram449_right : Option (Grid 12) := box12112_10_gram449_rightRows.map Grid.ofRows
private theorem box12112_10_gram449_right_eq : splitChild? row12112Orientation.signs box12112_10_gram449_run0 0 0 2 3 (62956043410817) true = box12112_10_gram449_right := by decide +kernel

private def box12112_10_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram449_left.bind (run row12112Orientation.signs 6 0x328772b37283b263b372b362))).map Grid.toRows)
private def box12112_10_gram450_run0 : Option (Grid 12) := box12112_10_gram450_run0Rows.map Grid.ofRows
private theorem box12112_10_gram450_run0_eq : (box12112_10_gram449_left.bind (run row12112Orientation.signs 6 0x328772b37283b263b372b362)) = box12112_10_gram450_run0 := by decide +kernel

private theorem box12112_10_gram450_run : box12112_10_gram449_left.bind (run row12112Orientation.signs 6 0x328772b37283b263b372b362) = box12112_10_gram450_run0 :=
  box12112_10_gram450_run0_eq

def box12112_10_gram450 : Tree 12 := .close 6 0x328772b37283b263b372b362
private theorem box12112_10_gram450_checked : box12112_10_gram450.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram449_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram450_run (by decide +kernel)

private def box12112_10_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram449_right.bind (run row12112Orientation.signs 30 0xb632b2a1a2513251b32151bab263a1b2b372b172a152a2b1a251b321b1a57285a194b5637563b2637263b372b172b362916265326132513292712130))).map Grid.toRows)
private def box12112_10_gram451_run0 : Option (Grid 12) := box12112_10_gram451_run0Rows.map Grid.ofRows
private theorem box12112_10_gram451_run0_eq : (box12112_10_gram449_right.bind (run row12112Orientation.signs 30 0xb632b2a1a2513251b32151bab263a1b2b372b172a152a2b1a251b321b1a57285a194b5637563b2637263b372b172b362916265326132513292712130)) = box12112_10_gram451_run0 := by decide +kernel

private theorem box12112_10_gram451_run : box12112_10_gram449_right.bind (run row12112Orientation.signs 30 0xb632b2a1a2513251b32151bab263a1b2b372b172a152a2b1a251b321b1a57285a194b5637563b2637263b372b172b362916265326132513292712130) = box12112_10_gram451_run0 :=
  box12112_10_gram451_run0_eq

def box12112_10_gram451 : Tree 12 := .close 30 0xb632b2a1a2513251b32151bab263a1b2b372b172a152a2b1a251b321b1a57285a194b5637563b2637263b372b172b362916265326132513292712130
private theorem box12112_10_gram451_checked : box12112_10_gram451.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram449_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram451_run (by decide +kernel)

def box12112_10_gram449 : Tree 12 := .split 13 0xb263b372b362b263b372b362b263b372b263b372b362b2637285 2 3 (62956043410817) box12112_10_gram450 box12112_10_gram451
private theorem box12112_10_gram449_checked : box12112_10_gram449.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram445_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram449_run box12112_10_gram449_left_eq box12112_10_gram449_right_eq box12112_10_gram450_checked box12112_10_gram451_checked

def box12112_10_gram445 : Tree 12 := .split 9 0xb12075637263b06376835162653261326032 2 8 (-135756195730785) box12112_10_gram446 box12112_10_gram449
private theorem box12112_10_gram445_checked : box12112_10_gram445.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram437_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram445_run box12112_10_gram445_left_eq box12112_10_gram445_right_eq box12112_10_gram446_checked box12112_10_gram449_checked

def box12112_10_gram437 : Tree 12 := .split 1 0x2130 3 6 (85603011320107) box12112_10_gram438 box12112_10_gram445
private theorem box12112_10_gram437_checked : box12112_10_gram437.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram433_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram437_run box12112_10_gram437_left_eq box12112_10_gram437_right_eq box12112_10_gram438_checked box12112_10_gram445_checked

def box12112_10_gram433 : Tree 12 := .split 1 0x6582 2 3 (48298547019773) box12112_10_gram434 box12112_10_gram437
private theorem box12112_10_gram433_checked : box12112_10_gram433.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram421_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram433_run box12112_10_gram433_left_eq box12112_10_gram433_right_eq box12112_10_gram434_checked box12112_10_gram437_checked

def box12112_10_gram421 : Tree 12 := .split 1 0x6130 2 8 (-159110724029404) box12112_10_gram422 box12112_10_gram433
theorem box12112_10_gram421_checked : box12112_10_gram421.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram349_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram421_run box12112_10_gram421_left_eq box12112_10_gram421_right_eq box12112_10_gram422_checked box12112_10_gram433_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
