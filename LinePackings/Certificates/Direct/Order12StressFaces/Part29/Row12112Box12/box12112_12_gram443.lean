module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box12.Bounds

/-! # Gram checks for row 12112 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_12_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram367_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
private def box12112_12_gram443_run0 : Option (Grid 12) := box12112_12_gram443_run0Rows.map Grid.ofRows
private theorem box12112_12_gram443_run0_eq : (box12112_12_gram367_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_12_gram443_run0 := by decide +kernel

private theorem box12112_12_gram443_run : box12112_12_gram367_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_12_gram443_run0 :=
  box12112_12_gram443_run0_eq

private def box12112_12_gram443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram443_run0 0 0 2 8 (-159657939421677) false).map Grid.toRows)
private def box12112_12_gram443_left : Option (Grid 12) := box12112_12_gram443_leftRows.map Grid.ofRows
private theorem box12112_12_gram443_left_eq : splitChild? row12112Orientation.signs box12112_12_gram443_run0 0 0 2 8 (-159657939421677) false = box12112_12_gram443_left := by decide +kernel

private def box12112_12_gram443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram443_run0 0 0 2 8 (-159657939421677) true).map Grid.toRows)
private def box12112_12_gram443_right : Option (Grid 12) := box12112_12_gram443_rightRows.map Grid.ofRows
private theorem box12112_12_gram443_right_eq : splitChild? row12112Orientation.signs box12112_12_gram443_run0 0 0 2 8 (-159657939421677) true = box12112_12_gram443_right := by decide +kernel

private def box12112_12_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram443_left.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_12_gram444_run0 : Option (Grid 12) := box12112_12_gram444_run0Rows.map Grid.ofRows
private theorem box12112_12_gram444_run0_eq : (box12112_12_gram443_left.bind (run row12112Orientation.signs 1 0x8652)) = box12112_12_gram444_run0 := by decide +kernel

private theorem box12112_12_gram444_run : box12112_12_gram443_left.bind (run row12112Orientation.signs 1 0x8652) = box12112_12_gram444_run0 :=
  box12112_12_gram444_run0_eq

private def box12112_12_gram444_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram444_run0 0 0 2 3 (47772496462076) false).map Grid.toRows)
private def box12112_12_gram444_left : Option (Grid 12) := box12112_12_gram444_leftRows.map Grid.ofRows
private theorem box12112_12_gram444_left_eq : splitChild? row12112Orientation.signs box12112_12_gram444_run0 0 0 2 3 (47772496462076) false = box12112_12_gram444_left := by decide +kernel

private def box12112_12_gram444_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram444_run0 0 0 2 3 (47772496462076) true).map Grid.toRows)
private def box12112_12_gram444_right : Option (Grid 12) := box12112_12_gram444_rightRows.map Grid.ofRows
private theorem box12112_12_gram444_right_eq : splitChild? row12112Orientation.signs box12112_12_gram444_run0 0 0 2 3 (47772496462076) true = box12112_12_gram444_right := by decide +kernel

private def box12112_12_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram444_left.bind (run row12112Orientation.signs 3 0xb26372832130))).map Grid.toRows)
private def box12112_12_gram445_run0 : Option (Grid 12) := box12112_12_gram445_run0Rows.map Grid.ofRows
private theorem box12112_12_gram445_run0_eq : (box12112_12_gram444_left.bind (run row12112Orientation.signs 3 0xb26372832130)) = box12112_12_gram445_run0 := by decide +kernel

private theorem box12112_12_gram445_run : box12112_12_gram444_left.bind (run row12112Orientation.signs 3 0xb26372832130) = box12112_12_gram445_run0 :=
  box12112_12_gram445_run0_eq

private def box12112_12_gram445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram445_run0 0 0 3 6 (86250498329925) false).map Grid.toRows)
private def box12112_12_gram445_left : Option (Grid 12) := box12112_12_gram445_leftRows.map Grid.ofRows
private theorem box12112_12_gram445_left_eq : splitChild? row12112Orientation.signs box12112_12_gram445_run0 0 0 3 6 (86250498329925) false = box12112_12_gram445_left := by decide +kernel

private def box12112_12_gram445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram445_run0 0 0 3 6 (86250498329925) true).map Grid.toRows)
private def box12112_12_gram445_right : Option (Grid 12) := box12112_12_gram445_rightRows.map Grid.ofRows
private theorem box12112_12_gram445_right_eq : splitChild? row12112Orientation.signs box12112_12_gram445_run0 0 0 3 6 (86250498329925) true = box12112_12_gram445_right := by decide +kernel

private def box12112_12_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram445_left.bind (run row12112Orientation.signs 12 0xb387b873b1737563b362b3877683b873b263b36265326132))).map Grid.toRows)
private def box12112_12_gram446_run0 : Option (Grid 12) := box12112_12_gram446_run0Rows.map Grid.ofRows
private theorem box12112_12_gram446_run0_eq : (box12112_12_gram445_left.bind (run row12112Orientation.signs 12 0xb387b873b1737563b362b3877683b873b263b36265326132)) = box12112_12_gram446_run0 := by decide +kernel

private theorem box12112_12_gram446_run : box12112_12_gram445_left.bind (run row12112Orientation.signs 12 0xb387b873b1737563b362b3877683b873b263b36265326132) = box12112_12_gram446_run0 :=
  box12112_12_gram446_run0_eq

private def box12112_12_gram446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram446_run0 0 0 2 8 (-182923577977627) false).map Grid.toRows)
private def box12112_12_gram446_left : Option (Grid 12) := box12112_12_gram446_leftRows.map Grid.ofRows
private theorem box12112_12_gram446_left_eq : splitChild? row12112Orientation.signs box12112_12_gram446_run0 0 0 2 8 (-182923577977627) false = box12112_12_gram446_left := by decide +kernel

private def box12112_12_gram446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram446_run0 0 0 2 8 (-182923577977627) true).map Grid.toRows)
private def box12112_12_gram446_right : Option (Grid 12) := box12112_12_gram446_rightRows.map Grid.ofRows
private theorem box12112_12_gram446_right_eq : splitChild? row12112Orientation.signs box12112_12_gram446_run0 0 0 2 8 (-182923577977627) true = box12112_12_gram446_right := by decide +kernel

private def box12112_12_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram446_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_12_gram447_run0 : Option (Grid 12) := box12112_12_gram447_run0Rows.map Grid.ofRows
private theorem box12112_12_gram447_run0_eq : (box12112_12_gram446_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_12_gram447_run0 := by decide +kernel

private theorem box12112_12_gram447_run : box12112_12_gram446_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_12_gram447_run0 :=
  box12112_12_gram447_run0_eq

def box12112_12_gram447 : Tree 12 := .close 1 0x8120
private theorem box12112_12_gram447_checked : box12112_12_gram447.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram446_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram447_run (by decide +kernel)

private def box12112_12_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram446_right.bind (run row12112Orientation.signs 32 0xa8b5516351b2b132b563b263b372b36272857563b26376b2b372b3627285b8737563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b37272857563b26376b2b372b3627285b263b372b36275327285b263b372b36275327285b263))).map Grid.toRows)
private def box12112_12_gram448_run0 : Option (Grid 12) := box12112_12_gram448_run0Rows.map Grid.ofRows
private theorem box12112_12_gram448_run0_eq : (box12112_12_gram446_right.bind (run row12112Orientation.signs 32 0xa8b5516351b2b132b563b263b372b36272857563b26376b2b372b3627285b8737563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b37272857563b26376b2b372b3627285b263b372b36275327285b263b372b36275327285b263)) = box12112_12_gram448_run0 := by decide +kernel

private def box12112_12_gram448_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram448_run0.bind (run row12112Orientation.signs 30 0xa8b5516351b2b132b563b263b372b36272857563b26376b2b372b3627285b8737563b26376b2b372b36272857563b26376b2b372b36272857563b263))).map Grid.toRows)
private def box12112_12_gram448_run32 : Option (Grid 12) := box12112_12_gram448_run32Rows.map Grid.ofRows
private theorem box12112_12_gram448_run32_eq : (box12112_12_gram448_run0.bind (run row12112Orientation.signs 30 0xa8b5516351b2b132b563b263b372b36272857563b26376b2b372b3627285b8737563b26376b2b372b36272857563b26376b2b372b36272857563b263)) = box12112_12_gram448_run32 := by decide +kernel

private theorem box12112_12_gram448_run : box12112_12_gram446_right.bind (run row12112Orientation.signs 62 0xa8b5516351b2b132b563b263b372b36272857563b26376b2b372b3627285b8737563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b37272857563b26376b2b372b3627285b263b372b36275327285b263b372b36275327285b263) = box12112_12_gram448_run32 :=
  run_from_eq row12112Orientation.signs 32 30 0xa8b5516351b2b132b563b263b372b36272857563b26376b2b372b3627285b8737563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b37272857563b26376b2b372b3627285b263b372b36275327285b263b372b36275327285b263 box12112_12_gram448_run0_eq (box12112_12_gram448_run32_eq)

private def box12112_12_gram448_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram448_run32 0 0 2 3 (33918302274027) false).map Grid.toRows)
private def box12112_12_gram448_left : Option (Grid 12) := box12112_12_gram448_leftRows.map Grid.ofRows
private theorem box12112_12_gram448_left_eq : splitChild? row12112Orientation.signs box12112_12_gram448_run32 0 0 2 3 (33918302274027) false = box12112_12_gram448_left := by decide +kernel

private def box12112_12_gram448_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram448_run32 0 0 2 3 (33918302274027) true).map Grid.toRows)
private def box12112_12_gram448_right : Option (Grid 12) := box12112_12_gram448_rightRows.map Grid.ofRows
private theorem box12112_12_gram448_right_eq : splitChild? row12112Orientation.signs box12112_12_gram448_run32 0 0 2 3 (33918302274027) true = box12112_12_gram448_right := by decide +kernel

private def box12112_12_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram448_left.bind (run row12112Orientation.signs 29 0x51baa165a6b3b372a352a6326532b132a1325132a3b853b8a2b8a3b6a8b5a2857285b583b873756376b2b372b36272b3b263b372b36261322130))).map Grid.toRows)
private def box12112_12_gram449_run0 : Option (Grid 12) := box12112_12_gram449_run0Rows.map Grid.ofRows
private theorem box12112_12_gram449_run0_eq : (box12112_12_gram448_left.bind (run row12112Orientation.signs 29 0x51baa165a6b3b372a352a6326532b132a1325132a3b853b8a2b8a3b6a8b5a2857285b583b873756376b2b372b36272b3b263b372b36261322130)) = box12112_12_gram449_run0 := by decide +kernel

private theorem box12112_12_gram449_run : box12112_12_gram448_left.bind (run row12112Orientation.signs 29 0x51baa165a6b3b372a352a6326532b132a1325132a3b853b8a2b8a3b6a8b5a2857285b583b873756376b2b372b36272b3b263b372b36261322130) = box12112_12_gram449_run0 :=
  box12112_12_gram449_run0_eq

def box12112_12_gram449 : Tree 12 := .close 29 0x51baa165a6b3b372a352a6326532b132a1325132a3b853b8a2b8a3b6a8b5a2857285b583b873756376b2b372b36272b3b263b372b36261322130
private theorem box12112_12_gram449_checked : box12112_12_gram449.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram448_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram449_run (by decide +kernel)

private def box12112_12_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram448_right.bind (run row12112Orientation.signs 31 0x51bab1a5a194b563b3729172a1527132a2b1b1a57285a194b5637563b26376b2b372a1729172b132a2857285728371837563b26381526532813251322130))).map Grid.toRows)
private def box12112_12_gram450_run0 : Option (Grid 12) := box12112_12_gram450_run0Rows.map Grid.ofRows
private theorem box12112_12_gram450_run0_eq : (box12112_12_gram448_right.bind (run row12112Orientation.signs 31 0x51bab1a5a194b563b3729172a1527132a2b1b1a57285a194b5637563b26376b2b372a1729172b132a2857285728371837563b26381526532813251322130)) = box12112_12_gram450_run0 := by decide +kernel

private theorem box12112_12_gram450_run : box12112_12_gram448_right.bind (run row12112Orientation.signs 31 0x51bab1a5a194b563b3729172a1527132a2b1b1a57285a194b5637563b26376b2b372a1729172b132a2857285728371837563b26381526532813251322130) = box12112_12_gram450_run0 :=
  box12112_12_gram450_run0_eq

def box12112_12_gram450 : Tree 12 := .close 31 0x51bab1a5a194b563b3729172a1527132a2b1b1a57285a194b5637563b26376b2b372a1729172b132a2857285728371837563b26381526532813251322130
private theorem box12112_12_gram450_checked : box12112_12_gram450.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram448_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram450_run (by decide +kernel)

def box12112_12_gram448 : Tree 12 := .split 62 0xa8b5516351b2b132b563b263b372b36272857563b26376b2b372b3627285b8737563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b37272857563b26376b2b372b3627285b263b372b36275327285b263b372b36275327285b263 2 3 (33918302274027) box12112_12_gram449 box12112_12_gram450
private theorem box12112_12_gram448_checked : box12112_12_gram448.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram446_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram448_run box12112_12_gram448_left_eq box12112_12_gram448_right_eq box12112_12_gram449_checked box12112_12_gram450_checked

def box12112_12_gram446 : Tree 12 := .split 12 0xb387b873b1737563b362b3877683b873b263b36265326132 2 8 (-182923577977627) box12112_12_gram447 box12112_12_gram448
private theorem box12112_12_gram446_checked : box12112_12_gram446.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram445_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram446_run box12112_12_gram446_left_eq box12112_12_gram446_right_eq box12112_12_gram447_checked box12112_12_gram448_checked

private def box12112_12_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram445_right.bind (run row12112Orientation.signs 32 0xa3b853b8a3b7b387a28576b3b873b563b263b3626532a7b853b8b387b873b563b263b3626532b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362))).map Grid.toRows)
private def box12112_12_gram451_run0 : Option (Grid 12) := box12112_12_gram451_run0Rows.map Grid.ofRows
private theorem box12112_12_gram451_run0_eq : (box12112_12_gram445_right.bind (run row12112Orientation.signs 32 0xa3b853b8a3b7b387a28576b3b873b563b263b3626532a7b853b8b387b873b563b263b3626532b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362)) = box12112_12_gram451_run0 := by decide +kernel

private def box12112_12_gram451_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram451_run0.bind (run row12112Orientation.signs 3 0xa3b853b8a3b7))).map Grid.toRows)
private def box12112_12_gram451_run32 : Option (Grid 12) := box12112_12_gram451_run32Rows.map Grid.ofRows
private theorem box12112_12_gram451_run32_eq : (box12112_12_gram451_run0.bind (run row12112Orientation.signs 3 0xa3b853b8a3b7)) = box12112_12_gram451_run32 := by decide +kernel

private theorem box12112_12_gram451_run : box12112_12_gram445_right.bind (run row12112Orientation.signs 35 0xa3b853b8a3b7b387a28576b3b873b563b263b3626532a7b853b8b387b873b563b263b3626532b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362) = box12112_12_gram451_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0xa3b853b8a3b7b387a28576b3b873b563b263b3626532a7b853b8b387b873b563b263b3626532b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362 box12112_12_gram451_run0_eq (box12112_12_gram451_run32_eq)

private def box12112_12_gram451_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram451_run32 0 0 2 8 (-182923577977627) false).map Grid.toRows)
private def box12112_12_gram451_left : Option (Grid 12) := box12112_12_gram451_leftRows.map Grid.ofRows
private theorem box12112_12_gram451_left_eq : splitChild? row12112Orientation.signs box12112_12_gram451_run32 0 0 2 8 (-182923577977627) false = box12112_12_gram451_left := by decide +kernel

private def box12112_12_gram451_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram451_run32 0 0 2 8 (-182923577977627) true).map Grid.toRows)
private def box12112_12_gram451_right : Option (Grid 12) := box12112_12_gram451_rightRows.map Grid.ofRows
private theorem box12112_12_gram451_right_eq : splitChild? row12112Orientation.signs box12112_12_gram451_run32 0 0 2 8 (-182923577977627) true = box12112_12_gram451_right := by decide +kernel

private def box12112_12_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram451_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_12_gram452_run0 : Option (Grid 12) := box12112_12_gram452_run0Rows.map Grid.ofRows
private theorem box12112_12_gram452_run0_eq : (box12112_12_gram451_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_12_gram452_run0 := by decide +kernel

private theorem box12112_12_gram452_run : box12112_12_gram451_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_12_gram452_run0 :=
  box12112_12_gram452_run0_eq

def box12112_12_gram452 : Tree 12 := .close 1 0x8120
private theorem box12112_12_gram452_checked : box12112_12_gram452.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram451_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram452_run (by decide +kernel)

private def box12112_12_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram451_right.bind (run row12112Orientation.signs 32 0x21baa194b263a253b3729172b362b132a13271329271a3212130a3b8a2b832b6a8b5a3b5728575b372b3b583b873b563b263a253b3729172b362a132a3b853b8a8b57285b583b873b5637563b263a253b3626532))).map Grid.toRows)
private def box12112_12_gram453_run0 : Option (Grid 12) := box12112_12_gram453_run0Rows.map Grid.ofRows
private theorem box12112_12_gram453_run0_eq : (box12112_12_gram451_right.bind (run row12112Orientation.signs 32 0x21baa194b263a253b3729172b362b132a13271329271a3212130a3b8a2b832b6a8b5a3b5728575b372b3b583b873b563b263a253b3729172b362a132a3b853b8a8b57285b583b873b5637563b263a253b3626532)) = box12112_12_gram453_run0 := by decide +kernel

private def box12112_12_gram453_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram453_run0.bind (run row12112Orientation.signs 10 0x21baa194b263a253b3729172b362b132a1327132))).map Grid.toRows)
private def box12112_12_gram453_run32 : Option (Grid 12) := box12112_12_gram453_run32Rows.map Grid.ofRows
private theorem box12112_12_gram453_run32_eq : (box12112_12_gram453_run0.bind (run row12112Orientation.signs 10 0x21baa194b263a253b3729172b362b132a1327132)) = box12112_12_gram453_run32 := by decide +kernel

private theorem box12112_12_gram453_run : box12112_12_gram451_right.bind (run row12112Orientation.signs 42 0x21baa194b263a253b3729172b362b132a13271329271a3212130a3b8a2b832b6a8b5a3b5728575b372b3b583b873b563b263a253b3729172b362a132a3b853b8a8b57285b583b873b5637563b263a253b3626532) = box12112_12_gram453_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0x21baa194b263a253b3729172b362b132a13271329271a3212130a3b8a2b832b6a8b5a3b5728575b372b3b583b873b563b263a253b3729172b362a132a3b853b8a8b57285b583b873b5637563b263a253b3626532 box12112_12_gram453_run0_eq (box12112_12_gram453_run32_eq)

def box12112_12_gram453 : Tree 12 := .close 42 0x21baa194b263a253b3729172b362b132a13271329271a3212130a3b8a2b832b6a8b5a3b5728575b372b3b583b873b563b263a253b3729172b362a132a3b853b8a8b57285b583b873b5637563b263a253b3626532
private theorem box12112_12_gram453_checked : box12112_12_gram453.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram451_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram453_run (by decide +kernel)

def box12112_12_gram451 : Tree 12 := .split 35 0xa3b853b8a3b7b387a28576b3b873b563b263b3626532a7b853b8b387b873b563b263b3626532b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362 2 8 (-182923577977627) box12112_12_gram452 box12112_12_gram453
private theorem box12112_12_gram451_checked : box12112_12_gram451.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram445_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram451_run box12112_12_gram451_left_eq box12112_12_gram451_right_eq box12112_12_gram452_checked box12112_12_gram453_checked

def box12112_12_gram445 : Tree 12 := .split 3 0xb26372832130 3 6 (86250498329925) box12112_12_gram446 box12112_12_gram451
private theorem box12112_12_gram445_checked : box12112_12_gram445.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram444_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram445_run box12112_12_gram445_left_eq box12112_12_gram445_right_eq box12112_12_gram446_checked box12112_12_gram451_checked

private def box12112_12_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram444_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_12_gram454_run0 : Option (Grid 12) := box12112_12_gram454_run0Rows.map Grid.ofRows
private theorem box12112_12_gram454_run0_eq : (box12112_12_gram444_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_12_gram454_run0 := by decide +kernel

private theorem box12112_12_gram454_run : box12112_12_gram444_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_12_gram454_run0 :=
  box12112_12_gram454_run0_eq

def box12112_12_gram454 : Tree 12 := .close 1 0x8032
private theorem box12112_12_gram454_checked : box12112_12_gram454.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram444_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram454_run (by decide +kernel)

def box12112_12_gram444 : Tree 12 := .split 1 0x8652 2 3 (47772496462076) box12112_12_gram445 box12112_12_gram454
private theorem box12112_12_gram444_checked : box12112_12_gram444.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram443_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram444_run box12112_12_gram444_left_eq box12112_12_gram444_right_eq box12112_12_gram445_checked box12112_12_gram454_checked

private def box12112_12_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram443_right.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_12_gram455_run0 : Option (Grid 12) := box12112_12_gram455_run0Rows.map Grid.ofRows
private theorem box12112_12_gram455_run0_eq : (box12112_12_gram443_right.bind (run row12112Orientation.signs 1 0x6582)) = box12112_12_gram455_run0 := by decide +kernel

private theorem box12112_12_gram455_run : box12112_12_gram443_right.bind (run row12112Orientation.signs 1 0x6582) = box12112_12_gram455_run0 :=
  box12112_12_gram455_run0_eq

private def box12112_12_gram455_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram455_run0 0 0 2 3 (48864586992275) false).map Grid.toRows)
private def box12112_12_gram455_left : Option (Grid 12) := box12112_12_gram455_leftRows.map Grid.ofRows
private theorem box12112_12_gram455_left_eq : splitChild? row12112Orientation.signs box12112_12_gram455_run0 0 0 2 3 (48864586992275) false = box12112_12_gram455_left := by decide +kernel

private def box12112_12_gram455_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram455_run0 0 0 2 3 (48864586992275) true).map Grid.toRows)
private def box12112_12_gram455_right : Option (Grid 12) := box12112_12_gram455_rightRows.map Grid.ofRows
private theorem box12112_12_gram455_right_eq : splitChild? row12112Orientation.signs box12112_12_gram455_run0 0 0 2 3 (48864586992275) true = box12112_12_gram455_right := by decide +kernel

private def box12112_12_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram455_left.bind (run row12112Orientation.signs 14 0xb387b873b263b387b873b362b263b387b873b387b873b362b2632130))).map Grid.toRows)
private def box12112_12_gram456_run0 : Option (Grid 12) := box12112_12_gram456_run0Rows.map Grid.ofRows
private theorem box12112_12_gram456_run0_eq : (box12112_12_gram455_left.bind (run row12112Orientation.signs 14 0xb387b873b263b387b873b362b263b387b873b387b873b362b2632130)) = box12112_12_gram456_run0 := by decide +kernel

private theorem box12112_12_gram456_run : box12112_12_gram455_left.bind (run row12112Orientation.signs 14 0xb387b873b263b387b873b362b263b387b873b387b873b362b2632130) = box12112_12_gram456_run0 :=
  box12112_12_gram456_run0_eq

private def box12112_12_gram456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram456_run0 0 0 3 6 (86250498329925) false).map Grid.toRows)
private def box12112_12_gram456_left : Option (Grid 12) := box12112_12_gram456_leftRows.map Grid.ofRows
private theorem box12112_12_gram456_left_eq : splitChild? row12112Orientation.signs box12112_12_gram456_run0 0 0 3 6 (86250498329925) false = box12112_12_gram456_left := by decide +kernel

private def box12112_12_gram456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram456_run0 0 0 3 6 (86250498329925) true).map Grid.toRows)
private def box12112_12_gram456_right : Option (Grid 12) := box12112_12_gram456_rightRows.map Grid.ofRows
private theorem box12112_12_gram456_right_eq : splitChild? row12112Orientation.signs box12112_12_gram456_run0 0 0 3 6 (86250498329925) true = box12112_12_gram456_right := by decide +kernel

private def box12112_12_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram456_left.bind (run row12112Orientation.signs 32 0x728576b382b3b873b2637263b372b36275b8728576b382b3b873b563b2637263b372b36275b8728576b382b3b873b563b2637263516351b2b372b36275b8728576b3b873b563b263b372b362b13275b87285b873b563b263b372b36275b87285b873b563b263b372b36275b87285b873b563b263b372b36275b8b873b563b263b372b362b263b372b362b263b372b36272857563b2637263b362b3877683b873b173b263b36265326132))).map Grid.toRows)
private def box12112_12_gram457_run0 : Option (Grid 12) := box12112_12_gram457_run0Rows.map Grid.ofRows
private theorem box12112_12_gram457_run0_eq : (box12112_12_gram456_left.bind (run row12112Orientation.signs 32 0x728576b382b3b873b2637263b372b36275b8728576b382b3b873b563b2637263b372b36275b8728576b382b3b873b563b2637263516351b2b372b36275b8728576b3b873b563b263b372b362b13275b87285b873b563b263b372b36275b87285b873b563b263b372b36275b87285b873b563b263b372b36275b8b873b563b263b372b362b263b372b362b263b372b36272857563b2637263b362b3877683b873b173b263b36265326132)) = box12112_12_gram457_run0 := by decide +kernel

private def box12112_12_gram457_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram457_run0.bind (run row12112Orientation.signs 32 0x728576b382b3b873b2637263b372b36275b8728576b382b3b873b563b2637263b372b36275b8728576b382b3b873b563b2637263516351b2b372b36275b8728576b3b873b563b263b372b362b13275b87285b873b563b263b372b36275b87285b873b563b263b372b362))).map Grid.toRows)
private def box12112_12_gram457_run32 : Option (Grid 12) := box12112_12_gram457_run32Rows.map Grid.ofRows
private theorem box12112_12_gram457_run32_eq : (box12112_12_gram457_run0.bind (run row12112Orientation.signs 32 0x728576b382b3b873b2637263b372b36275b8728576b382b3b873b563b2637263b372b36275b8728576b382b3b873b563b2637263516351b2b372b36275b8728576b3b873b563b263b372b362b13275b87285b873b563b263b372b36275b87285b873b563b263b372b362)) = box12112_12_gram457_run32 := by decide +kernel

private def box12112_12_gram457_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram457_run32.bind (run row12112Orientation.signs 21 0x728576b382b3b873b2637263b372b36275b8728576b382b3b873b563b2637263b372b36275b8728576b3))).map Grid.toRows)
private def box12112_12_gram457_run64 : Option (Grid 12) := box12112_12_gram457_run64Rows.map Grid.ofRows
private theorem box12112_12_gram457_run64_eq : (box12112_12_gram457_run32.bind (run row12112Orientation.signs 21 0x728576b382b3b873b2637263b372b36275b8728576b382b3b873b563b2637263b372b36275b8728576b3)) = box12112_12_gram457_run64 := by decide +kernel

private theorem box12112_12_gram457_run : box12112_12_gram456_left.bind (run row12112Orientation.signs 85 0x728576b382b3b873b2637263b372b36275b8728576b382b3b873b563b2637263b372b36275b8728576b382b3b873b563b2637263516351b2b372b36275b8728576b3b873b563b263b372b362b13275b87285b873b563b263b372b36275b87285b873b563b263b372b36275b87285b873b563b263b372b36275b8b873b563b263b372b362b263b372b362b263b372b36272857563b2637263b362b3877683b873b173b263b36265326132) = box12112_12_gram457_run64 :=
  run_from_eq row12112Orientation.signs 32 53 0x728576b382b3b873b2637263b372b36275b8728576b382b3b873b563b2637263b372b36275b8728576b382b3b873b563b2637263516351b2b372b36275b8728576b3b873b563b263b372b362b13275b87285b873b563b263b372b36275b87285b873b563b263b372b36275b87285b873b563b263b372b36275b8b873b563b263b372b362b263b372b362b263b372b36272857563b2637263b362b3877683b873b173b263b36265326132 box12112_12_gram457_run0_eq (run_from_eq row12112Orientation.signs 32 21 0x728576b382b3b873b2637263b372b36275b8728576b382b3b873b563b2637263b372b36275b8728576b382b3b873b563b2637263516351b2b372b36275b8728576b3b873b563b263b372b362b13275b87285b873b563b263b372b36275b87285b873b563b263b372b362 box12112_12_gram457_run32_eq (box12112_12_gram457_run64_eq))

private def box12112_12_gram457_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram457_run64 0 0 2 8 (-140836026412112) false).map Grid.toRows)
private def box12112_12_gram457_left : Option (Grid 12) := box12112_12_gram457_leftRows.map Grid.ofRows
private theorem box12112_12_gram457_left_eq : splitChild? row12112Orientation.signs box12112_12_gram457_run64 0 0 2 8 (-140836026412112) false = box12112_12_gram457_left := by decide +kernel

private def box12112_12_gram457_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram457_run64 0 0 2 8 (-140836026412112) true).map Grid.toRows)
private def box12112_12_gram457_right : Option (Grid 12) := box12112_12_gram457_rightRows.map Grid.ofRows
private theorem box12112_12_gram457_right_eq : splitChild? row12112Orientation.signs box12112_12_gram457_run64 0 0 2 8 (-140836026412112) true = box12112_12_gram457_right := by decide +kernel

private def box12112_12_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram457_left.bind (run row12112Orientation.signs 32 0x21a5a194a2b3b3729172a352a3212130a3b8a2b832b67285a19472b3b8737563b26376b2b3729172b362a852a152713251322130a2b8a3b632b6a8b5728572b3b873b5637563b26376b2b372b362b532a285728572b37563b2637263b372b362))).map Grid.toRows)
private def box12112_12_gram458_run0 : Option (Grid 12) := box12112_12_gram458_run0Rows.map Grid.ofRows
private theorem box12112_12_gram458_run0_eq : (box12112_12_gram457_left.bind (run row12112Orientation.signs 32 0x21a5a194a2b3b3729172a352a3212130a3b8a2b832b67285a19472b3b8737563b26376b2b3729172b362a852a152713251322130a2b8a3b632b6a8b5728572b3b873b5637563b26376b2b372b362b532a285728572b37563b2637263b372b362)) = box12112_12_gram458_run0 := by decide +kernel

private def box12112_12_gram458_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram458_run0.bind (run row12112Orientation.signs 16 0x21a5a194a2b3b3729172a352a3212130a3b8a2b832b67285a19472b3b8737563))).map Grid.toRows)
private def box12112_12_gram458_run32 : Option (Grid 12) := box12112_12_gram458_run32Rows.map Grid.ofRows
private theorem box12112_12_gram458_run32_eq : (box12112_12_gram458_run0.bind (run row12112Orientation.signs 16 0x21a5a194a2b3b3729172a352a3212130a3b8a2b832b67285a19472b3b8737563)) = box12112_12_gram458_run32 := by decide +kernel

private theorem box12112_12_gram458_run : box12112_12_gram457_left.bind (run row12112Orientation.signs 48 0x21a5a194a2b3b3729172a352a3212130a3b8a2b832b67285a19472b3b8737563b26376b2b3729172b362a852a152713251322130a2b8a3b632b6a8b5728572b3b873b5637563b26376b2b372b362b532a285728572b37563b2637263b372b362) = box12112_12_gram458_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0x21a5a194a2b3b3729172a352a3212130a3b8a2b832b67285a19472b3b8737563b26376b2b3729172b362a852a152713251322130a2b8a3b632b6a8b5728572b3b873b5637563b26376b2b372b362b532a285728572b37563b2637263b372b362 box12112_12_gram458_run0_eq (box12112_12_gram458_run32_eq)

def box12112_12_gram458 : Tree 12 := .close 48 0x21a5a194a2b3b3729172a352a3212130a3b8a2b832b67285a19472b3b8737563b26376b2b3729172b362a852a152713251322130a2b8a3b632b6a8b5728572b3b873b5637563b26376b2b372b362b532a285728572b37563b2637263b372b362
private theorem box12112_12_gram458_checked : box12112_12_gram458.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram457_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram458_run (by decide +kernel)

private def box12112_12_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram457_right.bind (run row12112Orientation.signs 3 0xb873b382b832))).map Grid.toRows)
private def box12112_12_gram459_run0 : Option (Grid 12) := box12112_12_gram459_run0Rows.map Grid.ofRows
private theorem box12112_12_gram459_run0_eq : (box12112_12_gram457_right.bind (run row12112Orientation.signs 3 0xb873b382b832)) = box12112_12_gram459_run0 := by decide +kernel

private theorem box12112_12_gram459_run : box12112_12_gram457_right.bind (run row12112Orientation.signs 3 0xb873b382b832) = box12112_12_gram459_run0 :=
  box12112_12_gram459_run0_eq

def box12112_12_gram459 : Tree 12 := .close 3 0xb873b382b832
private theorem box12112_12_gram459_checked : box12112_12_gram459.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram457_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram459_run (by decide +kernel)

def box12112_12_gram457 : Tree 12 := .split 85 0x728576b382b3b873b2637263b372b36275b8728576b382b3b873b563b2637263b372b36275b8728576b382b3b873b563b2637263516351b2b372b36275b8728576b3b873b563b263b372b362b13275b87285b873b563b263b372b36275b87285b873b563b263b372b36275b87285b873b563b263b372b36275b8b873b563b263b372b362b263b372b362b263b372b36272857563b2637263b362b3877683b873b173b263b36265326132 2 8 (-140836026412112) box12112_12_gram458 box12112_12_gram459
private theorem box12112_12_gram457_checked : box12112_12_gram457.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram456_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram457_run box12112_12_gram457_left_eq box12112_12_gram457_right_eq box12112_12_gram458_checked box12112_12_gram459_checked

private def box12112_12_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram456_right.bind (run row12112Orientation.signs 25 0xb273b263b372b36232b6728582b37563b263b372728576b3b8737563b2637263b372b362728576837563b2637263b3626532))).map Grid.toRows)
private def box12112_12_gram460_run0 : Option (Grid 12) := box12112_12_gram460_run0Rows.map Grid.ofRows
private theorem box12112_12_gram460_run0_eq : (box12112_12_gram456_right.bind (run row12112Orientation.signs 25 0xb273b263b372b36232b6728582b37563b263b372728576b3b8737563b2637263b372b362728576837563b2637263b3626532)) = box12112_12_gram460_run0 := by decide +kernel

private theorem box12112_12_gram460_run : box12112_12_gram456_right.bind (run row12112Orientation.signs 25 0xb273b263b372b36232b6728582b37563b263b372728576b3b8737563b2637263b372b362728576837563b2637263b3626532) = box12112_12_gram460_run0 :=
  box12112_12_gram460_run0_eq

def box12112_12_gram460 : Tree 12 := .close 25 0xb273b263b372b36232b6728582b37563b263b372728576b3b8737563b2637263b372b362728576837563b2637263b3626532
private theorem box12112_12_gram460_checked : box12112_12_gram460.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram456_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram460_run (by decide +kernel)

def box12112_12_gram456 : Tree 12 := .split 14 0xb387b873b263b387b873b362b263b387b873b387b873b362b2632130 3 6 (86250498329925) box12112_12_gram457 box12112_12_gram460
private theorem box12112_12_gram456_checked : box12112_12_gram456.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram455_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram456_run box12112_12_gram456_left_eq box12112_12_gram456_right_eq box12112_12_gram457_checked box12112_12_gram460_checked

private def box12112_12_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram455_right.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_12_gram461_run0 : Option (Grid 12) := box12112_12_gram461_run0Rows.map Grid.ofRows
private theorem box12112_12_gram461_run0_eq : (box12112_12_gram455_right.bind (run row12112Orientation.signs 1 0x2130)) = box12112_12_gram461_run0 := by decide +kernel

private theorem box12112_12_gram461_run : box12112_12_gram455_right.bind (run row12112Orientation.signs 1 0x2130) = box12112_12_gram461_run0 :=
  box12112_12_gram461_run0_eq

private def box12112_12_gram461_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram461_run0 0 0 3 6 (86250498329925) false).map Grid.toRows)
private def box12112_12_gram461_left : Option (Grid 12) := box12112_12_gram461_leftRows.map Grid.ofRows
private theorem box12112_12_gram461_left_eq : splitChild? row12112Orientation.signs box12112_12_gram461_run0 0 0 3 6 (86250498329925) false = box12112_12_gram461_left := by decide +kernel

private def box12112_12_gram461_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram461_run0 0 0 3 6 (86250498329925) true).map Grid.toRows)
private def box12112_12_gram461_right : Option (Grid 12) := box12112_12_gram461_rightRows.map Grid.ofRows
private theorem box12112_12_gram461_right_eq : splitChild? row12112Orientation.signs box12112_12_gram461_run0 0 0 3 6 (86250498329925) true = box12112_12_gram461_right := by decide +kernel

private def box12112_12_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram461_left.bind (run row12112Orientation.signs 7 0x7263513251207683506365326032))).map Grid.toRows)
private def box12112_12_gram462_run0 : Option (Grid 12) := box12112_12_gram462_run0Rows.map Grid.ofRows
private theorem box12112_12_gram462_run0_eq : (box12112_12_gram461_left.bind (run row12112Orientation.signs 7 0x7263513251207683506365326032)) = box12112_12_gram462_run0 := by decide +kernel

private theorem box12112_12_gram462_run : box12112_12_gram461_left.bind (run row12112Orientation.signs 7 0x7263513251207683506365326032) = box12112_12_gram462_run0 :=
  box12112_12_gram462_run0_eq

private def box12112_12_gram462_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram462_run0 0 0 2 8 (-136392300865727) false).map Grid.toRows)
private def box12112_12_gram462_left : Option (Grid 12) := box12112_12_gram462_leftRows.map Grid.ofRows
private theorem box12112_12_gram462_left_eq : splitChild? row12112Orientation.signs box12112_12_gram462_run0 0 0 2 8 (-136392300865727) false = box12112_12_gram462_left := by decide +kernel

private def box12112_12_gram462_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram462_run0 0 0 2 8 (-136392300865727) true).map Grid.toRows)
private def box12112_12_gram462_right : Option (Grid 12) := box12112_12_gram462_rightRows.map Grid.ofRows
private theorem box12112_12_gram462_right_eq : splitChild? row12112Orientation.signs box12112_12_gram462_run0 0 0 2 8 (-136392300865727) true = box12112_12_gram462_right := by decide +kernel

private def box12112_12_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram462_left.bind (run row12112Orientation.signs 30 0xb263b372b263b372b263b372b263b372b263b3727285b263b372b263b372b263b3727521b1207285b263b063b3727521728575217285b26375217283))).map Grid.toRows)
private def box12112_12_gram463_run0 : Option (Grid 12) := box12112_12_gram463_run0Rows.map Grid.ofRows
private theorem box12112_12_gram463_run0_eq : (box12112_12_gram462_left.bind (run row12112Orientation.signs 30 0xb263b372b263b372b263b372b263b372b263b3727285b263b372b263b372b263b3727521b1207285b263b063b3727521728575217285b26375217283)) = box12112_12_gram463_run0 := by decide +kernel

private theorem box12112_12_gram463_run : box12112_12_gram462_left.bind (run row12112Orientation.signs 30 0xb263b372b263b372b263b372b263b372b263b3727285b263b372b263b372b263b3727521b1207285b263b063b3727521728575217285b26375217283) = box12112_12_gram463_run0 :=
  box12112_12_gram463_run0_eq

private def box12112_12_gram463_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram463_run0 0 0 2 3 (63264826445424) false).map Grid.toRows)
private def box12112_12_gram463_left : Option (Grid 12) := box12112_12_gram463_leftRows.map Grid.ofRows
private theorem box12112_12_gram463_left_eq : splitChild? row12112Orientation.signs box12112_12_gram463_run0 0 0 2 3 (63264826445424) false = box12112_12_gram463_left := by decide +kernel

private def box12112_12_gram463_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram463_run0 0 0 2 3 (63264826445424) true).map Grid.toRows)
private def box12112_12_gram463_right : Option (Grid 12) := box12112_12_gram463_rightRows.map Grid.ofRows
private theorem box12112_12_gram463_right_eq : splitChild? row12112Orientation.signs box12112_12_gram463_run0 0 0 2 3 (63264826445424) true = box12112_12_gram463_right := by decide +kernel

private def box12112_12_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram463_left.bind (run row12112Orientation.signs 32 0x51bab1a5a194b563b3729172a1527132a2b1b321b1a57285b563b263b372b172a2517521b321b1a57285a1947283b563b263b372b172b36291627532653271326132513292712130))).map Grid.toRows)
private def box12112_12_gram464_run0 : Option (Grid 12) := box12112_12_gram464_run0Rows.map Grid.ofRows
private theorem box12112_12_gram464_run0_eq : (box12112_12_gram463_left.bind (run row12112Orientation.signs 32 0x51bab1a5a194b563b3729172a1527132a2b1b321b1a57285b563b263b372b172a2517521b321b1a57285a1947283b563b263b372b172b36291627532653271326132513292712130)) = box12112_12_gram464_run0 := by decide +kernel

private def box12112_12_gram464_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram464_run0.bind (run row12112Orientation.signs 4 0x51bab1a5a194b563))).map Grid.toRows)
private def box12112_12_gram464_run32 : Option (Grid 12) := box12112_12_gram464_run32Rows.map Grid.ofRows
private theorem box12112_12_gram464_run32_eq : (box12112_12_gram464_run0.bind (run row12112Orientation.signs 4 0x51bab1a5a194b563)) = box12112_12_gram464_run32 := by decide +kernel

private theorem box12112_12_gram464_run : box12112_12_gram463_left.bind (run row12112Orientation.signs 36 0x51bab1a5a194b563b3729172a1527132a2b1b321b1a57285b563b263b372b172a2517521b321b1a57285a1947283b563b263b372b172b36291627532653271326132513292712130) = box12112_12_gram464_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x51bab1a5a194b563b3729172a1527132a2b1b321b1a57285b563b263b372b172a2517521b321b1a57285a1947283b563b263b372b172b36291627532653271326132513292712130 box12112_12_gram464_run0_eq (box12112_12_gram464_run32_eq)

def box12112_12_gram464 : Tree 12 := .close 36 0x51bab1a5a194b563b3729172a1527132a2b1b321b1a57285b563b263b372b172a2517521b321b1a57285a1947283b563b263b372b172b36291627532653271326132513292712130
private theorem box12112_12_gram464_checked : box12112_12_gram464.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram463_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram464_run (by decide +kernel)

private def box12112_12_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram463_right.bind (run row12112Orientation.signs 32 0xa194a1b2b1a2b1729172a152a2b1a251a94151bab1a57285a194b563b263b372b172a1729172a2517521b321b1a57285a19472837183b563b263b372b172916281527532653281326132513292712130))).map Grid.toRows)
private def box12112_12_gram465_run0 : Option (Grid 12) := box12112_12_gram465_run0Rows.map Grid.ofRows
private theorem box12112_12_gram465_run0_eq : (box12112_12_gram463_right.bind (run row12112Orientation.signs 32 0xa194a1b2b1a2b1729172a152a2b1a251a94151bab1a57285a194b563b263b372b172a1729172a2517521b321b1a57285a19472837183b563b263b372b172916281527532653281326132513292712130)) = box12112_12_gram465_run0 := by decide +kernel

private def box12112_12_gram465_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram465_run0.bind (run row12112Orientation.signs 8 0xa194a1b2b1a2b1729172a152a2b1a251))).map Grid.toRows)
private def box12112_12_gram465_run32 : Option (Grid 12) := box12112_12_gram465_run32Rows.map Grid.ofRows
private theorem box12112_12_gram465_run32_eq : (box12112_12_gram465_run0.bind (run row12112Orientation.signs 8 0xa194a1b2b1a2b1729172a152a2b1a251)) = box12112_12_gram465_run32 := by decide +kernel

private theorem box12112_12_gram465_run : box12112_12_gram463_right.bind (run row12112Orientation.signs 40 0xa194a1b2b1a2b1729172a152a2b1a251a94151bab1a57285a194b563b263b372b172a1729172a2517521b321b1a57285a19472837183b563b263b372b172916281527532653281326132513292712130) = box12112_12_gram465_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0xa194a1b2b1a2b1729172a152a2b1a251a94151bab1a57285a194b563b263b372b172a1729172a2517521b321b1a57285a19472837183b563b263b372b172916281527532653281326132513292712130 box12112_12_gram465_run0_eq (box12112_12_gram465_run32_eq)

def box12112_12_gram465 : Tree 12 := .close 40 0xa194a1b2b1a2b1729172a152a2b1a251a94151bab1a57285a194b563b263b372b172a1729172a2517521b321b1a57285a19472837183b563b263b372b172916281527532653281326132513292712130
private theorem box12112_12_gram465_checked : box12112_12_gram465.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram463_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram465_run (by decide +kernel)

def box12112_12_gram463 : Tree 12 := .split 30 0xb263b372b263b372b263b372b263b372b263b3727285b263b372b263b372b263b3727521b1207285b263b063b3727521728575217285b26375217283 2 3 (63264826445424) box12112_12_gram464 box12112_12_gram465
private theorem box12112_12_gram463_checked : box12112_12_gram463.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram462_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram463_run box12112_12_gram463_left_eq box12112_12_gram463_right_eq box12112_12_gram464_checked box12112_12_gram465_checked

private def box12112_12_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram462_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_12_gram466_run0 : Option (Grid 12) := box12112_12_gram466_run0Rows.map Grid.ofRows
private theorem box12112_12_gram466_run0_eq : (box12112_12_gram462_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_12_gram466_run0 := by decide +kernel

private theorem box12112_12_gram466_run : box12112_12_gram462_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_12_gram466_run0 :=
  box12112_12_gram466_run0_eq

private def box12112_12_gram466_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram466_run0 0 0 2 3 (63264826445424) false).map Grid.toRows)
private def box12112_12_gram466_left : Option (Grid 12) := box12112_12_gram466_leftRows.map Grid.ofRows
private theorem box12112_12_gram466_left_eq : splitChild? row12112Orientation.signs box12112_12_gram466_run0 0 0 2 3 (63264826445424) false = box12112_12_gram466_left := by decide +kernel

private def box12112_12_gram466_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram466_run0 0 0 2 3 (63264826445424) true).map Grid.toRows)
private def box12112_12_gram466_right : Option (Grid 12) := box12112_12_gram466_rightRows.map Grid.ofRows
private theorem box12112_12_gram466_right_eq : splitChild? row12112Orientation.signs box12112_12_gram466_run0 0 0 2 3 (63264826445424) true = box12112_12_gram466_right := by decide +kernel

private def box12112_12_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram466_left.bind (run row12112Orientation.signs 22 0xb362b271b1a5b563b372b17271327283b263b3727285b165a1947563b2637263916265326132513292712130))).map Grid.toRows)
private def box12112_12_gram467_run0 : Option (Grid 12) := box12112_12_gram467_run0Rows.map Grid.ofRows
private theorem box12112_12_gram467_run0_eq : (box12112_12_gram466_left.bind (run row12112Orientation.signs 22 0xb362b271b1a5b563b372b17271327283b263b3727285b165a1947563b2637263916265326132513292712130)) = box12112_12_gram467_run0 := by decide +kernel

private theorem box12112_12_gram467_run : box12112_12_gram466_left.bind (run row12112Orientation.signs 22 0xb362b271b1a5b563b372b17271327283b263b3727285b165a1947563b2637263916265326132513292712130) = box12112_12_gram467_run0 :=
  box12112_12_gram467_run0_eq

def box12112_12_gram467 : Tree 12 := .close 22 0xb362b271b1a5b563b372b17271327283b263b3727285b165a1947563b2637263916265326132513292712130
private theorem box12112_12_gram467_checked : box12112_12_gram467.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram466_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram467_run (by decide +kernel)

private def box12112_12_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram466_right.bind (run row12112Orientation.signs 32 0xa1b2b1a2b172a152a2b1a25151bab1a57285b563b263b372b172a152a2b1b32175bab1a57285b563b263b372b172b32175bab1a5b563b263b372b263b372a7217285b263b372a2517521b1607285a19472837563b263b063916265326132513292712130))).map Grid.toRows)
private def box12112_12_gram468_run0 : Option (Grid 12) := box12112_12_gram468_run0Rows.map Grid.ofRows
private theorem box12112_12_gram468_run0_eq : (box12112_12_gram466_right.bind (run row12112Orientation.signs 32 0xa1b2b1a2b172a152a2b1a25151bab1a57285b563b263b372b172a152a2b1b32175bab1a57285b563b263b372b172b32175bab1a5b563b263b372b263b372a7217285b263b372a2517521b1607285a19472837563b263b063916265326132513292712130)) = box12112_12_gram468_run0 := by decide +kernel

private def box12112_12_gram468_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram468_run0.bind (run row12112Orientation.signs 18 0xa1b2b1a2b172a152a2b1a25151bab1a57285b563b263b372b172a152a2b1b32175bab1a5))).map Grid.toRows)
private def box12112_12_gram468_run32 : Option (Grid 12) := box12112_12_gram468_run32Rows.map Grid.ofRows
private theorem box12112_12_gram468_run32_eq : (box12112_12_gram468_run0.bind (run row12112Orientation.signs 18 0xa1b2b1a2b172a152a2b1a25151bab1a57285b563b263b372b172a152a2b1b32175bab1a5)) = box12112_12_gram468_run32 := by decide +kernel

private theorem box12112_12_gram468_run : box12112_12_gram466_right.bind (run row12112Orientation.signs 50 0xa1b2b1a2b172a152a2b1a25151bab1a57285b563b263b372b172a152a2b1b32175bab1a57285b563b263b372b172b32175bab1a5b563b263b372b263b372a7217285b263b372a2517521b1607285a19472837563b263b063916265326132513292712130) = box12112_12_gram468_run32 :=
  run_from_eq row12112Orientation.signs 32 18 0xa1b2b1a2b172a152a2b1a25151bab1a57285b563b263b372b172a152a2b1b32175bab1a57285b563b263b372b172b32175bab1a5b563b263b372b263b372a7217285b263b372a2517521b1607285a19472837563b263b063916265326132513292712130 box12112_12_gram468_run0_eq (box12112_12_gram468_run32_eq)

def box12112_12_gram468 : Tree 12 := .close 50 0xa1b2b1a2b172a152a2b1a25151bab1a57285b563b263b372b172a152a2b1b32175bab1a57285b563b263b372b172b32175bab1a5b563b263b372b263b372a7217285b263b372a2517521b1607285a19472837563b263b063916265326132513292712130
private theorem box12112_12_gram468_checked : box12112_12_gram468.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram466_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram468_run (by decide +kernel)

def box12112_12_gram466 : Tree 12 := .split 1 0x7285 2 3 (63264826445424) box12112_12_gram467 box12112_12_gram468
private theorem box12112_12_gram466_checked : box12112_12_gram466.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram462_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram466_run box12112_12_gram466_left_eq box12112_12_gram466_right_eq box12112_12_gram467_checked box12112_12_gram468_checked

def box12112_12_gram462 : Tree 12 := .split 7 0x7263513251207683506365326032 2 8 (-136392300865727) box12112_12_gram463 box12112_12_gram466
private theorem box12112_12_gram462_checked : box12112_12_gram462.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram461_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram462_run box12112_12_gram462_left_eq box12112_12_gram462_right_eq box12112_12_gram463_checked box12112_12_gram466_checked

private def box12112_12_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram461_right.bind (run row12112Orientation.signs 9 0xb12075637263b06376835162653261326032))).map Grid.toRows)
private def box12112_12_gram469_run0 : Option (Grid 12) := box12112_12_gram469_run0Rows.map Grid.ofRows
private theorem box12112_12_gram469_run0_eq : (box12112_12_gram461_right.bind (run row12112Orientation.signs 9 0xb12075637263b06376835162653261326032)) = box12112_12_gram469_run0 := by decide +kernel

private theorem box12112_12_gram469_run : box12112_12_gram461_right.bind (run row12112Orientation.signs 9 0xb12075637263b06376835162653261326032) = box12112_12_gram469_run0 :=
  box12112_12_gram469_run0_eq

private def box12112_12_gram469_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram469_run0 0 0 2 8 (-136392300865727) false).map Grid.toRows)
private def box12112_12_gram469_left : Option (Grid 12) := box12112_12_gram469_leftRows.map Grid.ofRows
private theorem box12112_12_gram469_left_eq : splitChild? row12112Orientation.signs box12112_12_gram469_run0 0 0 2 8 (-136392300865727) false = box12112_12_gram469_left := by decide +kernel

private def box12112_12_gram469_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram469_run0 0 0 2 8 (-136392300865727) true).map Grid.toRows)
private def box12112_12_gram469_right : Option (Grid 12) := box12112_12_gram469_rightRows.map Grid.ofRows
private theorem box12112_12_gram469_right_eq : splitChild? row12112Orientation.signs box12112_12_gram469_run0 0 0 2 8 (-136392300865727) true = box12112_12_gram469_right := by decide +kernel

private def box12112_12_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram469_left.bind (run row12112Orientation.signs 20 0xb263b372b362b263b372b263b372b362b263b372b263b372b362b263b372b263b37272857283b263))).map Grid.toRows)
private def box12112_12_gram470_run0 : Option (Grid 12) := box12112_12_gram470_run0Rows.map Grid.ofRows
private theorem box12112_12_gram470_run0_eq : (box12112_12_gram469_left.bind (run row12112Orientation.signs 20 0xb263b372b362b263b372b263b372b362b263b372b263b372b362b263b372b263b37272857283b263)) = box12112_12_gram470_run0 := by decide +kernel

private theorem box12112_12_gram470_run : box12112_12_gram469_left.bind (run row12112Orientation.signs 20 0xb263b372b362b263b372b263b372b362b263b372b263b372b362b263b372b263b37272857283b263) = box12112_12_gram470_run0 :=
  box12112_12_gram470_run0_eq

private def box12112_12_gram470_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram470_run0 0 0 2 3 (63264826445424) false).map Grid.toRows)
private def box12112_12_gram470_left : Option (Grid 12) := box12112_12_gram470_leftRows.map Grid.ofRows
private theorem box12112_12_gram470_left_eq : splitChild? row12112Orientation.signs box12112_12_gram470_run0 0 0 2 3 (63264826445424) false = box12112_12_gram470_left := by decide +kernel

private def box12112_12_gram470_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram470_run0 0 0 2 3 (63264826445424) true).map Grid.toRows)
private def box12112_12_gram470_right : Option (Grid 12) := box12112_12_gram470_rightRows.map Grid.ofRows
private theorem box12112_12_gram470_right_eq : splitChild? row12112Orientation.signs box12112_12_gram470_run0 0 0 2 3 (63264826445424) true = box12112_12_gram470_right := by decide +kernel

private def box12112_12_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram470_left.bind (run row12112Orientation.signs 26 0xb1a5a194b583b873b563b372b1729172b362a15265327132513253b8a2b8a8b5728572b3b873b5637563b263b372b36265322130))).map Grid.toRows)
private def box12112_12_gram471_run0 : Option (Grid 12) := box12112_12_gram471_run0Rows.map Grid.ofRows
private theorem box12112_12_gram471_run0_eq : (box12112_12_gram470_left.bind (run row12112Orientation.signs 26 0xb1a5a194b583b873b563b372b1729172b362a15265327132513253b8a2b8a8b5728572b3b873b5637563b263b372b36265322130)) = box12112_12_gram471_run0 := by decide +kernel

private theorem box12112_12_gram471_run : box12112_12_gram470_left.bind (run row12112Orientation.signs 26 0xb1a5a194b583b873b563b372b1729172b362a15265327132513253b8a2b8a8b5728572b3b873b5637563b263b372b36265322130) = box12112_12_gram471_run0 :=
  box12112_12_gram471_run0_eq

def box12112_12_gram471 : Tree 12 := .close 26 0xb1a5a194b583b873b563b372b1729172b362a15265327132513253b8a2b8a8b5728572b3b873b5637563b263b372b36265322130
private theorem box12112_12_gram471_checked : box12112_12_gram471.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram470_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram471_run (by decide +kernel)

private def box12112_12_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram470_right.bind (run row12112Orientation.signs 26 0xb1a2a152a2b1a25151bab1a5b563b263b372b172b362a152a2b1b1a57285a194b5637563b26391626532b1326132513292712130))).map Grid.toRows)
private def box12112_12_gram472_run0 : Option (Grid 12) := box12112_12_gram472_run0Rows.map Grid.ofRows
private theorem box12112_12_gram472_run0_eq : (box12112_12_gram470_right.bind (run row12112Orientation.signs 26 0xb1a2a152a2b1a25151bab1a5b563b263b372b172b362a152a2b1b1a57285a194b5637563b26391626532b1326132513292712130)) = box12112_12_gram472_run0 := by decide +kernel

private theorem box12112_12_gram472_run : box12112_12_gram470_right.bind (run row12112Orientation.signs 26 0xb1a2a152a2b1a25151bab1a5b563b263b372b172b362a152a2b1b1a57285a194b5637563b26391626532b1326132513292712130) = box12112_12_gram472_run0 :=
  box12112_12_gram472_run0_eq

def box12112_12_gram472 : Tree 12 := .close 26 0xb1a2a152a2b1a25151bab1a5b563b263b372b172b362a152a2b1b1a57285a194b5637563b26391626532b1326132513292712130
private theorem box12112_12_gram472_checked : box12112_12_gram472.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram470_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram472_run (by decide +kernel)

def box12112_12_gram470 : Tree 12 := .split 20 0xb263b372b362b263b372b263b372b362b263b372b263b372b362b263b372b263b37272857283b263 2 3 (63264826445424) box12112_12_gram471 box12112_12_gram472
private theorem box12112_12_gram470_checked : box12112_12_gram470.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram469_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram470_run box12112_12_gram470_left_eq box12112_12_gram470_right_eq box12112_12_gram471_checked box12112_12_gram472_checked

private def box12112_12_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram469_right.bind (run row12112Orientation.signs 7 0xb263b372b263b372b3627285b263))).map Grid.toRows)
private def box12112_12_gram473_run0 : Option (Grid 12) := box12112_12_gram473_run0Rows.map Grid.ofRows
private theorem box12112_12_gram473_run0_eq : (box12112_12_gram469_right.bind (run row12112Orientation.signs 7 0xb263b372b263b372b3627285b263)) = box12112_12_gram473_run0 := by decide +kernel

private theorem box12112_12_gram473_run : box12112_12_gram469_right.bind (run row12112Orientation.signs 7 0xb263b372b263b372b3627285b263) = box12112_12_gram473_run0 :=
  box12112_12_gram473_run0_eq

private def box12112_12_gram473_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram473_run0 0 0 2 3 (63264826445424) false).map Grid.toRows)
private def box12112_12_gram473_left : Option (Grid 12) := box12112_12_gram473_leftRows.map Grid.ofRows
private theorem box12112_12_gram473_left_eq : splitChild? row12112Orientation.signs box12112_12_gram473_run0 0 0 2 3 (63264826445424) false = box12112_12_gram473_left := by decide +kernel

private def box12112_12_gram473_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram473_run0 0 0 2 3 (63264826445424) true).map Grid.toRows)
private def box12112_12_gram473_right : Option (Grid 12) := box12112_12_gram473_rightRows.map Grid.ofRows
private theorem box12112_12_gram473_right_eq : splitChild? row12112Orientation.signs box12112_12_gram473_run0 0 0 2 3 (63264826445424) true = box12112_12_gram473_right := by decide +kernel

private def box12112_12_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram473_left.bind (run row12112Orientation.signs 5 0x32b77283b263b372b362))).map Grid.toRows)
private def box12112_12_gram474_run0 : Option (Grid 12) := box12112_12_gram474_run0Rows.map Grid.ofRows
private theorem box12112_12_gram474_run0_eq : (box12112_12_gram473_left.bind (run row12112Orientation.signs 5 0x32b77283b263b372b362)) = box12112_12_gram474_run0 := by decide +kernel

private theorem box12112_12_gram474_run : box12112_12_gram473_left.bind (run row12112Orientation.signs 5 0x32b77283b263b372b362) = box12112_12_gram474_run0 :=
  box12112_12_gram474_run0_eq

def box12112_12_gram474 : Tree 12 := .close 5 0x32b77283b263b372b362
private theorem box12112_12_gram474_checked : box12112_12_gram474.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram473_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram474_run (by decide +kernel)

private def box12112_12_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram473_right.bind (run row12112Orientation.signs 29 0xb1a2a152a2b1a25151bab1a5b563b263b372b172b362a152a2b1b1a57285a194b5637563b263b372b172b36291626532b1326132513292712130))).map Grid.toRows)
private def box12112_12_gram475_run0 : Option (Grid 12) := box12112_12_gram475_run0Rows.map Grid.ofRows
private theorem box12112_12_gram475_run0_eq : (box12112_12_gram473_right.bind (run row12112Orientation.signs 29 0xb1a2a152a2b1a25151bab1a5b563b263b372b172b362a152a2b1b1a57285a194b5637563b263b372b172b36291626532b1326132513292712130)) = box12112_12_gram475_run0 := by decide +kernel

private theorem box12112_12_gram475_run : box12112_12_gram473_right.bind (run row12112Orientation.signs 29 0xb1a2a152a2b1a25151bab1a5b563b263b372b172b362a152a2b1b1a57285a194b5637563b263b372b172b36291626532b1326132513292712130) = box12112_12_gram475_run0 :=
  box12112_12_gram475_run0_eq

def box12112_12_gram475 : Tree 12 := .close 29 0xb1a2a152a2b1a25151bab1a5b563b263b372b172b362a152a2b1b1a57285a194b5637563b263b372b172b36291626532b1326132513292712130
private theorem box12112_12_gram475_checked : box12112_12_gram475.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram473_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram475_run (by decide +kernel)

def box12112_12_gram473 : Tree 12 := .split 7 0xb263b372b263b372b3627285b263 2 3 (63264826445424) box12112_12_gram474 box12112_12_gram475
private theorem box12112_12_gram473_checked : box12112_12_gram473.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram469_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram473_run box12112_12_gram473_left_eq box12112_12_gram473_right_eq box12112_12_gram474_checked box12112_12_gram475_checked

def box12112_12_gram469 : Tree 12 := .split 9 0xb12075637263b06376835162653261326032 2 8 (-136392300865727) box12112_12_gram470 box12112_12_gram473
private theorem box12112_12_gram469_checked : box12112_12_gram469.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram461_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram469_run box12112_12_gram469_left_eq box12112_12_gram469_right_eq box12112_12_gram470_checked box12112_12_gram473_checked

def box12112_12_gram461 : Tree 12 := .split 1 0x2130 3 6 (86250498329925) box12112_12_gram462 box12112_12_gram469
private theorem box12112_12_gram461_checked : box12112_12_gram461.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram455_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram461_run box12112_12_gram461_left_eq box12112_12_gram461_right_eq box12112_12_gram462_checked box12112_12_gram469_checked

def box12112_12_gram455 : Tree 12 := .split 1 0x6582 2 3 (48864586992275) box12112_12_gram456 box12112_12_gram461
private theorem box12112_12_gram455_checked : box12112_12_gram455.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram443_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram455_run box12112_12_gram455_left_eq box12112_12_gram455_right_eq box12112_12_gram456_checked box12112_12_gram461_checked

def box12112_12_gram443 : Tree 12 := .split 1 0x6130 2 8 (-159657939421677) box12112_12_gram444 box12112_12_gram455
theorem box12112_12_gram443_checked : box12112_12_gram443.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram367_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram443_run box12112_12_gram443_left_eq box12112_12_gram443_right_eq box12112_12_gram444_checked box12112_12_gram455_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
