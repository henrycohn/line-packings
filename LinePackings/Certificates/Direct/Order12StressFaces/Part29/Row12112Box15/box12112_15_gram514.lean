module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box15.Bounds

/-! # Gram checks for row 12112 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_15_gram514_run : box12112_15_gram513_left.bind (run row12112Orientation.signs 0 0x0) = box12112_15_gram513_left :=
  run_from_zero row12112Orientation.signs 0 box12112_15_gram513_left

private def box12112_15_gram514_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram513_left 0 0 2 3 (47701517836434) false).map Grid.toRows)
private def box12112_15_gram514_left : Option (Grid 12) := box12112_15_gram514_leftRows.map Grid.ofRows
private theorem box12112_15_gram514_left_eq : splitChild? row12112Orientation.signs box12112_15_gram513_left 0 0 2 3 (47701517836434) false = box12112_15_gram514_left := by decide +kernel

private def box12112_15_gram514_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram513_left 0 0 2 3 (47701517836434) true).map Grid.toRows)
private def box12112_15_gram514_right : Option (Grid 12) := box12112_15_gram514_rightRows.map Grid.ofRows
private theorem box12112_15_gram514_right_eq : splitChild? row12112Orientation.signs box12112_15_gram513_left 0 0 2 3 (47701517836434) true = box12112_15_gram514_right := by decide +kernel

private def box12112_15_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram514_left.bind (run row12112Orientation.signs 3 0xb26372832130))).map Grid.toRows)
private def box12112_15_gram515_run0 : Option (Grid 12) := box12112_15_gram515_run0Rows.map Grid.ofRows
private theorem box12112_15_gram515_run0_eq : (box12112_15_gram514_left.bind (run row12112Orientation.signs 3 0xb26372832130)) = box12112_15_gram515_run0 := by decide +kernel

private theorem box12112_15_gram515_run : box12112_15_gram514_left.bind (run row12112Orientation.signs 3 0xb26372832130) = box12112_15_gram515_run0 :=
  box12112_15_gram515_run0_eq

private def box12112_15_gram515_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram515_run0 0 0 3 6 (87226717654262) false).map Grid.toRows)
private def box12112_15_gram515_left : Option (Grid 12) := box12112_15_gram515_leftRows.map Grid.ofRows
private theorem box12112_15_gram515_left_eq : splitChild? row12112Orientation.signs box12112_15_gram515_run0 0 0 3 6 (87226717654262) false = box12112_15_gram515_left := by decide +kernel

private def box12112_15_gram515_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram515_run0 0 0 3 6 (87226717654262) true).map Grid.toRows)
private def box12112_15_gram515_right : Option (Grid 12) := box12112_15_gram515_rightRows.map Grid.ofRows
private theorem box12112_15_gram515_right_eq : splitChild? row12112Orientation.signs box12112_15_gram515_run0 0 0 3 6 (87226717654262) true = box12112_15_gram515_right := by decide +kernel

private def box12112_15_gram516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram515_left.bind (run row12112Orientation.signs 12 0xb387b873b362b1737563b263b3877683b873b36265326132))).map Grid.toRows)
private def box12112_15_gram516_run0 : Option (Grid 12) := box12112_15_gram516_run0Rows.map Grid.ofRows
private theorem box12112_15_gram516_run0_eq : (box12112_15_gram515_left.bind (run row12112Orientation.signs 12 0xb387b873b362b1737563b263b3877683b873b36265326132)) = box12112_15_gram516_run0 := by decide +kernel

private theorem box12112_15_gram516_run : box12112_15_gram515_left.bind (run row12112Orientation.signs 12 0xb387b873b362b1737563b263b3877683b873b36265326132) = box12112_15_gram516_run0 :=
  box12112_15_gram516_run0_eq

private def box12112_15_gram516_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram516_run0 0 0 2 8 (-183611521031369) false).map Grid.toRows)
private def box12112_15_gram516_left : Option (Grid 12) := box12112_15_gram516_leftRows.map Grid.ofRows
private theorem box12112_15_gram516_left_eq : splitChild? row12112Orientation.signs box12112_15_gram516_run0 0 0 2 8 (-183611521031369) false = box12112_15_gram516_left := by decide +kernel

private def box12112_15_gram516_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram516_run0 0 0 2 8 (-183611521031369) true).map Grid.toRows)
private def box12112_15_gram516_right : Option (Grid 12) := box12112_15_gram516_rightRows.map Grid.ofRows
private theorem box12112_15_gram516_right_eq : splitChild? row12112Orientation.signs box12112_15_gram516_run0 0 0 2 8 (-183611521031369) true = box12112_15_gram516_right := by decide +kernel

private def box12112_15_gram517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram516_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_15_gram517_run0 : Option (Grid 12) := box12112_15_gram517_run0Rows.map Grid.ofRows
private theorem box12112_15_gram517_run0_eq : (box12112_15_gram516_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_15_gram517_run0 := by decide +kernel

private theorem box12112_15_gram517_run : box12112_15_gram516_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_15_gram517_run0 :=
  box12112_15_gram517_run0_eq

def box12112_15_gram517 : Tree 12 := .close 1 0x8120
private theorem box12112_15_gram517_checked : box12112_15_gram517.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram516_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram517_run (by decide +kernel)

private def box12112_15_gram518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram516_right.bind (run row12112Orientation.signs 32 0x516351b2b132b563b263b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b3627285b263b372b36275327285b263b372b36275327285b2637532b3877285b8735082))).map Grid.toRows)
private def box12112_15_gram518_run0 : Option (Grid 12) := box12112_15_gram518_run0Rows.map Grid.ofRows
private theorem box12112_15_gram518_run0_eq : (box12112_15_gram516_right.bind (run row12112Orientation.signs 32 0x516351b2b132b563b263b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b3627285b263b372b36275327285b263b372b36275327285b2637532b3877285b8735082)) = box12112_15_gram518_run0 := by decide +kernel

private def box12112_15_gram518_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram518_run0.bind (run row12112Orientation.signs 10 0x516351b2b132b563b263b372b36272857563b263))).map Grid.toRows)
private def box12112_15_gram518_run32 : Option (Grid 12) := box12112_15_gram518_run32Rows.map Grid.ofRows
private theorem box12112_15_gram518_run32_eq : (box12112_15_gram518_run0.bind (run row12112Orientation.signs 10 0x516351b2b132b563b263b372b36272857563b263)) = box12112_15_gram518_run32 := by decide +kernel

private theorem box12112_15_gram518_run : box12112_15_gram516_right.bind (run row12112Orientation.signs 42 0x516351b2b132b563b263b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b3627285b263b372b36275327285b263b372b36275327285b2637532b3877285b8735082) = box12112_15_gram518_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0x516351b2b132b563b263b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b3627285b263b372b36275327285b263b372b36275327285b2637532b3877285b8735082 box12112_15_gram518_run0_eq (box12112_15_gram518_run32_eq)

private def box12112_15_gram518_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram518_run32 0 0 2 3 (34695046664777) false).map Grid.toRows)
private def box12112_15_gram518_left : Option (Grid 12) := box12112_15_gram518_leftRows.map Grid.ofRows
private theorem box12112_15_gram518_left_eq : splitChild? row12112Orientation.signs box12112_15_gram518_run32 0 0 2 3 (34695046664777) false = box12112_15_gram518_left := by decide +kernel

private def box12112_15_gram518_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram518_run32 0 0 2 3 (34695046664777) true).map Grid.toRows)
private def box12112_15_gram518_right : Option (Grid 12) := box12112_15_gram518_rightRows.map Grid.ofRows
private theorem box12112_15_gram518_right_eq : splitChild? row12112Orientation.signs box12112_15_gram518_run32 0 0 2 3 (34695046664777) true = box12112_15_gram518_right := by decide +kernel

private def box12112_15_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram518_left.bind (run row12112Orientation.signs 32 0x51bab583b873b132a1325132a3b8b372b362a35253b8a2b8a3b7a8b5a2857285b583b873b5637563b263b372b362a8b5728576b3b8737563b263b372b36265322130))).map Grid.toRows)
private def box12112_15_gram519_run0 : Option (Grid 12) := box12112_15_gram519_run0Rows.map Grid.ofRows
private theorem box12112_15_gram519_run0_eq : (box12112_15_gram518_left.bind (run row12112Orientation.signs 32 0x51bab583b873b132a1325132a3b8b372b362a35253b8a2b8a3b7a8b5a2857285b583b873b5637563b263b372b362a8b5728576b3b8737563b263b372b36265322130)) = box12112_15_gram519_run0 := by decide +kernel

private def box12112_15_gram519_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram519_run0.bind (run row12112Orientation.signs 1 0x51ba))).map Grid.toRows)
private def box12112_15_gram519_run32 : Option (Grid 12) := box12112_15_gram519_run32Rows.map Grid.ofRows
private theorem box12112_15_gram519_run32_eq : (box12112_15_gram519_run0.bind (run row12112Orientation.signs 1 0x51ba)) = box12112_15_gram519_run32 := by decide +kernel

private theorem box12112_15_gram519_run : box12112_15_gram518_left.bind (run row12112Orientation.signs 33 0x51bab583b873b132a1325132a3b8b372b362a35253b8a2b8a3b7a8b5a2857285b583b873b5637563b263b372b362a8b5728576b3b8737563b263b372b36265322130) = box12112_15_gram519_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x51bab583b873b132a1325132a3b8b372b362a35253b8a2b8a3b7a8b5a2857285b583b873b5637563b263b372b362a8b5728576b3b8737563b263b372b36265322130 box12112_15_gram519_run0_eq (box12112_15_gram519_run32_eq)

def box12112_15_gram519 : Tree 12 := .close 33 0x51bab583b873b132a1325132a3b8b372b362a35253b8a2b8a3b7a8b5a2857285b583b873b5637563b263b372b362a8b5728576b3b8737563b263b372b36265322130
private theorem box12112_15_gram519_checked : box12112_15_gram519.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram518_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram519_run (by decide +kernel)

private def box12112_15_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram518_right.bind (run row12112Orientation.signs 32 0x8032325151bab1a5a194b563b3729172a152a2b1b1a57285a194b5637563b26376b2b372a1729172b1329271a721a2857285a1947563b26376b2b3729172b3625120a8b5728572837183b873b5637563b26376b25382b372b36281526532813251322130))).map Grid.toRows)
private def box12112_15_gram520_run0 : Option (Grid 12) := box12112_15_gram520_run0Rows.map Grid.ofRows
private theorem box12112_15_gram520_run0_eq : (box12112_15_gram518_right.bind (run row12112Orientation.signs 32 0x8032325151bab1a5a194b563b3729172a152a2b1b1a57285a194b5637563b26376b2b372a1729172b1329271a721a2857285a1947563b26376b2b3729172b3625120a8b5728572837183b873b5637563b26376b25382b372b36281526532813251322130)) = box12112_15_gram520_run0 := by decide +kernel

private def box12112_15_gram520_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram520_run0.bind (run row12112Orientation.signs 18 0x8032325151bab1a5a194b563b3729172a152a2b1b1a57285a194b5637563b26376b2b372))).map Grid.toRows)
private def box12112_15_gram520_run32 : Option (Grid 12) := box12112_15_gram520_run32Rows.map Grid.ofRows
private theorem box12112_15_gram520_run32_eq : (box12112_15_gram520_run0.bind (run row12112Orientation.signs 18 0x8032325151bab1a5a194b563b3729172a152a2b1b1a57285a194b5637563b26376b2b372)) = box12112_15_gram520_run32 := by decide +kernel

private theorem box12112_15_gram520_run : box12112_15_gram518_right.bind (run row12112Orientation.signs 50 0x8032325151bab1a5a194b563b3729172a152a2b1b1a57285a194b5637563b26376b2b372a1729172b1329271a721a2857285a1947563b26376b2b3729172b3625120a8b5728572837183b873b5637563b26376b25382b372b36281526532813251322130) = box12112_15_gram520_run32 :=
  run_from_eq row12112Orientation.signs 32 18 0x8032325151bab1a5a194b563b3729172a152a2b1b1a57285a194b5637563b26376b2b372a1729172b1329271a721a2857285a1947563b26376b2b3729172b3625120a8b5728572837183b873b5637563b26376b25382b372b36281526532813251322130 box12112_15_gram520_run0_eq (box12112_15_gram520_run32_eq)

def box12112_15_gram520 : Tree 12 := .close 50 0x8032325151bab1a5a194b563b3729172a152a2b1b1a57285a194b5637563b26376b2b372a1729172b1329271a721a2857285a1947563b26376b2b3729172b3625120a8b5728572837183b873b5637563b26376b25382b372b36281526532813251322130
private theorem box12112_15_gram520_checked : box12112_15_gram520.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram518_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram520_run (by decide +kernel)

def box12112_15_gram518 : Tree 12 := .split 42 0x516351b2b132b563b263b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b3627285b263b372b36275327285b263b372b36275327285b2637532b3877285b8735082 2 3 (34695046664777) box12112_15_gram519 box12112_15_gram520
private theorem box12112_15_gram518_checked : box12112_15_gram518.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram516_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram518_run box12112_15_gram518_left_eq box12112_15_gram518_right_eq box12112_15_gram519_checked box12112_15_gram520_checked

def box12112_15_gram516 : Tree 12 := .split 12 0xb387b873b362b1737563b263b3877683b873b36265326132 2 8 (-183611521031369) box12112_15_gram517 box12112_15_gram518
private theorem box12112_15_gram516_checked : box12112_15_gram516.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram515_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram516_run box12112_15_gram516_left_eq box12112_15_gram516_right_eq box12112_15_gram517_checked box12112_15_gram518_checked

private def box12112_15_gram521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram515_right.bind (run row12112Orientation.signs 32 0xa7b8a3b853b8a3b7b387a8b576b3b583b873b563b263b3626532a7b853b8b387b873b563b263b362653253b8b387b873b563b263b3626532b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387a285b873b263b387b873b362))).map Grid.toRows)
private def box12112_15_gram521_run0 : Option (Grid 12) := box12112_15_gram521_run0Rows.map Grid.ofRows
private theorem box12112_15_gram521_run0_eq : (box12112_15_gram515_right.bind (run row12112Orientation.signs 32 0xa7b8a3b853b8a3b7b387a8b576b3b583b873b563b263b3626532a7b853b8b387b873b563b263b362653253b8b387b873b563b263b3626532b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387a285b873b263b387b873b362)) = box12112_15_gram521_run0 := by decide +kernel

private def box12112_15_gram521_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram521_run0.bind (run row12112Orientation.signs 23 0xa7b8a3b853b8a3b7b387a8b576b3b583b873b563b263b3626532a7b853b8b387b873b563b263b362653253b8b387))).map Grid.toRows)
private def box12112_15_gram521_run32 : Option (Grid 12) := box12112_15_gram521_run32Rows.map Grid.ofRows
private theorem box12112_15_gram521_run32_eq : (box12112_15_gram521_run0.bind (run row12112Orientation.signs 23 0xa7b8a3b853b8a3b7b387a8b576b3b583b873b563b263b3626532a7b853b8b387b873b563b263b362653253b8b387)) = box12112_15_gram521_run32 := by decide +kernel

private theorem box12112_15_gram521_run : box12112_15_gram515_right.bind (run row12112Orientation.signs 55 0xa7b8a3b853b8a3b7b387a8b576b3b583b873b563b263b3626532a7b853b8b387b873b563b263b362653253b8b387b873b563b263b3626532b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387a285b873b263b387b873b362) = box12112_15_gram521_run32 :=
  run_from_eq row12112Orientation.signs 32 23 0xa7b8a3b853b8a3b7b387a8b576b3b583b873b563b263b3626532a7b853b8b387b873b563b263b362653253b8b387b873b563b263b3626532b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387a285b873b263b387b873b362 box12112_15_gram521_run0_eq (box12112_15_gram521_run32_eq)

private def box12112_15_gram521_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram521_run32 0 0 2 8 (-183611521031369) false).map Grid.toRows)
private def box12112_15_gram521_left : Option (Grid 12) := box12112_15_gram521_leftRows.map Grid.ofRows
private theorem box12112_15_gram521_left_eq : splitChild? row12112Orientation.signs box12112_15_gram521_run32 0 0 2 8 (-183611521031369) false = box12112_15_gram521_left := by decide +kernel

private def box12112_15_gram521_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram521_run32 0 0 2 8 (-183611521031369) true).map Grid.toRows)
private def box12112_15_gram521_right : Option (Grid 12) := box12112_15_gram521_rightRows.map Grid.ofRows
private theorem box12112_15_gram521_right_eq : splitChild? row12112Orientation.signs box12112_15_gram521_run32 0 0 2 8 (-183611521031369) true = box12112_15_gram521_right := by decide +kernel

private def box12112_15_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram521_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_15_gram522_run0 : Option (Grid 12) := box12112_15_gram522_run0Rows.map Grid.ofRows
private theorem box12112_15_gram522_run0_eq : (box12112_15_gram521_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_15_gram522_run0 := by decide +kernel

private theorem box12112_15_gram522_run : box12112_15_gram521_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_15_gram522_run0 :=
  box12112_15_gram522_run0_eq

def box12112_15_gram522 : Tree 12 := .close 1 0x8120
private theorem box12112_15_gram522_checked : box12112_15_gram522.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram521_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram522_run (by decide +kernel)

private def box12112_15_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram521_right.bind (run row12112Orientation.signs 32 0xa165a194a6b365b3b5a3a6536153a3b2b3729172b362b53265327132613251329271a3215321213051baa2b832b6a8b5728591a4a19472b3b583b873b5637563b2635163a25376b251b2b3729172b3626532b132a13271326132a3212130a3b853b8a2b832b69286a8b5a3b5728572b3b583b873b5637563b2638653a253b372b362a132a3b853b8a2b8a3b77285b873b5637563b263a253b3626532))).map Grid.toRows)
private def box12112_15_gram523_run0 : Option (Grid 12) := box12112_15_gram523_run0Rows.map Grid.ofRows
private theorem box12112_15_gram523_run0_eq : (box12112_15_gram521_right.bind (run row12112Orientation.signs 32 0xa165a194a6b365b3b5a3a6536153a3b2b3729172b362b53265327132613251329271a3215321213051baa2b832b6a8b5728591a4a19472b3b583b873b5637563b2635163a25376b251b2b3729172b3626532b132a13271326132a3212130a3b853b8a2b832b69286a8b5a3b5728572b3b583b873b5637563b2638653a253b372b362a132a3b853b8a2b8a3b77285b873b5637563b263a253b3626532)) = box12112_15_gram523_run0 := by decide +kernel

private def box12112_15_gram523_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram523_run0.bind (run row12112Orientation.signs 32 0xa165a194a6b365b3b5a3a6536153a3b2b3729172b362b53265327132613251329271a3215321213051baa2b832b6a8b5728591a4a19472b3b583b873b5637563b2635163a25376b251b2b3729172b3626532b132a13271326132a321))).map Grid.toRows)
private def box12112_15_gram523_run32 : Option (Grid 12) := box12112_15_gram523_run32Rows.map Grid.ofRows
private theorem box12112_15_gram523_run32_eq : (box12112_15_gram523_run0.bind (run row12112Orientation.signs 32 0xa165a194a6b365b3b5a3a6536153a3b2b3729172b362b53265327132613251329271a3215321213051baa2b832b6a8b5728591a4a19472b3b583b873b5637563b2635163a25376b251b2b3729172b3626532b132a13271326132a321)) = box12112_15_gram523_run32 := by decide +kernel

private def box12112_15_gram523_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram523_run32.bind (run row12112Orientation.signs 14 0xa165a194a6b365b3b5a3a6536153a3b2b3729172b362b53265327132))).map Grid.toRows)
private def box12112_15_gram523_run64 : Option (Grid 12) := box12112_15_gram523_run64Rows.map Grid.ofRows
private theorem box12112_15_gram523_run64_eq : (box12112_15_gram523_run32.bind (run row12112Orientation.signs 14 0xa165a194a6b365b3b5a3a6536153a3b2b3729172b362b53265327132)) = box12112_15_gram523_run64 := by decide +kernel

private theorem box12112_15_gram523_run : box12112_15_gram521_right.bind (run row12112Orientation.signs 78 0xa165a194a6b365b3b5a3a6536153a3b2b3729172b362b53265327132613251329271a3215321213051baa2b832b6a8b5728591a4a19472b3b583b873b5637563b2635163a25376b251b2b3729172b3626532b132a13271326132a3212130a3b853b8a2b832b69286a8b5a3b5728572b3b583b873b5637563b2638653a253b372b362a132a3b853b8a2b8a3b77285b873b5637563b263a253b3626532) = box12112_15_gram523_run64 :=
  run_from_eq row12112Orientation.signs 32 46 0xa165a194a6b365b3b5a3a6536153a3b2b3729172b362b53265327132613251329271a3215321213051baa2b832b6a8b5728591a4a19472b3b583b873b5637563b2635163a25376b251b2b3729172b3626532b132a13271326132a3212130a3b853b8a2b832b69286a8b5a3b5728572b3b583b873b5637563b2638653a253b372b362a132a3b853b8a2b8a3b77285b873b5637563b263a253b3626532 box12112_15_gram523_run0_eq (run_from_eq row12112Orientation.signs 32 14 0xa165a194a6b365b3b5a3a6536153a3b2b3729172b362b53265327132613251329271a3215321213051baa2b832b6a8b5728591a4a19472b3b583b873b5637563b2635163a25376b251b2b3729172b3626532b132a13271326132a321 box12112_15_gram523_run32_eq (box12112_15_gram523_run64_eq))

def box12112_15_gram523 : Tree 12 := .close 78 0xa165a194a6b365b3b5a3a6536153a3b2b3729172b362b53265327132613251329271a3215321213051baa2b832b6a8b5728591a4a19472b3b583b873b5637563b2635163a25376b251b2b3729172b3626532b132a13271326132a3212130a3b853b8a2b832b69286a8b5a3b5728572b3b583b873b5637563b2638653a253b372b362a132a3b853b8a2b8a3b77285b873b5637563b263a253b3626532
private theorem box12112_15_gram523_checked : box12112_15_gram523.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram521_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram523_run (by decide +kernel)

def box12112_15_gram521 : Tree 12 := .split 55 0xa7b8a3b853b8a3b7b387a8b576b3b583b873b563b263b3626532a7b853b8b387b873b563b263b362653253b8b387b873b563b263b3626532b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387a285b873b263b387b873b362 2 8 (-183611521031369) box12112_15_gram522 box12112_15_gram523
private theorem box12112_15_gram521_checked : box12112_15_gram521.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram515_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram521_run box12112_15_gram521_left_eq box12112_15_gram521_right_eq box12112_15_gram522_checked box12112_15_gram523_checked

def box12112_15_gram515 : Tree 12 := .split 3 0xb26372832130 3 6 (87226717654262) box12112_15_gram516 box12112_15_gram521
private theorem box12112_15_gram515_checked : box12112_15_gram515.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram514_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram515_run box12112_15_gram515_left_eq box12112_15_gram515_right_eq box12112_15_gram516_checked box12112_15_gram521_checked

private def box12112_15_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram514_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_15_gram524_run0 : Option (Grid 12) := box12112_15_gram524_run0Rows.map Grid.ofRows
private theorem box12112_15_gram524_run0_eq : (box12112_15_gram514_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_15_gram524_run0 := by decide +kernel

private theorem box12112_15_gram524_run : box12112_15_gram514_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_15_gram524_run0 :=
  box12112_15_gram524_run0_eq

def box12112_15_gram524 : Tree 12 := .close 1 0x8032
private theorem box12112_15_gram524_checked : box12112_15_gram524.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram514_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram524_run (by decide +kernel)

def box12112_15_gram514 : Tree 12 := .split 0 0x0 2 3 (47701517836434) box12112_15_gram515 box12112_15_gram524
theorem box12112_15_gram514_checked : box12112_15_gram514.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram513_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram514_run box12112_15_gram514_left_eq box12112_15_gram514_right_eq box12112_15_gram515_checked box12112_15_gram524_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
