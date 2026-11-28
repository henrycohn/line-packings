module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box16.Bounds

/-! # Gram checks for row 12112 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_16_gram540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram539_left.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_16_gram540_run0 : Option (Grid 12) := box12112_16_gram540_run0Rows.map Grid.ofRows
private theorem box12112_16_gram540_run0_eq : (box12112_16_gram539_left.bind (run row12112Orientation.signs 1 0x8652)) = box12112_16_gram540_run0 := by decide +kernel

private theorem box12112_16_gram540_run : box12112_16_gram539_left.bind (run row12112Orientation.signs 1 0x8652) = box12112_16_gram540_run0 :=
  box12112_16_gram540_run0_eq

private def box12112_16_gram540_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram540_run0 0 0 2 3 (47677021683513) false).map Grid.toRows)
private def box12112_16_gram540_left : Option (Grid 12) := box12112_16_gram540_leftRows.map Grid.ofRows
private theorem box12112_16_gram540_left_eq : splitChild? row12112Orientation.signs box12112_16_gram540_run0 0 0 2 3 (47677021683513) false = box12112_16_gram540_left := by decide +kernel

private def box12112_16_gram540_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram540_run0 0 0 2 3 (47677021683513) true).map Grid.toRows)
private def box12112_16_gram540_right : Option (Grid 12) := box12112_16_gram540_rightRows.map Grid.ofRows
private theorem box12112_16_gram540_right_eq : splitChild? row12112Orientation.signs box12112_16_gram540_run0 0 0 2 3 (47677021683513) true = box12112_16_gram540_right := by decide +kernel

private def box12112_16_gram541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram540_left.bind (run row12112Orientation.signs 2 0x72832130))).map Grid.toRows)
private def box12112_16_gram541_run0 : Option (Grid 12) := box12112_16_gram541_run0Rows.map Grid.ofRows
private theorem box12112_16_gram541_run0_eq : (box12112_16_gram540_left.bind (run row12112Orientation.signs 2 0x72832130)) = box12112_16_gram541_run0 := by decide +kernel

private theorem box12112_16_gram541_run : box12112_16_gram540_left.bind (run row12112Orientation.signs 2 0x72832130) = box12112_16_gram541_run0 :=
  box12112_16_gram541_run0_eq

private def box12112_16_gram541_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram541_run0 0 0 3 6 (87553456830974) false).map Grid.toRows)
private def box12112_16_gram541_left : Option (Grid 12) := box12112_16_gram541_leftRows.map Grid.ofRows
private theorem box12112_16_gram541_left_eq : splitChild? row12112Orientation.signs box12112_16_gram541_run0 0 0 3 6 (87553456830974) false = box12112_16_gram541_left := by decide +kernel

private def box12112_16_gram541_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram541_run0 0 0 3 6 (87553456830974) true).map Grid.toRows)
private def box12112_16_gram541_right : Option (Grid 12) := box12112_16_gram541_rightRows.map Grid.ofRows
private theorem box12112_16_gram541_right_eq : splitChild? row12112Orientation.signs box12112_16_gram541_run0 0 0 3 6 (87553456830974) true = box12112_16_gram541_right := by decide +kernel

private def box12112_16_gram542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram541_left.bind (run row12112Orientation.signs 13 0xb387b873b362b173b263b387b8737563b3627683b26365326132))).map Grid.toRows)
private def box12112_16_gram542_run0 : Option (Grid 12) := box12112_16_gram542_run0Rows.map Grid.ofRows
private theorem box12112_16_gram542_run0_eq : (box12112_16_gram541_left.bind (run row12112Orientation.signs 13 0xb387b873b362b173b263b387b8737563b3627683b26365326132)) = box12112_16_gram542_run0 := by decide +kernel

private theorem box12112_16_gram542_run : box12112_16_gram541_left.bind (run row12112Orientation.signs 13 0xb387b873b362b173b263b387b8737563b3627683b26365326132) = box12112_16_gram542_run0 :=
  box12112_16_gram542_run0_eq

private def box12112_16_gram542_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram542_run0 0 0 2 8 (-183840956603774) false).map Grid.toRows)
private def box12112_16_gram542_left : Option (Grid 12) := box12112_16_gram542_leftRows.map Grid.ofRows
private theorem box12112_16_gram542_left_eq : splitChild? row12112Orientation.signs box12112_16_gram542_run0 0 0 2 8 (-183840956603774) false = box12112_16_gram542_left := by decide +kernel

private def box12112_16_gram542_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram542_run0 0 0 2 8 (-183840956603774) true).map Grid.toRows)
private def box12112_16_gram542_right : Option (Grid 12) := box12112_16_gram542_rightRows.map Grid.ofRows
private theorem box12112_16_gram542_right_eq : splitChild? row12112Orientation.signs box12112_16_gram542_run0 0 0 2 8 (-183840956603774) true = box12112_16_gram542_right := by decide +kernel

private def box12112_16_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram542_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_16_gram543_run0 : Option (Grid 12) := box12112_16_gram543_run0Rows.map Grid.ofRows
private theorem box12112_16_gram543_run0_eq : (box12112_16_gram542_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_16_gram543_run0 := by decide +kernel

private theorem box12112_16_gram543_run : box12112_16_gram542_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_16_gram543_run0 :=
  box12112_16_gram543_run0_eq

def box12112_16_gram543 : Tree 12 := .close 1 0x8120
private theorem box12112_16_gram543_checked : box12112_16_gram543.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram542_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram543_run (by decide +kernel)

private def box12112_16_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram542_right.bind (run row12112Orientation.signs 32 0xa8b572857563b26376b2b372b263516351b2b372b1327285b873b5637563b26376b2b37272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b3627285b263b372b36275327285b263b37275327285b2635082))).map Grid.toRows)
private def box12112_16_gram544_run0 : Option (Grid 12) := box12112_16_gram544_run0Rows.map Grid.ofRows
private theorem box12112_16_gram544_run0_eq : (box12112_16_gram542_right.bind (run row12112Orientation.signs 32 0xa8b572857563b26376b2b372b263516351b2b372b1327285b873b5637563b26376b2b37272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b3627285b263b372b36275327285b263b37275327285b2635082)) = box12112_16_gram544_run0 := by decide +kernel

private def box12112_16_gram544_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram544_run0.bind (run row12112Orientation.signs 16 0xa8b572857563b26376b2b372b263516351b2b372b1327285b873b5637563b263))).map Grid.toRows)
private def box12112_16_gram544_run32 : Option (Grid 12) := box12112_16_gram544_run32Rows.map Grid.ofRows
private theorem box12112_16_gram544_run32_eq : (box12112_16_gram544_run0.bind (run row12112Orientation.signs 16 0xa8b572857563b26376b2b372b263516351b2b372b1327285b873b5637563b263)) = box12112_16_gram544_run32 := by decide +kernel

private theorem box12112_16_gram544_run : box12112_16_gram542_right.bind (run row12112Orientation.signs 48 0xa8b572857563b26376b2b372b263516351b2b372b1327285b873b5637563b26376b2b37272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b3627285b263b372b36275327285b263b37275327285b2635082) = box12112_16_gram544_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0xa8b572857563b26376b2b372b263516351b2b372b1327285b873b5637563b26376b2b37272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b3627285b263b372b36275327285b263b37275327285b2635082 box12112_16_gram544_run0_eq (box12112_16_gram544_run32_eq)

private def box12112_16_gram544_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram544_run32 0 0 2 3 (34954028040802) false).map Grid.toRows)
private def box12112_16_gram544_left : Option (Grid 12) := box12112_16_gram544_leftRows.map Grid.ofRows
private theorem box12112_16_gram544_left_eq : splitChild? row12112Orientation.signs box12112_16_gram544_run32 0 0 2 3 (34954028040802) false = box12112_16_gram544_left := by decide +kernel

private def box12112_16_gram544_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram544_run32 0 0 2 3 (34954028040802) true).map Grid.toRows)
private def box12112_16_gram544_right : Option (Grid 12) := box12112_16_gram544_rightRows.map Grid.ofRows
private theorem box12112_16_gram544_right_eq : splitChild? row12112Orientation.signs box12112_16_gram544_run32 0 0 2 3 (34954028040802) true = box12112_16_gram544_right := by decide +kernel

private def box12112_16_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram544_left.bind (run row12112Orientation.signs 32 0x51baa165a6b3b583b873b372b362a352a632b132a1325132a3b853b8a2b8a8b5a2857285b583b8737563b26376b2b372b36253b8a3b6a8b5728572b3b873b5637563b263a6b276b2b372a285728572b37563b263b372b362653261322130))).map Grid.toRows)
private def box12112_16_gram545_run0 : Option (Grid 12) := box12112_16_gram545_run0Rows.map Grid.ofRows
private theorem box12112_16_gram545_run0_eq : (box12112_16_gram544_left.bind (run row12112Orientation.signs 32 0x51baa165a6b3b583b873b372b362a352a632b132a1325132a3b853b8a2b8a8b5a2857285b583b8737563b26376b2b372b36253b8a3b6a8b5728572b3b873b5637563b263a6b276b2b372a285728572b37563b263b372b362653261322130)) = box12112_16_gram545_run0 := by decide +kernel

private def box12112_16_gram545_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram545_run0.bind (run row12112Orientation.signs 15 0x51baa165a6b3b583b873b372b362a352a632b132a1325132a3b853b8a2b8))).map Grid.toRows)
private def box12112_16_gram545_run32 : Option (Grid 12) := box12112_16_gram545_run32Rows.map Grid.ofRows
private theorem box12112_16_gram545_run32_eq : (box12112_16_gram545_run0.bind (run row12112Orientation.signs 15 0x51baa165a6b3b583b873b372b362a352a632b132a1325132a3b853b8a2b8)) = box12112_16_gram545_run32 := by decide +kernel

private theorem box12112_16_gram545_run : box12112_16_gram544_left.bind (run row12112Orientation.signs 47 0x51baa165a6b3b583b873b372b362a352a632b132a1325132a3b853b8a2b8a8b5a2857285b583b8737563b26376b2b372b36253b8a3b6a8b5728572b3b873b5637563b263a6b276b2b372a285728572b37563b263b372b362653261322130) = box12112_16_gram545_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0x51baa165a6b3b583b873b372b362a352a632b132a1325132a3b853b8a2b8a8b5a2857285b583b8737563b26376b2b372b36253b8a3b6a8b5728572b3b873b5637563b263a6b276b2b372a285728572b37563b263b372b362653261322130 box12112_16_gram545_run0_eq (box12112_16_gram545_run32_eq)

def box12112_16_gram545 : Tree 12 := .close 47 0x51baa165a6b3b583b873b372b362a352a632b132a1325132a3b853b8a2b8a8b5a2857285b583b8737563b26376b2b372b36253b8a3b6a8b5728572b3b873b5637563b263a6b276b2b372a285728572b37563b263b372b362653261322130
private theorem box12112_16_gram545_checked : box12112_16_gram545.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram544_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram545_run (by decide +kernel)

private def box12112_16_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram544_right.bind (run row12112Orientation.signs 32 0x8032325151bab1a5a194b563b3729172a152a2b19271b321b1a5a2857285a194b5637563b26376b2b372a1729172b362b1329271a721a8b5a2857285a194b873b5637563b26376b2b372a1729172b36265329271a7215120a8b5a285728572837183b873b5637563b26376b25382b372b36281526532813251322130))).map Grid.toRows)
private def box12112_16_gram546_run0 : Option (Grid 12) := box12112_16_gram546_run0Rows.map Grid.ofRows
private theorem box12112_16_gram546_run0_eq : (box12112_16_gram544_right.bind (run row12112Orientation.signs 32 0x8032325151bab1a5a194b563b3729172a152a2b19271b321b1a5a2857285a194b5637563b26376b2b372a1729172b362b1329271a721a8b5a2857285a194b873b5637563b26376b2b372a1729172b36265329271a7215120a8b5a285728572837183b873b5637563b26376b25382b372b36281526532813251322130)) = box12112_16_gram546_run0 := by decide +kernel

private def box12112_16_gram546_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram546_run0.bind (run row12112Orientation.signs 30 0x8032325151bab1a5a194b563b3729172a152a2b19271b321b1a5a2857285a194b5637563b26376b2b372a1729172b362b1329271a721a8b5a2857285))).map Grid.toRows)
private def box12112_16_gram546_run32 : Option (Grid 12) := box12112_16_gram546_run32Rows.map Grid.ofRows
private theorem box12112_16_gram546_run32_eq : (box12112_16_gram546_run0.bind (run row12112Orientation.signs 30 0x8032325151bab1a5a194b563b3729172a152a2b19271b321b1a5a2857285a194b5637563b26376b2b372a1729172b362b1329271a721a8b5a2857285)) = box12112_16_gram546_run32 := by decide +kernel

private theorem box12112_16_gram546_run : box12112_16_gram544_right.bind (run row12112Orientation.signs 62 0x8032325151bab1a5a194b563b3729172a152a2b19271b321b1a5a2857285a194b5637563b26376b2b372a1729172b362b1329271a721a8b5a2857285a194b873b5637563b26376b2b372a1729172b36265329271a7215120a8b5a285728572837183b873b5637563b26376b25382b372b36281526532813251322130) = box12112_16_gram546_run32 :=
  run_from_eq row12112Orientation.signs 32 30 0x8032325151bab1a5a194b563b3729172a152a2b19271b321b1a5a2857285a194b5637563b26376b2b372a1729172b362b1329271a721a8b5a2857285a194b873b5637563b26376b2b372a1729172b36265329271a7215120a8b5a285728572837183b873b5637563b26376b25382b372b36281526532813251322130 box12112_16_gram546_run0_eq (box12112_16_gram546_run32_eq)

def box12112_16_gram546 : Tree 12 := .close 62 0x8032325151bab1a5a194b563b3729172a152a2b19271b321b1a5a2857285a194b5637563b26376b2b372a1729172b362b1329271a721a8b5a2857285a194b873b5637563b26376b2b372a1729172b36265329271a7215120a8b5a285728572837183b873b5637563b26376b25382b372b36281526532813251322130
private theorem box12112_16_gram546_checked : box12112_16_gram546.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram544_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram546_run (by decide +kernel)

def box12112_16_gram544 : Tree 12 := .split 48 0xa8b572857563b26376b2b372b263516351b2b372b1327285b873b5637563b26376b2b37272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b3627285b263b372b36275327285b263b37275327285b2635082 2 3 (34954028040802) box12112_16_gram545 box12112_16_gram546
private theorem box12112_16_gram544_checked : box12112_16_gram544.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram542_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram544_run box12112_16_gram544_left_eq box12112_16_gram544_right_eq box12112_16_gram545_checked box12112_16_gram546_checked

def box12112_16_gram542 : Tree 12 := .split 13 0xb387b873b362b173b263b387b8737563b3627683b26365326132 2 8 (-183840956603774) box12112_16_gram543 box12112_16_gram544
private theorem box12112_16_gram542_checked : box12112_16_gram542.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram541_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram542_run box12112_16_gram542_left_eq box12112_16_gram542_right_eq box12112_16_gram543_checked box12112_16_gram544_checked

private def box12112_16_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram541_right.bind (run row12112Orientation.signs 32 0xa7b853b8b38776b3b873b563b263b36253b8b387b873b563b263b3626532b387b873b263b362b387b873b263b362b387b873b263b362b387a285b873b263b387b873b362b173b263))).map Grid.toRows)
private def box12112_16_gram547_run0 : Option (Grid 12) := box12112_16_gram547_run0Rows.map Grid.ofRows
private theorem box12112_16_gram547_run0_eq : (box12112_16_gram541_right.bind (run row12112Orientation.signs 32 0xa7b853b8b38776b3b873b563b263b36253b8b387b873b563b263b3626532b387b873b263b362b387b873b263b362b387b873b263b362b387a285b873b263b387b873b362b173b263)) = box12112_16_gram547_run0 := by decide +kernel

private def box12112_16_gram547_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram547_run0.bind (run row12112Orientation.signs 4 0xa7b853b8b38776b3))).map Grid.toRows)
private def box12112_16_gram547_run32 : Option (Grid 12) := box12112_16_gram547_run32Rows.map Grid.ofRows
private theorem box12112_16_gram547_run32_eq : (box12112_16_gram547_run0.bind (run row12112Orientation.signs 4 0xa7b853b8b38776b3)) = box12112_16_gram547_run32 := by decide +kernel

private theorem box12112_16_gram547_run : box12112_16_gram541_right.bind (run row12112Orientation.signs 36 0xa7b853b8b38776b3b873b563b263b36253b8b387b873b563b263b3626532b387b873b263b362b387b873b263b362b387b873b263b362b387a285b873b263b387b873b362b173b263) = box12112_16_gram547_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0xa7b853b8b38776b3b873b563b263b36253b8b387b873b563b263b3626532b387b873b263b362b387b873b263b362b387b873b263b362b387a285b873b263b387b873b362b173b263 box12112_16_gram547_run0_eq (box12112_16_gram547_run32_eq)

private def box12112_16_gram547_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram547_run32 0 0 2 8 (-183840956603774) false).map Grid.toRows)
private def box12112_16_gram547_left : Option (Grid 12) := box12112_16_gram547_leftRows.map Grid.ofRows
private theorem box12112_16_gram547_left_eq : splitChild? row12112Orientation.signs box12112_16_gram547_run32 0 0 2 8 (-183840956603774) false = box12112_16_gram547_left := by decide +kernel

private def box12112_16_gram547_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram547_run32 0 0 2 8 (-183840956603774) true).map Grid.toRows)
private def box12112_16_gram547_right : Option (Grid 12) := box12112_16_gram547_rightRows.map Grid.ofRows
private theorem box12112_16_gram547_right_eq : splitChild? row12112Orientation.signs box12112_16_gram547_run32 0 0 2 8 (-183840956603774) true = box12112_16_gram547_right := by decide +kernel

private def box12112_16_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram547_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_16_gram548_run0 : Option (Grid 12) := box12112_16_gram548_run0Rows.map Grid.ofRows
private theorem box12112_16_gram548_run0_eq : (box12112_16_gram547_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_16_gram548_run0 := by decide +kernel

private theorem box12112_16_gram548_run : box12112_16_gram547_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_16_gram548_run0 :=
  box12112_16_gram548_run0_eq

def box12112_16_gram548 : Tree 12 := .close 1 0x8120
private theorem box12112_16_gram548_checked : box12112_16_gram548.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram547_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram548_run (by decide +kernel)

private def box12112_16_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram547_right.bind (run row12112Orientation.signs 32 0x21b7b1a57285a19482b3b583b873b2632153b3729172b362b532713251327521213051ba53b832b69286728572b3b873b5637563b2635163865376b251b2b372b3626532b132a132713261325132213053b832b6a3b5728572b3b583b873b5637563b263a253b372b3626532a3b853b8a3b7728576b3b873b5637563b263b3626532))).map Grid.toRows)
private def box12112_16_gram549_run0 : Option (Grid 12) := box12112_16_gram549_run0Rows.map Grid.ofRows
private theorem box12112_16_gram549_run0_eq : (box12112_16_gram547_right.bind (run row12112Orientation.signs 32 0x21b7b1a57285a19482b3b583b873b2632153b3729172b362b532713251327521213051ba53b832b69286728572b3b873b5637563b2635163865376b251b2b372b3626532b132a132713261325132213053b832b6a3b5728572b3b583b873b5637563b263a253b372b3626532a3b853b8a3b7728576b3b873b5637563b263b3626532)) = box12112_16_gram549_run0 := by decide +kernel

private def box12112_16_gram549_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram549_run0.bind (run row12112Orientation.signs 32 0x21b7b1a57285a19482b3b583b873b2632153b3729172b362b532713251327521213051ba53b832b69286728572b3b873b5637563b2635163865376b251b2b372b362))).map Grid.toRows)
private def box12112_16_gram549_run32 : Option (Grid 12) := box12112_16_gram549_run32Rows.map Grid.ofRows
private theorem box12112_16_gram549_run32_eq : (box12112_16_gram549_run0.bind (run row12112Orientation.signs 32 0x21b7b1a57285a19482b3b583b873b2632153b3729172b362b532713251327521213051ba53b832b69286728572b3b873b5637563b2635163865376b251b2b372b362)) = box12112_16_gram549_run32 := by decide +kernel

private def box12112_16_gram549_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram549_run32.bind (run row12112Orientation.signs 1 0x21b7))).map Grid.toRows)
private def box12112_16_gram549_run64 : Option (Grid 12) := box12112_16_gram549_run64Rows.map Grid.ofRows
private theorem box12112_16_gram549_run64_eq : (box12112_16_gram549_run32.bind (run row12112Orientation.signs 1 0x21b7)) = box12112_16_gram549_run64 := by decide +kernel

private theorem box12112_16_gram549_run : box12112_16_gram547_right.bind (run row12112Orientation.signs 65 0x21b7b1a57285a19482b3b583b873b2632153b3729172b362b532713251327521213051ba53b832b69286728572b3b873b5637563b2635163865376b251b2b372b3626532b132a132713261325132213053b832b6a3b5728572b3b583b873b5637563b263a253b372b3626532a3b853b8a3b7728576b3b873b5637563b263b3626532) = box12112_16_gram549_run64 :=
  run_from_eq row12112Orientation.signs 32 33 0x21b7b1a57285a19482b3b583b873b2632153b3729172b362b532713251327521213051ba53b832b69286728572b3b873b5637563b2635163865376b251b2b372b3626532b132a132713261325132213053b832b6a3b5728572b3b583b873b5637563b263a253b372b3626532a3b853b8a3b7728576b3b873b5637563b263b3626532 box12112_16_gram549_run0_eq (run_from_eq row12112Orientation.signs 32 1 0x21b7b1a57285a19482b3b583b873b2632153b3729172b362b532713251327521213051ba53b832b69286728572b3b873b5637563b2635163865376b251b2b372b362 box12112_16_gram549_run32_eq (box12112_16_gram549_run64_eq))

def box12112_16_gram549 : Tree 12 := .close 65 0x21b7b1a57285a19482b3b583b873b2632153b3729172b362b532713251327521213051ba53b832b69286728572b3b873b5637563b2635163865376b251b2b372b3626532b132a132713261325132213053b832b6a3b5728572b3b583b873b5637563b263a253b372b3626532a3b853b8a3b7728576b3b873b5637563b263b3626532
private theorem box12112_16_gram549_checked : box12112_16_gram549.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram547_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram549_run (by decide +kernel)

def box12112_16_gram547 : Tree 12 := .split 36 0xa7b853b8b38776b3b873b563b263b36253b8b387b873b563b263b3626532b387b873b263b362b387b873b263b362b387b873b263b362b387a285b873b263b387b873b362b173b263 2 8 (-183840956603774) box12112_16_gram548 box12112_16_gram549
private theorem box12112_16_gram547_checked : box12112_16_gram547.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram541_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram547_run box12112_16_gram547_left_eq box12112_16_gram547_right_eq box12112_16_gram548_checked box12112_16_gram549_checked

def box12112_16_gram541 : Tree 12 := .split 2 0x72832130 3 6 (87553456830974) box12112_16_gram542 box12112_16_gram547
private theorem box12112_16_gram541_checked : box12112_16_gram541.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram540_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram541_run box12112_16_gram541_left_eq box12112_16_gram541_right_eq box12112_16_gram542_checked box12112_16_gram547_checked

private def box12112_16_gram550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram540_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_16_gram550_run0 : Option (Grid 12) := box12112_16_gram550_run0Rows.map Grid.ofRows
private theorem box12112_16_gram550_run0_eq : (box12112_16_gram540_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_16_gram550_run0 := by decide +kernel

private theorem box12112_16_gram550_run : box12112_16_gram540_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_16_gram550_run0 :=
  box12112_16_gram550_run0_eq

def box12112_16_gram550 : Tree 12 := .close 1 0x8032
private theorem box12112_16_gram550_checked : box12112_16_gram550.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram540_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram550_run (by decide +kernel)

def box12112_16_gram540 : Tree 12 := .split 1 0x8652 2 3 (47677021683513) box12112_16_gram541 box12112_16_gram550
theorem box12112_16_gram540_checked : box12112_16_gram540.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram539_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram540_run box12112_16_gram540_left_eq box12112_16_gram540_right_eq box12112_16_gram541_checked box12112_16_gram550_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
