module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box14.Bounds

/-! # Gram checks for row 12112 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_14_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram493_left.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_14_gram494_run0 : Option (Grid 12) := box12112_14_gram494_run0Rows.map Grid.ofRows
private theorem box12112_14_gram494_run0_eq : (box12112_14_gram493_left.bind (run row12112Orientation.signs 1 0x8652)) = box12112_14_gram494_run0 := by decide +kernel

private theorem box12112_14_gram494_run : box12112_14_gram493_left.bind (run row12112Orientation.signs 1 0x8652) = box12112_14_gram494_run0 :=
  box12112_14_gram494_run0_eq

private def box12112_14_gram494_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram494_run0 0 0 2 3 (47725595521405) false).map Grid.toRows)
private def box12112_14_gram494_left : Option (Grid 12) := box12112_14_gram494_leftRows.map Grid.ofRows
private theorem box12112_14_gram494_left_eq : splitChild? row12112Orientation.signs box12112_14_gram494_run0 0 0 2 3 (47725595521405) false = box12112_14_gram494_left := by decide +kernel

private def box12112_14_gram494_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram494_run0 0 0 2 3 (47725595521405) true).map Grid.toRows)
private def box12112_14_gram494_right : Option (Grid 12) := box12112_14_gram494_rightRows.map Grid.ofRows
private theorem box12112_14_gram494_right_eq : splitChild? row12112Orientation.signs box12112_14_gram494_run0 0 0 2 3 (47725595521405) true = box12112_14_gram494_right := by decide +kernel

private def box12112_14_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram494_left.bind (run row12112Orientation.signs 3 0xb26372832130))).map Grid.toRows)
private def box12112_14_gram495_run0 : Option (Grid 12) := box12112_14_gram495_run0Rows.map Grid.ofRows
private theorem box12112_14_gram495_run0_eq : (box12112_14_gram494_left.bind (run row12112Orientation.signs 3 0xb26372832130)) = box12112_14_gram495_run0 := by decide +kernel

private theorem box12112_14_gram495_run : box12112_14_gram494_left.bind (run row12112Orientation.signs 3 0xb26372832130) = box12112_14_gram495_run0 :=
  box12112_14_gram495_run0_eq

private def box12112_14_gram495_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram495_run0 0 0 3 6 (86900645242856) false).map Grid.toRows)
private def box12112_14_gram495_left : Option (Grid 12) := box12112_14_gram495_leftRows.map Grid.ofRows
private theorem box12112_14_gram495_left_eq : splitChild? row12112Orientation.signs box12112_14_gram495_run0 0 0 3 6 (86900645242856) false = box12112_14_gram495_left := by decide +kernel

private def box12112_14_gram495_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram495_run0 0 0 3 6 (86900645242856) true).map Grid.toRows)
private def box12112_14_gram495_right : Option (Grid 12) := box12112_14_gram495_rightRows.map Grid.ofRows
private theorem box12112_14_gram495_right_eq : splitChild? row12112Orientation.signs box12112_14_gram495_run0 0 0 3 6 (86900645242856) true = box12112_14_gram495_right := by decide +kernel

private def box12112_14_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram495_left.bind (run row12112Orientation.signs 16 0xb387b873b362b387b873b263b1737563b362b3877683b873b263b36265326132))).map Grid.toRows)
private def box12112_14_gram496_run0 : Option (Grid 12) := box12112_14_gram496_run0Rows.map Grid.ofRows
private theorem box12112_14_gram496_run0_eq : (box12112_14_gram495_left.bind (run row12112Orientation.signs 16 0xb387b873b362b387b873b263b1737563b362b3877683b873b263b36265326132)) = box12112_14_gram496_run0 := by decide +kernel

private theorem box12112_14_gram496_run : box12112_14_gram495_left.bind (run row12112Orientation.signs 16 0xb387b873b362b387b873b263b1737563b362b3877683b873b263b36265326132) = box12112_14_gram496_run0 :=
  box12112_14_gram496_run0_eq

private def box12112_14_gram496_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram496_run0 0 0 2 8 (-183382146069543) false).map Grid.toRows)
private def box12112_14_gram496_left : Option (Grid 12) := box12112_14_gram496_leftRows.map Grid.ofRows
private theorem box12112_14_gram496_left_eq : splitChild? row12112Orientation.signs box12112_14_gram496_run0 0 0 2 8 (-183382146069543) false = box12112_14_gram496_left := by decide +kernel

private def box12112_14_gram496_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram496_run0 0 0 2 8 (-183382146069543) true).map Grid.toRows)
private def box12112_14_gram496_right : Option (Grid 12) := box12112_14_gram496_rightRows.map Grid.ofRows
private theorem box12112_14_gram496_right_eq : splitChild? row12112Orientation.signs box12112_14_gram496_run0 0 0 2 8 (-183382146069543) true = box12112_14_gram496_right := by decide +kernel

private def box12112_14_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram496_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_14_gram497_run0 : Option (Grid 12) := box12112_14_gram497_run0Rows.map Grid.ofRows
private theorem box12112_14_gram497_run0_eq : (box12112_14_gram496_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_14_gram497_run0 := by decide +kernel

private theorem box12112_14_gram497_run : box12112_14_gram496_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_14_gram497_run0 :=
  box12112_14_gram497_run0_eq

def box12112_14_gram497 : Tree 12 := .close 1 0x8120
private theorem box12112_14_gram497_checked : box12112_14_gram497.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram496_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram497_run (by decide +kernel)

private def box12112_14_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram496_right.bind (run row12112Orientation.signs 32 0xb263516351b2b372b1327285b5637563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b3627285b263b372b36275327285b263b37275327285b263))).map Grid.toRows)
private def box12112_14_gram498_run0 : Option (Grid 12) := box12112_14_gram498_run0Rows.map Grid.ofRows
private theorem box12112_14_gram498_run0_eq : (box12112_14_gram496_right.bind (run row12112Orientation.signs 32 0xb263516351b2b372b1327285b5637563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b3627285b263b372b36275327285b263b37275327285b263)) = box12112_14_gram498_run0 := by decide +kernel

private def box12112_14_gram498_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram498_run0.bind (run row12112Orientation.signs 15 0xb263516351b2b372b1327285b5637563b26376b2b372b36272857563b263))).map Grid.toRows)
private def box12112_14_gram498_run32 : Option (Grid 12) := box12112_14_gram498_run32Rows.map Grid.ofRows
private theorem box12112_14_gram498_run32_eq : (box12112_14_gram498_run0.bind (run row12112Orientation.signs 15 0xb263516351b2b372b1327285b5637563b26376b2b372b36272857563b263)) = box12112_14_gram498_run32 := by decide +kernel

private theorem box12112_14_gram498_run : box12112_14_gram496_right.bind (run row12112Orientation.signs 47 0xb263516351b2b372b1327285b5637563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b3627285b263b372b36275327285b263b37275327285b263) = box12112_14_gram498_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0xb263516351b2b372b1327285b5637563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b3627285b263b372b36275327285b263b37275327285b263 box12112_14_gram498_run0_eq (box12112_14_gram498_run32_eq)

private def box12112_14_gram498_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram498_run32 0 0 2 3 (34436098497092) false).map Grid.toRows)
private def box12112_14_gram498_left : Option (Grid 12) := box12112_14_gram498_leftRows.map Grid.ofRows
private theorem box12112_14_gram498_left_eq : splitChild? row12112Orientation.signs box12112_14_gram498_run32 0 0 2 3 (34436098497092) false = box12112_14_gram498_left := by decide +kernel

private def box12112_14_gram498_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram498_run32 0 0 2 3 (34436098497092) true).map Grid.toRows)
private def box12112_14_gram498_right : Option (Grid 12) := box12112_14_gram498_rightRows.map Grid.ofRows
private theorem box12112_14_gram498_right_eq : splitChild? row12112Orientation.signs box12112_14_gram498_run32 0 0 2 3 (34436098497092) true = box12112_14_gram498_right := by decide +kernel

private def box12112_14_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram498_left.bind (run row12112Orientation.signs 32 0x51baa165a6b3b583b873b372a352a6326532b132a1325132a3b853b8a2b8a3b6a8b5a2857285b583b8737563b26376b2b372b362b53253b8a8b5728572b3b873b5637563b26376b2b372b362653261322130))).map Grid.toRows)
private def box12112_14_gram499_run0 : Option (Grid 12) := box12112_14_gram499_run0Rows.map Grid.ofRows
private theorem box12112_14_gram499_run0_eq : (box12112_14_gram498_left.bind (run row12112Orientation.signs 32 0x51baa165a6b3b583b873b372a352a6326532b132a1325132a3b853b8a2b8a3b6a8b5a2857285b583b8737563b26376b2b372b362b53253b8a8b5728572b3b873b5637563b26376b2b372b362653261322130)) = box12112_14_gram499_run0 := by decide +kernel

private def box12112_14_gram499_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram499_run0.bind (run row12112Orientation.signs 9 0x51baa165a6b3b583b873b372a352a6326532))).map Grid.toRows)
private def box12112_14_gram499_run32 : Option (Grid 12) := box12112_14_gram499_run32Rows.map Grid.ofRows
private theorem box12112_14_gram499_run32_eq : (box12112_14_gram499_run0.bind (run row12112Orientation.signs 9 0x51baa165a6b3b583b873b372a352a6326532)) = box12112_14_gram499_run32 := by decide +kernel

private theorem box12112_14_gram499_run : box12112_14_gram498_left.bind (run row12112Orientation.signs 41 0x51baa165a6b3b583b873b372a352a6326532b132a1325132a3b853b8a2b8a3b6a8b5a2857285b583b8737563b26376b2b372b362b53253b8a8b5728572b3b873b5637563b26376b2b372b362653261322130) = box12112_14_gram499_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0x51baa165a6b3b583b873b372a352a6326532b132a1325132a3b853b8a2b8a3b6a8b5a2857285b583b8737563b26376b2b372b362b53253b8a8b5728572b3b873b5637563b26376b2b372b362653261322130 box12112_14_gram499_run0_eq (box12112_14_gram499_run32_eq)

def box12112_14_gram499 : Tree 12 := .close 41 0x51baa165a6b3b583b873b372a352a6326532b132a1325132a3b853b8a2b8a3b6a8b5a2857285b583b8737563b26376b2b372b362b53253b8a8b5728572b3b873b5637563b26376b2b372b362653261322130
private theorem box12112_14_gram499_checked : box12112_14_gram499.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram498_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram499_run (by decide +kernel)

private def box12112_14_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram498_right.bind (run row12112Orientation.signs 32 0x325151bab1a5a194b563b3729172a152a2b1b1a57285a194b5637563b26376b2b372a1729172b362b1329271a721a2857285a1947563b26376b2b3729172a8b5728572837183b873b5637563b263b36281526532813251322130))).map Grid.toRows)
private def box12112_14_gram500_run0 : Option (Grid 12) := box12112_14_gram500_run0Rows.map Grid.ofRows
private theorem box12112_14_gram500_run0_eq : (box12112_14_gram498_right.bind (run row12112Orientation.signs 32 0x325151bab1a5a194b563b3729172a152a2b1b1a57285a194b5637563b26376b2b372a1729172b362b1329271a721a2857285a1947563b26376b2b3729172a8b5728572837183b873b5637563b263b36281526532813251322130)) = box12112_14_gram500_run0 := by decide +kernel

private def box12112_14_gram500_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram500_run0.bind (run row12112Orientation.signs 13 0x325151bab1a5a194b563b3729172a152a2b1b1a57285a194b563))).map Grid.toRows)
private def box12112_14_gram500_run32 : Option (Grid 12) := box12112_14_gram500_run32Rows.map Grid.ofRows
private theorem box12112_14_gram500_run32_eq : (box12112_14_gram500_run0.bind (run row12112Orientation.signs 13 0x325151bab1a5a194b563b3729172a152a2b1b1a57285a194b563)) = box12112_14_gram500_run32 := by decide +kernel

private theorem box12112_14_gram500_run : box12112_14_gram498_right.bind (run row12112Orientation.signs 45 0x325151bab1a5a194b563b3729172a152a2b1b1a57285a194b5637563b26376b2b372a1729172b362b1329271a721a2857285a1947563b26376b2b3729172a8b5728572837183b873b5637563b263b36281526532813251322130) = box12112_14_gram500_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0x325151bab1a5a194b563b3729172a152a2b1b1a57285a194b5637563b26376b2b372a1729172b362b1329271a721a2857285a1947563b26376b2b3729172a8b5728572837183b873b5637563b263b36281526532813251322130 box12112_14_gram500_run0_eq (box12112_14_gram500_run32_eq)

def box12112_14_gram500 : Tree 12 := .close 45 0x325151bab1a5a194b563b3729172a152a2b1b1a57285a194b5637563b26376b2b372a1729172b362b1329271a721a2857285a1947563b26376b2b3729172a8b5728572837183b873b5637563b263b36281526532813251322130
private theorem box12112_14_gram500_checked : box12112_14_gram500.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram498_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram500_run (by decide +kernel)

def box12112_14_gram498 : Tree 12 := .split 47 0xb263516351b2b372b1327285b5637563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b3627285b263b372b36275327285b263b37275327285b263 2 3 (34436098497092) box12112_14_gram499 box12112_14_gram500
private theorem box12112_14_gram498_checked : box12112_14_gram498.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram496_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram498_run box12112_14_gram498_left_eq box12112_14_gram498_right_eq box12112_14_gram499_checked box12112_14_gram500_checked

def box12112_14_gram496 : Tree 12 := .split 16 0xb387b873b362b387b873b263b1737563b362b3877683b873b263b36265326132 2 8 (-183382146069543) box12112_14_gram497 box12112_14_gram498
private theorem box12112_14_gram496_checked : box12112_14_gram496.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram495_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram496_run box12112_14_gram496_left_eq box12112_14_gram496_right_eq box12112_14_gram497_checked box12112_14_gram498_checked

private def box12112_14_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram495_right.bind (run row12112Orientation.signs 32 0xa3b853b8a3b7b38776b3b873b387b873b563b263b3626532a7b853b8b387b873b563b263b3626532b387b873b263b36253b8b387b873b563b263b3626532b387b873b263b362b387b873b263b362b387a285b873b263b362b387b873b263b362b387b873b263b362))).map Grid.toRows)
private def box12112_14_gram501_run0 : Option (Grid 12) := box12112_14_gram501_run0Rows.map Grid.ofRows
private theorem box12112_14_gram501_run0_eq : (box12112_14_gram495_right.bind (run row12112Orientation.signs 32 0xa3b853b8a3b7b38776b3b873b387b873b563b263b3626532a7b853b8b387b873b563b263b3626532b387b873b263b36253b8b387b873b563b263b3626532b387b873b263b362b387b873b263b362b387a285b873b263b362b387b873b263b362b387b873b263b362)) = box12112_14_gram501_run0 := by decide +kernel

private def box12112_14_gram501_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram501_run0.bind (run row12112Orientation.signs 20 0xa3b853b8a3b7b38776b3b873b387b873b563b263b3626532a7b853b8b387b873b563b263b3626532))).map Grid.toRows)
private def box12112_14_gram501_run32 : Option (Grid 12) := box12112_14_gram501_run32Rows.map Grid.ofRows
private theorem box12112_14_gram501_run32_eq : (box12112_14_gram501_run0.bind (run row12112Orientation.signs 20 0xa3b853b8a3b7b38776b3b873b387b873b563b263b3626532a7b853b8b387b873b563b263b3626532)) = box12112_14_gram501_run32 := by decide +kernel

private theorem box12112_14_gram501_run : box12112_14_gram495_right.bind (run row12112Orientation.signs 52 0xa3b853b8a3b7b38776b3b873b387b873b563b263b3626532a7b853b8b387b873b563b263b3626532b387b873b263b36253b8b387b873b563b263b3626532b387b873b263b362b387b873b263b362b387a285b873b263b362b387b873b263b362b387b873b263b362) = box12112_14_gram501_run32 :=
  run_from_eq row12112Orientation.signs 32 20 0xa3b853b8a3b7b38776b3b873b387b873b563b263b3626532a7b853b8b387b873b563b263b3626532b387b873b263b36253b8b387b873b563b263b3626532b387b873b263b362b387b873b263b362b387a285b873b263b362b387b873b263b362b387b873b263b362 box12112_14_gram501_run0_eq (box12112_14_gram501_run32_eq)

private def box12112_14_gram501_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram501_run32 0 0 2 8 (-183382146069543) false).map Grid.toRows)
private def box12112_14_gram501_left : Option (Grid 12) := box12112_14_gram501_leftRows.map Grid.ofRows
private theorem box12112_14_gram501_left_eq : splitChild? row12112Orientation.signs box12112_14_gram501_run32 0 0 2 8 (-183382146069543) false = box12112_14_gram501_left := by decide +kernel

private def box12112_14_gram501_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram501_run32 0 0 2 8 (-183382146069543) true).map Grid.toRows)
private def box12112_14_gram501_right : Option (Grid 12) := box12112_14_gram501_rightRows.map Grid.ofRows
private theorem box12112_14_gram501_right_eq : splitChild? row12112Orientation.signs box12112_14_gram501_run32 0 0 2 8 (-183382146069543) true = box12112_14_gram501_right := by decide +kernel

private def box12112_14_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram501_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_14_gram502_run0 : Option (Grid 12) := box12112_14_gram502_run0Rows.map Grid.ofRows
private theorem box12112_14_gram502_run0_eq : (box12112_14_gram501_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_14_gram502_run0 := by decide +kernel

private theorem box12112_14_gram502_run : box12112_14_gram501_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_14_gram502_run0 :=
  box12112_14_gram502_run0_eq

def box12112_14_gram502 : Tree 12 := .close 1 0x8120
private theorem box12112_14_gram502_checked : box12112_14_gram502.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram501_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram502_run (by decide +kernel)

private def box12112_14_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram501_right.bind (run row12112Orientation.signs 32 0x5321213051ba32b6a194b563516351b2b3729172b3626532b132a13271326132a3212130a3b853b8a2b832b69286a8b5a3b5728572b3b583b873b5637563b2638653b372b362a132a3b8a8b5728576b3b5837563b263a253b3626532))).map Grid.toRows)
private def box12112_14_gram503_run0 : Option (Grid 12) := box12112_14_gram503_run0Rows.map Grid.ofRows
private theorem box12112_14_gram503_run0_eq : (box12112_14_gram501_right.bind (run row12112Orientation.signs 32 0x5321213051ba32b6a194b563516351b2b3729172b3626532b132a13271326132a3212130a3b853b8a2b832b69286a8b5a3b5728572b3b583b873b5637563b2638653b372b362a132a3b8a8b5728576b3b5837563b263a253b3626532)) = box12112_14_gram503_run0 := by decide +kernel

private def box12112_14_gram503_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram503_run0.bind (run row12112Orientation.signs 14 0x5321213051ba32b6a194b563516351b2b3729172b3626532b132a132))).map Grid.toRows)
private def box12112_14_gram503_run32 : Option (Grid 12) := box12112_14_gram503_run32Rows.map Grid.ofRows
private theorem box12112_14_gram503_run32_eq : (box12112_14_gram503_run0.bind (run row12112Orientation.signs 14 0x5321213051ba32b6a194b563516351b2b3729172b3626532b132a132)) = box12112_14_gram503_run32 := by decide +kernel

private theorem box12112_14_gram503_run : box12112_14_gram501_right.bind (run row12112Orientation.signs 46 0x5321213051ba32b6a194b563516351b2b3729172b3626532b132a13271326132a3212130a3b853b8a2b832b69286a8b5a3b5728572b3b583b873b5637563b2638653b372b362a132a3b8a8b5728576b3b5837563b263a253b3626532) = box12112_14_gram503_run32 :=
  run_from_eq row12112Orientation.signs 32 14 0x5321213051ba32b6a194b563516351b2b3729172b3626532b132a13271326132a3212130a3b853b8a2b832b69286a8b5a3b5728572b3b583b873b5637563b2638653b372b362a132a3b8a8b5728576b3b5837563b263a253b3626532 box12112_14_gram503_run0_eq (box12112_14_gram503_run32_eq)

def box12112_14_gram503 : Tree 12 := .close 46 0x5321213051ba32b6a194b563516351b2b3729172b3626532b132a13271326132a3212130a3b853b8a2b832b69286a8b5a3b5728572b3b583b873b5637563b2638653b372b362a132a3b8a8b5728576b3b5837563b263a253b3626532
private theorem box12112_14_gram503_checked : box12112_14_gram503.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram501_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram503_run (by decide +kernel)

def box12112_14_gram501 : Tree 12 := .split 52 0xa3b853b8a3b7b38776b3b873b387b873b563b263b3626532a7b853b8b387b873b563b263b3626532b387b873b263b36253b8b387b873b563b263b3626532b387b873b263b362b387b873b263b362b387a285b873b263b362b387b873b263b362b387b873b263b362 2 8 (-183382146069543) box12112_14_gram502 box12112_14_gram503
private theorem box12112_14_gram501_checked : box12112_14_gram501.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram495_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram501_run box12112_14_gram501_left_eq box12112_14_gram501_right_eq box12112_14_gram502_checked box12112_14_gram503_checked

def box12112_14_gram495 : Tree 12 := .split 3 0xb26372832130 3 6 (86900645242856) box12112_14_gram496 box12112_14_gram501
private theorem box12112_14_gram495_checked : box12112_14_gram495.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram494_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram495_run box12112_14_gram495_left_eq box12112_14_gram495_right_eq box12112_14_gram496_checked box12112_14_gram501_checked

private def box12112_14_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram494_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_14_gram504_run0 : Option (Grid 12) := box12112_14_gram504_run0Rows.map Grid.ofRows
private theorem box12112_14_gram504_run0_eq : (box12112_14_gram494_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_14_gram504_run0 := by decide +kernel

private theorem box12112_14_gram504_run : box12112_14_gram494_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_14_gram504_run0 :=
  box12112_14_gram504_run0_eq

def box12112_14_gram504 : Tree 12 := .close 1 0x8032
private theorem box12112_14_gram504_checked : box12112_14_gram504.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram494_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram504_run (by decide +kernel)

def box12112_14_gram494 : Tree 12 := .split 1 0x8652 2 3 (47725595521405) box12112_14_gram495 box12112_14_gram504
theorem box12112_14_gram494_checked : box12112_14_gram494.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram493_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram494_run box12112_14_gram494_left_eq box12112_14_gram494_right_eq box12112_14_gram495_checked box12112_14_gram504_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
