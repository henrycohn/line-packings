module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box13.Bounds

/-! # Gram checks for row 12112 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_13_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram461_left.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_13_gram462_run0 : Option (Grid 12) := box12112_13_gram462_run0Rows.map Grid.ofRows
private theorem box12112_13_gram462_run0_eq : (box12112_13_gram461_left.bind (run row12112Orientation.signs 1 0x8652)) = box12112_13_gram462_run0 := by decide +kernel

private theorem box12112_13_gram462_run : box12112_13_gram461_left.bind (run row12112Orientation.signs 1 0x8652) = box12112_13_gram462_run0 :=
  box12112_13_gram462_run0_eq

private def box12112_13_gram462_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram462_run0 0 0 2 3 (47749254982126) false).map Grid.toRows)
private def box12112_13_gram462_left : Option (Grid 12) := box12112_13_gram462_leftRows.map Grid.ofRows
private theorem box12112_13_gram462_left_eq : splitChild? row12112Orientation.signs box12112_13_gram462_run0 0 0 2 3 (47749254982126) false = box12112_13_gram462_left := by decide +kernel

private def box12112_13_gram462_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram462_run0 0 0 2 3 (47749254982126) true).map Grid.toRows)
private def box12112_13_gram462_right : Option (Grid 12) := box12112_13_gram462_rightRows.map Grid.ofRows
private theorem box12112_13_gram462_right_eq : splitChild? row12112Orientation.signs box12112_13_gram462_run0 0 0 2 3 (47749254982126) true = box12112_13_gram462_right := by decide +kernel

private def box12112_13_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram462_left.bind (run row12112Orientation.signs 3 0xb26372832130))).map Grid.toRows)
private def box12112_13_gram463_run0 : Option (Grid 12) := box12112_13_gram463_run0Rows.map Grid.ofRows
private theorem box12112_13_gram463_run0_eq : (box12112_13_gram462_left.bind (run row12112Orientation.signs 3 0xb26372832130)) = box12112_13_gram463_run0 := by decide +kernel

private theorem box12112_13_gram463_run : box12112_13_gram462_left.bind (run row12112Orientation.signs 3 0xb26372832130) = box12112_13_gram463_run0 :=
  box12112_13_gram463_run0_eq

private def box12112_13_gram463_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram463_run0 0 0 3 6 (86575239000243) false).map Grid.toRows)
private def box12112_13_gram463_left : Option (Grid 12) := box12112_13_gram463_leftRows.map Grid.ofRows
private theorem box12112_13_gram463_left_eq : splitChild? row12112Orientation.signs box12112_13_gram463_run0 0 0 3 6 (86575239000243) false = box12112_13_gram463_left := by decide +kernel

private def box12112_13_gram463_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram463_run0 0 0 3 6 (86575239000243) true).map Grid.toRows)
private def box12112_13_gram463_right : Option (Grid 12) := box12112_13_gram463_rightRows.map Grid.ofRows
private theorem box12112_13_gram463_right_eq : splitChild? row12112Orientation.signs box12112_13_gram463_run0 0 0 3 6 (86575239000243) true = box12112_13_gram463_right := by decide +kernel

private def box12112_13_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram463_left.bind (run row12112Orientation.signs 12 0xb387b873b362b1737563b263b3877683b873b36265326132))).map Grid.toRows)
private def box12112_13_gram464_run0 : Option (Grid 12) := box12112_13_gram464_run0Rows.map Grid.ofRows
private theorem box12112_13_gram464_run0_eq : (box12112_13_gram463_left.bind (run row12112Orientation.signs 12 0xb387b873b362b1737563b263b3877683b873b36265326132)) = box12112_13_gram464_run0 := by decide +kernel

private theorem box12112_13_gram464_run : box12112_13_gram463_left.bind (run row12112Orientation.signs 12 0xb387b873b362b1737563b263b3877683b873b36265326132) = box12112_13_gram464_run0 :=
  box12112_13_gram464_run0_eq

private def box12112_13_gram464_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram464_run0 0 0 2 8 (-183152831718296) false).map Grid.toRows)
private def box12112_13_gram464_left : Option (Grid 12) := box12112_13_gram464_leftRows.map Grid.ofRows
private theorem box12112_13_gram464_left_eq : splitChild? row12112Orientation.signs box12112_13_gram464_run0 0 0 2 8 (-183152831718296) false = box12112_13_gram464_left := by decide +kernel

private def box12112_13_gram464_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram464_run0 0 0 2 8 (-183152831718296) true).map Grid.toRows)
private def box12112_13_gram464_right : Option (Grid 12) := box12112_13_gram464_rightRows.map Grid.ofRows
private theorem box12112_13_gram464_right_eq : splitChild? row12112Orientation.signs box12112_13_gram464_run0 0 0 2 8 (-183152831718296) true = box12112_13_gram464_right := by decide +kernel

private def box12112_13_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram464_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_13_gram465_run0 : Option (Grid 12) := box12112_13_gram465_run0Rows.map Grid.ofRows
private theorem box12112_13_gram465_run0_eq : (box12112_13_gram464_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_13_gram465_run0 := by decide +kernel

private theorem box12112_13_gram465_run : box12112_13_gram464_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_13_gram465_run0 :=
  box12112_13_gram465_run0_eq

def box12112_13_gram465 : Tree 12 := .close 1 0x8120
private theorem box12112_13_gram465_checked : box12112_13_gram465.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram464_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram465_run (by decide +kernel)

private def box12112_13_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram464_right.bind (run row12112Orientation.signs 32 0xa8b5516351b2b132b563b263b372b3627285b8737563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b3627285b263b372b36275327285b263b372b36275327285b263))).map Grid.toRows)
private def box12112_13_gram466_run0 : Option (Grid 12) := box12112_13_gram466_run0Rows.map Grid.ofRows
private theorem box12112_13_gram466_run0_eq : (box12112_13_gram464_right.bind (run row12112Orientation.signs 32 0xa8b5516351b2b132b563b263b372b3627285b8737563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b3627285b263b372b36275327285b263b372b36275327285b263)) = box12112_13_gram466_run0 := by decide +kernel

private def box12112_13_gram466_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram466_run0.bind (run row12112Orientation.signs 19 0xa8b5516351b2b132b563b263b372b3627285b8737563b26376b2b372b36272857563b26376b2))).map Grid.toRows)
private def box12112_13_gram466_run32 : Option (Grid 12) := box12112_13_gram466_run32Rows.map Grid.ofRows
private theorem box12112_13_gram466_run32_eq : (box12112_13_gram466_run0.bind (run row12112Orientation.signs 19 0xa8b5516351b2b132b563b263b372b3627285b8737563b26376b2b372b36272857563b26376b2)) = box12112_13_gram466_run32 := by decide +kernel

private theorem box12112_13_gram466_run : box12112_13_gram464_right.bind (run row12112Orientation.signs 51 0xa8b5516351b2b132b563b263b372b3627285b8737563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b3627285b263b372b36275327285b263b372b36275327285b263) = box12112_13_gram466_run32 :=
  run_from_eq row12112Orientation.signs 32 19 0xa8b5516351b2b132b563b263b372b3627285b8737563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b3627285b263b372b36275327285b263b372b36275327285b263 box12112_13_gram466_run0_eq (box12112_13_gram466_run32_eq)

private def box12112_13_gram466_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram466_run32 0 0 2 3 (34177183659594) false).map Grid.toRows)
private def box12112_13_gram466_left : Option (Grid 12) := box12112_13_gram466_leftRows.map Grid.ofRows
private theorem box12112_13_gram466_left_eq : splitChild? row12112Orientation.signs box12112_13_gram466_run32 0 0 2 3 (34177183659594) false = box12112_13_gram466_left := by decide +kernel

private def box12112_13_gram466_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram466_run32 0 0 2 3 (34177183659594) true).map Grid.toRows)
private def box12112_13_gram466_right : Option (Grid 12) := box12112_13_gram466_rightRows.map Grid.ofRows
private theorem box12112_13_gram466_right_eq : splitChild? row12112Orientation.signs box12112_13_gram466_run32 0 0 2 3 (34177183659594) true = box12112_13_gram466_right := by decide +kernel

private def box12112_13_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram466_left.bind (run row12112Orientation.signs 32 0x51baa165a6b3b583b873b372a352a6326532b132a1325132a3b853b8a2b8a3b6a8b5a2857285b583b873b563756376b2b372b36272b3b263b372b362653261322130))).map Grid.toRows)
private def box12112_13_gram467_run0 : Option (Grid 12) := box12112_13_gram467_run0Rows.map Grid.ofRows
private theorem box12112_13_gram467_run0_eq : (box12112_13_gram466_left.bind (run row12112Orientation.signs 32 0x51baa165a6b3b583b873b372a352a6326532b132a1325132a3b853b8a2b8a3b6a8b5a2857285b583b873b563756376b2b372b36272b3b263b372b362653261322130)) = box12112_13_gram467_run0 := by decide +kernel

private def box12112_13_gram467_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram467_run0.bind (run row12112Orientation.signs 1 0x51ba))).map Grid.toRows)
private def box12112_13_gram467_run32 : Option (Grid 12) := box12112_13_gram467_run32Rows.map Grid.ofRows
private theorem box12112_13_gram467_run32_eq : (box12112_13_gram467_run0.bind (run row12112Orientation.signs 1 0x51ba)) = box12112_13_gram467_run32 := by decide +kernel

private theorem box12112_13_gram467_run : box12112_13_gram466_left.bind (run row12112Orientation.signs 33 0x51baa165a6b3b583b873b372a352a6326532b132a1325132a3b853b8a2b8a3b6a8b5a2857285b583b873b563756376b2b372b36272b3b263b372b362653261322130) = box12112_13_gram467_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x51baa165a6b3b583b873b372a352a6326532b132a1325132a3b853b8a2b8a3b6a8b5a2857285b583b873b563756376b2b372b36272b3b263b372b362653261322130 box12112_13_gram467_run0_eq (box12112_13_gram467_run32_eq)

def box12112_13_gram467 : Tree 12 := .close 33 0x51baa165a6b3b583b873b372a352a6326532b132a1325132a3b853b8a2b8a3b6a8b5a2857285b583b873b563756376b2b372b36272b3b263b372b362653261322130
private theorem box12112_13_gram467_checked : box12112_13_gram467.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram466_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram467_run (by decide +kernel)

private def box12112_13_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram466_right.bind (run row12112Orientation.signs 26 0x51bab1a5a152a2b1b1a5a194b563b263b3729172b13272857563b26376b2b372a172a28572837183b26381526532813251322130))).map Grid.toRows)
private def box12112_13_gram468_run0 : Option (Grid 12) := box12112_13_gram468_run0Rows.map Grid.ofRows
private theorem box12112_13_gram468_run0_eq : (box12112_13_gram466_right.bind (run row12112Orientation.signs 26 0x51bab1a5a152a2b1b1a5a194b563b263b3729172b13272857563b26376b2b372a172a28572837183b26381526532813251322130)) = box12112_13_gram468_run0 := by decide +kernel

private theorem box12112_13_gram468_run : box12112_13_gram466_right.bind (run row12112Orientation.signs 26 0x51bab1a5a152a2b1b1a5a194b563b263b3729172b13272857563b26376b2b372a172a28572837183b26381526532813251322130) = box12112_13_gram468_run0 :=
  box12112_13_gram468_run0_eq

def box12112_13_gram468 : Tree 12 := .close 26 0x51bab1a5a152a2b1b1a5a194b563b263b3729172b13272857563b26376b2b372a172a28572837183b26381526532813251322130
private theorem box12112_13_gram468_checked : box12112_13_gram468.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram466_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram468_run (by decide +kernel)

def box12112_13_gram466 : Tree 12 := .split 51 0xa8b5516351b2b132b563b263b372b3627285b8737563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b3627285b263b372b36275327285b263b372b36275327285b263 2 3 (34177183659594) box12112_13_gram467 box12112_13_gram468
private theorem box12112_13_gram466_checked : box12112_13_gram466.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram464_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram466_run box12112_13_gram466_left_eq box12112_13_gram466_right_eq box12112_13_gram467_checked box12112_13_gram468_checked

def box12112_13_gram464 : Tree 12 := .split 12 0xb387b873b362b1737563b263b3877683b873b36265326132 2 8 (-183152831718296) box12112_13_gram465 box12112_13_gram466
private theorem box12112_13_gram464_checked : box12112_13_gram464.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram463_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram464_run box12112_13_gram464_left_eq box12112_13_gram464_right_eq box12112_13_gram465_checked box12112_13_gram466_checked

private def box12112_13_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram463_right.bind (run row12112Orientation.signs 26 0xa7b853b8b38776b3b873b563b263b362b387a285b873b263b3626532b387b873b263b362b387b873b263b362b387b873b263b362))).map Grid.toRows)
private def box12112_13_gram469_run0 : Option (Grid 12) := box12112_13_gram469_run0Rows.map Grid.ofRows
private theorem box12112_13_gram469_run0_eq : (box12112_13_gram463_right.bind (run row12112Orientation.signs 26 0xa7b853b8b38776b3b873b563b263b362b387a285b873b263b3626532b387b873b263b362b387b873b263b362b387b873b263b362)) = box12112_13_gram469_run0 := by decide +kernel

private theorem box12112_13_gram469_run : box12112_13_gram463_right.bind (run row12112Orientation.signs 26 0xa7b853b8b38776b3b873b563b263b362b387a285b873b263b3626532b387b873b263b362b387b873b263b362b387b873b263b362) = box12112_13_gram469_run0 :=
  box12112_13_gram469_run0_eq

private def box12112_13_gram469_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram469_run0 0 0 2 8 (-183152831718296) false).map Grid.toRows)
private def box12112_13_gram469_left : Option (Grid 12) := box12112_13_gram469_leftRows.map Grid.ofRows
private theorem box12112_13_gram469_left_eq : splitChild? row12112Orientation.signs box12112_13_gram469_run0 0 0 2 8 (-183152831718296) false = box12112_13_gram469_left := by decide +kernel

private def box12112_13_gram469_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram469_run0 0 0 2 8 (-183152831718296) true).map Grid.toRows)
private def box12112_13_gram469_right : Option (Grid 12) := box12112_13_gram469_rightRows.map Grid.ofRows
private theorem box12112_13_gram469_right_eq : splitChild? row12112Orientation.signs box12112_13_gram469_run0 0 0 2 8 (-183152831718296) true = box12112_13_gram469_right := by decide +kernel

private def box12112_13_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram469_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_13_gram470_run0 : Option (Grid 12) := box12112_13_gram470_run0Rows.map Grid.ofRows
private theorem box12112_13_gram470_run0_eq : (box12112_13_gram469_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_13_gram470_run0 := by decide +kernel

private theorem box12112_13_gram470_run : box12112_13_gram469_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_13_gram470_run0 :=
  box12112_13_gram470_run0_eq

def box12112_13_gram470 : Tree 12 := .close 1 0x8120
private theorem box12112_13_gram470_checked : box12112_13_gram470.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram469_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram470_run (by decide +kernel)

private def box12112_13_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram469_right.bind (run row12112Orientation.signs 32 0x5321213051ba32b6a194b563516351b2b3729172b3626532b132a1327132613292712130a3b853b8a2b832b6a8b5a3b5728572b3b583b873b5637563b263a253b372b362a3b853b8a3b7a8b5728576b3b873b5637563b263b3626532))).map Grid.toRows)
private def box12112_13_gram471_run0 : Option (Grid 12) := box12112_13_gram471_run0Rows.map Grid.ofRows
private theorem box12112_13_gram471_run0_eq : (box12112_13_gram469_right.bind (run row12112Orientation.signs 32 0x5321213051ba32b6a194b563516351b2b3729172b3626532b132a1327132613292712130a3b853b8a2b832b6a8b5a3b5728572b3b583b873b5637563b263a253b372b362a3b853b8a3b7a8b5728576b3b873b5637563b263b3626532)) = box12112_13_gram471_run0 := by decide +kernel

private def box12112_13_gram471_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram471_run0.bind (run row12112Orientation.signs 14 0x5321213051ba32b6a194b563516351b2b3729172b3626532b132a132))).map Grid.toRows)
private def box12112_13_gram471_run32 : Option (Grid 12) := box12112_13_gram471_run32Rows.map Grid.ofRows
private theorem box12112_13_gram471_run32_eq : (box12112_13_gram471_run0.bind (run row12112Orientation.signs 14 0x5321213051ba32b6a194b563516351b2b3729172b3626532b132a132)) = box12112_13_gram471_run32 := by decide +kernel

private theorem box12112_13_gram471_run : box12112_13_gram469_right.bind (run row12112Orientation.signs 46 0x5321213051ba32b6a194b563516351b2b3729172b3626532b132a1327132613292712130a3b853b8a2b832b6a8b5a3b5728572b3b583b873b5637563b263a253b372b362a3b853b8a3b7a8b5728576b3b873b5637563b263b3626532) = box12112_13_gram471_run32 :=
  run_from_eq row12112Orientation.signs 32 14 0x5321213051ba32b6a194b563516351b2b3729172b3626532b132a1327132613292712130a3b853b8a2b832b6a8b5a3b5728572b3b583b873b5637563b263a253b372b362a3b853b8a3b7a8b5728576b3b873b5637563b263b3626532 box12112_13_gram471_run0_eq (box12112_13_gram471_run32_eq)

def box12112_13_gram471 : Tree 12 := .close 46 0x5321213051ba32b6a194b563516351b2b3729172b3626532b132a1327132613292712130a3b853b8a2b832b6a8b5a3b5728572b3b583b873b5637563b263a253b372b362a3b853b8a3b7a8b5728576b3b873b5637563b263b3626532
private theorem box12112_13_gram471_checked : box12112_13_gram471.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram469_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram471_run (by decide +kernel)

def box12112_13_gram469 : Tree 12 := .split 26 0xa7b853b8b38776b3b873b563b263b362b387a285b873b263b3626532b387b873b263b362b387b873b263b362b387b873b263b362 2 8 (-183152831718296) box12112_13_gram470 box12112_13_gram471
private theorem box12112_13_gram469_checked : box12112_13_gram469.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram463_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram469_run box12112_13_gram469_left_eq box12112_13_gram469_right_eq box12112_13_gram470_checked box12112_13_gram471_checked

def box12112_13_gram463 : Tree 12 := .split 3 0xb26372832130 3 6 (86575239000243) box12112_13_gram464 box12112_13_gram469
private theorem box12112_13_gram463_checked : box12112_13_gram463.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram462_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram463_run box12112_13_gram463_left_eq box12112_13_gram463_right_eq box12112_13_gram464_checked box12112_13_gram469_checked

private def box12112_13_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram462_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_13_gram472_run0 : Option (Grid 12) := box12112_13_gram472_run0Rows.map Grid.ofRows
private theorem box12112_13_gram472_run0_eq : (box12112_13_gram462_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_13_gram472_run0 := by decide +kernel

private theorem box12112_13_gram472_run : box12112_13_gram462_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_13_gram472_run0 :=
  box12112_13_gram472_run0_eq

def box12112_13_gram472 : Tree 12 := .close 1 0x8032
private theorem box12112_13_gram472_checked : box12112_13_gram472.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram462_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram472_run (by decide +kernel)

def box12112_13_gram462 : Tree 12 := .split 1 0x8652 2 3 (47749254982126) box12112_13_gram463 box12112_13_gram472
theorem box12112_13_gram462_checked : box12112_13_gram462.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram461_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram462_run box12112_13_gram462_left_eq box12112_13_gram462_right_eq box12112_13_gram463_checked box12112_13_gram472_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
