module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.Bounds

/-! # Gram checks for row 12112 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_23_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram449_left.bind (run row12112Orientation.signs 3 0x865265322130))).map Grid.toRows)
private def box12112_23_gram450_run0 : Option (Grid 12) := box12112_23_gram450_run0Rows.map Grid.ofRows
private theorem box12112_23_gram450_run0_eq : (box12112_23_gram449_left.bind (run row12112Orientation.signs 3 0x865265322130)) = box12112_23_gram450_run0 := by decide +kernel

private theorem box12112_23_gram450_run : box12112_23_gram449_left.bind (run row12112Orientation.signs 3 0x865265322130) = box12112_23_gram450_run0 :=
  box12112_23_gram450_run0_eq

private def box12112_23_gram450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram450_run0 0 0 3 6 (-4830060132401) false).map Grid.toRows)
private def box12112_23_gram450_left : Option (Grid 12) := box12112_23_gram450_leftRows.map Grid.ofRows
private theorem box12112_23_gram450_left_eq : splitChild? row12112Orientation.signs box12112_23_gram450_run0 0 0 3 6 (-4830060132401) false = box12112_23_gram450_left := by decide +kernel

private def box12112_23_gram450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram450_run0 0 0 3 6 (-4830060132401) true).map Grid.toRows)
private def box12112_23_gram450_right : Option (Grid 12) := box12112_23_gram450_rightRows.map Grid.ofRows
private theorem box12112_23_gram450_right_eq : splitChild? row12112Orientation.signs box12112_23_gram450_run0 0 0 3 6 (-4830060132401) true = box12112_23_gram450_right := by decide +kernel

private def box12112_23_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram450_left.bind (run row12112Orientation.signs 2 0x72636132))).map Grid.toRows)
private def box12112_23_gram451_run0 : Option (Grid 12) := box12112_23_gram451_run0Rows.map Grid.ofRows
private theorem box12112_23_gram451_run0_eq : (box12112_23_gram450_left.bind (run row12112Orientation.signs 2 0x72636132)) = box12112_23_gram451_run0 := by decide +kernel

private theorem box12112_23_gram451_run : box12112_23_gram450_left.bind (run row12112Orientation.signs 2 0x72636132) = box12112_23_gram451_run0 :=
  box12112_23_gram451_run0_eq

private def box12112_23_gram451_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram451_run0 0 0 2 8 (-94359057447180) false).map Grid.toRows)
private def box12112_23_gram451_left : Option (Grid 12) := box12112_23_gram451_leftRows.map Grid.ofRows
private theorem box12112_23_gram451_left_eq : splitChild? row12112Orientation.signs box12112_23_gram451_run0 0 0 2 8 (-94359057447180) false = box12112_23_gram451_left := by decide +kernel

private def box12112_23_gram451_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram451_run0 0 0 2 8 (-94359057447180) true).map Grid.toRows)
private def box12112_23_gram451_right : Option (Grid 12) := box12112_23_gram451_rightRows.map Grid.ofRows
private theorem box12112_23_gram451_right_eq : splitChild? row12112Orientation.signs box12112_23_gram451_run0 0 0 2 8 (-94359057447180) true = box12112_23_gram451_right := by decide +kernel

private def box12112_23_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram451_left.bind (run row12112Orientation.signs 16 0xb173b263b372b263b372b263b372b263b37251838132b2767683728381638632))).map Grid.toRows)
private def box12112_23_gram452_run0 : Option (Grid 12) := box12112_23_gram452_run0Rows.map Grid.ofRows
private theorem box12112_23_gram452_run0_eq : (box12112_23_gram451_left.bind (run row12112Orientation.signs 16 0xb173b263b372b263b372b263b372b263b37251838132b2767683728381638632)) = box12112_23_gram452_run0 := by decide +kernel

private theorem box12112_23_gram452_run : box12112_23_gram451_left.bind (run row12112Orientation.signs 16 0xb173b263b372b263b372b263b372b263b37251838132b2767683728381638632) = box12112_23_gram452_run0 :=
  box12112_23_gram452_run0_eq

private def box12112_23_gram452_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram452_run0 0 0 2 3 (42023451933611) false).map Grid.toRows)
private def box12112_23_gram452_left : Option (Grid 12) := box12112_23_gram452_leftRows.map Grid.ofRows
private theorem box12112_23_gram452_left_eq : splitChild? row12112Orientation.signs box12112_23_gram452_run0 0 0 2 3 (42023451933611) false = box12112_23_gram452_left := by decide +kernel

private def box12112_23_gram452_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram452_run0 0 0 2 3 (42023451933611) true).map Grid.toRows)
private def box12112_23_gram452_right : Option (Grid 12) := box12112_23_gram452_rightRows.map Grid.ofRows
private theorem box12112_23_gram452_right_eq : splitChild? row12112Orientation.signs box12112_23_gram452_run0 0 0 2 3 (42023451933611) true = box12112_23_gram452_right := by decide +kernel

private def box12112_23_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram452_left.bind (run row12112Orientation.signs 32 0x51baa1b8a186a8b5b1a4b873b563a653a182b832b532b432b1324251a3414310b38754969586a186a8b5a265b873b273b563b263a653b832653251324031b3875386b873b863b263516365324381b38753867283b873b863b37286326532813261322130))).map Grid.toRows)
private def box12112_23_gram453_run0 : Option (Grid 12) := box12112_23_gram453_run0Rows.map Grid.ofRows
private theorem box12112_23_gram453_run0_eq : (box12112_23_gram452_left.bind (run row12112Orientation.signs 32 0x51baa1b8a186a8b5b1a4b873b563a653a182b832b532b432b1324251a3414310b38754969586a186a8b5a265b873b273b563b263a653b832653251324031b3875386b873b863b263516365324381b38753867283b873b863b37286326532813261322130)) = box12112_23_gram453_run0 := by decide +kernel

private def box12112_23_gram453_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram453_run0.bind (run row12112Orientation.signs 18 0x51baa1b8a186a8b5b1a4b873b563a653a182b832b532b432b1324251a3414310b3875496))).map Grid.toRows)
private def box12112_23_gram453_run32 : Option (Grid 12) := box12112_23_gram453_run32Rows.map Grid.ofRows
private theorem box12112_23_gram453_run32_eq : (box12112_23_gram453_run0.bind (run row12112Orientation.signs 18 0x51baa1b8a186a8b5b1a4b873b563a653a182b832b532b432b1324251a3414310b3875496)) = box12112_23_gram453_run32 := by decide +kernel

private theorem box12112_23_gram453_run : box12112_23_gram452_left.bind (run row12112Orientation.signs 50 0x51baa1b8a186a8b5b1a4b873b563a653a182b832b532b432b1324251a3414310b38754969586a186a8b5a265b873b273b563b263a653b832653251324031b3875386b873b863b263516365324381b38753867283b873b863b37286326532813261322130) = box12112_23_gram453_run32 :=
  run_from_eq row12112Orientation.signs 32 18 0x51baa1b8a186a8b5b1a4b873b563a653a182b832b532b432b1324251a3414310b38754969586a186a8b5a265b873b273b563b263a653b832653251324031b3875386b873b863b263516365324381b38753867283b873b863b37286326532813261322130 box12112_23_gram453_run0_eq (box12112_23_gram453_run32_eq)

def box12112_23_gram453 : Tree 12 := .close 50 0x51baa1b8a186a8b5b1a4b873b563a653a182b832b532b432b1324251a3414310b38754969586a186a8b5a265b873b273b563b263a653b832653251324031b3875386b873b863b263516365324381b38753867283b873b863b37286326532813261322130
private theorem box12112_23_gram453_checked : box12112_23_gram453.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram452_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram453_run (by decide +kernel)

private def box12112_23_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram452_right.bind (run row12112Orientation.signs 32 0xb38776b3b873b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b372b832b263b372b263b372728353822130))).map Grid.toRows)
private def box12112_23_gram454_run0 : Option (Grid 12) := box12112_23_gram454_run0Rows.map Grid.ofRows
private theorem box12112_23_gram454_run0_eq : (box12112_23_gram452_right.bind (run row12112Orientation.signs 32 0xb38776b3b873b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b372b832b263b372b263b372728353822130)) = box12112_23_gram454_run0 := by decide +kernel

private def box12112_23_gram454_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram454_run0.bind (run row12112Orientation.signs 12 0xb38776b3b873b832b387b873b263b832b387b873b263b832))).map Grid.toRows)
private def box12112_23_gram454_run32 : Option (Grid 12) := box12112_23_gram454_run32Rows.map Grid.ofRows
private theorem box12112_23_gram454_run32_eq : (box12112_23_gram454_run0.bind (run row12112Orientation.signs 12 0xb38776b3b873b832b387b873b263b832b387b873b263b832)) = box12112_23_gram454_run32 := by decide +kernel

private theorem box12112_23_gram454_run : box12112_23_gram452_right.bind (run row12112Orientation.signs 44 0xb38776b3b873b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b372b832b263b372b263b372728353822130) = box12112_23_gram454_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0xb38776b3b873b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b372b832b263b372b263b372728353822130 box12112_23_gram454_run0_eq (box12112_23_gram454_run32_eq)

private def box12112_23_gram454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram454_run32 0 0 3 6 (-16666236474296) false).map Grid.toRows)
private def box12112_23_gram454_left : Option (Grid 12) := box12112_23_gram454_leftRows.map Grid.ofRows
private theorem box12112_23_gram454_left_eq : splitChild? row12112Orientation.signs box12112_23_gram454_run32 0 0 3 6 (-16666236474296) false = box12112_23_gram454_left := by decide +kernel

private def box12112_23_gram454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram454_run32 0 0 3 6 (-16666236474296) true).map Grid.toRows)
private def box12112_23_gram454_right : Option (Grid 12) := box12112_23_gram454_rightRows.map Grid.ofRows
private theorem box12112_23_gram454_right_eq : splitChild? row12112Orientation.signs box12112_23_gram454_run32 0 0 3 6 (-16666236474296) true = box12112_23_gram454_right := by decide +kernel

private def box12112_23_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram454_left.bind (run row12112Orientation.signs 32 0xb387a8b5a285a265b8738673b563b263b8326532b3875386a8b576b3b8738673b563b263b8326532b387538676b3b8738673b263b8326532b387538676b3b8738673b263b8326532b387538676b3b8738673b263b8326532b387538676b3b8738673b263b8326532b387538676b3b8738673b263b8326532b387538676b3b8738673b38776b3b873b263b8326532b3875386b8738673b263b8326532b387538676b3b873b263b83265326132))).map Grid.toRows)
private def box12112_23_gram455_run0 : Option (Grid 12) := box12112_23_gram455_run0Rows.map Grid.ofRows
private theorem box12112_23_gram455_run0_eq : (box12112_23_gram454_left.bind (run row12112Orientation.signs 32 0xb387a8b5a285a265b8738673b563b263b8326532b3875386a8b576b3b8738673b563b263b8326532b387538676b3b8738673b263b8326532b387538676b3b8738673b263b8326532b387538676b3b8738673b263b8326532b387538676b3b8738673b263b8326532b387538676b3b8738673b263b8326532b387538676b3b8738673b38776b3b873b263b8326532b3875386b8738673b263b8326532b387538676b3b873b263b83265326132)) = box12112_23_gram455_run0 := by decide +kernel

private def box12112_23_gram455_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram455_run0.bind (run row12112Orientation.signs 32 0xb387a8b5a285a265b8738673b563b263b8326532b3875386a8b576b3b8738673b563b263b8326532b387538676b3b8738673b263b8326532b387538676b3b8738673b263b8326532b387538676b3b8738673b263b8326532b387538676b3b8738673b263b8326532b3875386))).map Grid.toRows)
private def box12112_23_gram455_run32 : Option (Grid 12) := box12112_23_gram455_run32Rows.map Grid.ofRows
private theorem box12112_23_gram455_run32_eq : (box12112_23_gram455_run0.bind (run row12112Orientation.signs 32 0xb387a8b5a285a265b8738673b563b263b8326532b3875386a8b576b3b8738673b563b263b8326532b387538676b3b8738673b263b8326532b387538676b3b8738673b263b8326532b387538676b3b8738673b263b8326532b387538676b3b8738673b263b8326532b3875386)) = box12112_23_gram455_run32 := by decide +kernel

private def box12112_23_gram455_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram455_run32.bind (run row12112Orientation.signs 22 0xb387a8b5a285a265b8738673b563b263b8326532b3875386a8b576b3b8738673b563b263b8326532b3875386))).map Grid.toRows)
private def box12112_23_gram455_run64 : Option (Grid 12) := box12112_23_gram455_run64Rows.map Grid.ofRows
private theorem box12112_23_gram455_run64_eq : (box12112_23_gram455_run32.bind (run row12112Orientation.signs 22 0xb387a8b5a285a265b8738673b563b263b8326532b3875386a8b576b3b8738673b563b263b8326532b3875386)) = box12112_23_gram455_run64 := by decide +kernel

private theorem box12112_23_gram455_run : box12112_23_gram454_left.bind (run row12112Orientation.signs 86 0xb387a8b5a285a265b8738673b563b263b8326532b3875386a8b576b3b8738673b563b263b8326532b387538676b3b8738673b263b8326532b387538676b3b8738673b263b8326532b387538676b3b8738673b263b8326532b387538676b3b8738673b263b8326532b387538676b3b8738673b263b8326532b387538676b3b8738673b38776b3b873b263b8326532b3875386b8738673b263b8326532b387538676b3b873b263b83265326132) = box12112_23_gram455_run64 :=
  run_from_eq row12112Orientation.signs 32 54 0xb387a8b5a285a265b8738673b563b263b8326532b3875386a8b576b3b8738673b563b263b8326532b387538676b3b8738673b263b8326532b387538676b3b8738673b263b8326532b387538676b3b8738673b263b8326532b387538676b3b8738673b263b8326532b387538676b3b8738673b263b8326532b387538676b3b8738673b38776b3b873b263b8326532b3875386b8738673b263b8326532b387538676b3b873b263b83265326132 box12112_23_gram455_run0_eq (run_from_eq row12112Orientation.signs 32 22 0xb387a8b5a285a265b8738673b563b263b8326532b3875386a8b576b3b8738673b563b263b8326532b387538676b3b8738673b263b8326532b387538676b3b8738673b263b8326532b387538676b3b8738673b263b8326532b387538676b3b8738673b263b8326532b3875386 box12112_23_gram455_run32_eq (box12112_23_gram455_run64_eq))

private def box12112_23_gram455_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram455_run64 0 0 2 8 (-105745263104633) false).map Grid.toRows)
private def box12112_23_gram455_left : Option (Grid 12) := box12112_23_gram455_leftRows.map Grid.ofRows
private theorem box12112_23_gram455_left_eq : splitChild? row12112Orientation.signs box12112_23_gram455_run64 0 0 2 8 (-105745263104633) false = box12112_23_gram455_left := by decide +kernel

private def box12112_23_gram455_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram455_run64 0 0 2 8 (-105745263104633) true).map Grid.toRows)
private def box12112_23_gram455_right : Option (Grid 12) := box12112_23_gram455_rightRows.map Grid.ofRows
private theorem box12112_23_gram455_right_eq : splitChild? row12112Orientation.signs box12112_23_gram455_run64 0 0 2 8 (-105745263104633) true = box12112_23_gram455_right := by decide +kernel

private theorem box12112_23_gram456_run : box12112_23_gram455_left.bind (run row12112Orientation.signs 0 0x0) = box12112_23_gram455_left :=
  run_from_zero row12112Orientation.signs 0 box12112_23_gram455_left

private def box12112_23_gram456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram455_left 0 0 2 3 (50014266149186) false).map Grid.toRows)
private def box12112_23_gram456_left : Option (Grid 12) := box12112_23_gram456_leftRows.map Grid.ofRows
private theorem box12112_23_gram456_left_eq : splitChild? row12112Orientation.signs box12112_23_gram455_left 0 0 2 3 (50014266149186) false = box12112_23_gram456_left := by decide +kernel

private def box12112_23_gram456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram455_left 0 0 2 3 (50014266149186) true).map Grid.toRows)
private def box12112_23_gram456_right : Option (Grid 12) := box12112_23_gram456_rightRows.map Grid.ofRows
private theorem box12112_23_gram456_right_eq : splitChild? row12112Orientation.signs box12112_23_gram455_left 0 0 2 3 (50014266149186) true = box12112_23_gram456_right := by decide +kernel

private def box12112_23_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram456_left.bind (run row12112Orientation.signs 9 0xb1a5b5635182a1526532b132813251322130))).map Grid.toRows)
private def box12112_23_gram457_run0 : Option (Grid 12) := box12112_23_gram457_run0Rows.map Grid.ofRows
private theorem box12112_23_gram457_run0_eq : (box12112_23_gram456_left.bind (run row12112Orientation.signs 9 0xb1a5b5635182a1526532b132813251322130)) = box12112_23_gram457_run0 := by decide +kernel

private theorem box12112_23_gram457_run : box12112_23_gram456_left.bind (run row12112Orientation.signs 9 0xb1a5b5635182a1526532b132813251322130) = box12112_23_gram457_run0 :=
  box12112_23_gram457_run0_eq

def box12112_23_gram457 : Tree 12 := .close 9 0xb1a5b5635182a1526532b132813251322130
private theorem box12112_23_gram457_checked : box12112_23_gram457.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram456_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram457_run (by decide +kernel)

private def box12112_23_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram456_right.bind (run row12112Orientation.signs 9 0xb1a5a19491825182a152b132813251322130))).map Grid.toRows)
private def box12112_23_gram458_run0 : Option (Grid 12) := box12112_23_gram458_run0Rows.map Grid.ofRows
private theorem box12112_23_gram458_run0_eq : (box12112_23_gram456_right.bind (run row12112Orientation.signs 9 0xb1a5a19491825182a152b132813251322130)) = box12112_23_gram458_run0 := by decide +kernel

private theorem box12112_23_gram458_run : box12112_23_gram456_right.bind (run row12112Orientation.signs 9 0xb1a5a19491825182a152b132813251322130) = box12112_23_gram458_run0 :=
  box12112_23_gram458_run0_eq

def box12112_23_gram458 : Tree 12 := .close 9 0xb1a5a19491825182a152b132813251322130
private theorem box12112_23_gram458_checked : box12112_23_gram458.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram456_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram458_run (by decide +kernel)

def box12112_23_gram456 : Tree 12 := .split 0 0x0 2 3 (50014266149186) box12112_23_gram457 box12112_23_gram458
private theorem box12112_23_gram456_checked : box12112_23_gram456.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram455_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram456_run box12112_23_gram456_left_eq box12112_23_gram456_right_eq box12112_23_gram457_checked box12112_23_gram458_checked

private def box12112_23_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram455_right.bind (run row12112Orientation.signs 18 0x325151baa1b85386a8b5b1a5b873b563816365825382a1825182b8328632b13281325132))).map Grid.toRows)
private def box12112_23_gram459_run0 : Option (Grid 12) := box12112_23_gram459_run0Rows.map Grid.ofRows
private theorem box12112_23_gram459_run0_eq : (box12112_23_gram455_right.bind (run row12112Orientation.signs 18 0x325151baa1b85386a8b5b1a5b873b563816365825382a1825182b8328632b13281325132)) = box12112_23_gram459_run0 := by decide +kernel

private theorem box12112_23_gram459_run : box12112_23_gram455_right.bind (run row12112Orientation.signs 18 0x325151baa1b85386a8b5b1a5b873b563816365825382a1825182b8328632b13281325132) = box12112_23_gram459_run0 :=
  box12112_23_gram459_run0_eq

def box12112_23_gram459 : Tree 12 := .close 18 0x325151baa1b85386a8b5b1a5b873b563816365825382a1825182b8328632b13281325132
private theorem box12112_23_gram459_checked : box12112_23_gram459.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram455_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram459_run (by decide +kernel)

def box12112_23_gram455 : Tree 12 := .split 86 0xb387a8b5a285a265b8738673b563b263b8326532b3875386a8b576b3b8738673b563b263b8326532b387538676b3b8738673b263b8326532b387538676b3b8738673b263b8326532b387538676b3b8738673b263b8326532b387538676b3b8738673b263b8326532b387538676b3b8738673b263b8326532b387538676b3b8738673b38776b3b873b263b8326532b3875386b8738673b263b8326532b387538676b3b873b263b83265326132 2 8 (-105745263104633) box12112_23_gram456 box12112_23_gram459
private theorem box12112_23_gram455_checked : box12112_23_gram455.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram454_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram455_run box12112_23_gram455_left_eq box12112_23_gram455_right_eq box12112_23_gram456_checked box12112_23_gram459_checked

private def box12112_23_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram454_right.bind (run row12112Orientation.signs 22 0x325151ba5386b1a58673b563a1526532b1325132a2b8b3875386a8b576b3b8738673b863b563b26386326532))).map Grid.toRows)
private def box12112_23_gram460_run0 : Option (Grid 12) := box12112_23_gram460_run0Rows.map Grid.ofRows
private theorem box12112_23_gram460_run0_eq : (box12112_23_gram454_right.bind (run row12112Orientation.signs 22 0x325151ba5386b1a58673b563a1526532b1325132a2b8b3875386a8b576b3b8738673b863b563b26386326532)) = box12112_23_gram460_run0 := by decide +kernel

private theorem box12112_23_gram460_run : box12112_23_gram454_right.bind (run row12112Orientation.signs 22 0x325151ba5386b1a58673b563a1526532b1325132a2b8b3875386a8b576b3b8738673b863b563b26386326532) = box12112_23_gram460_run0 :=
  box12112_23_gram460_run0_eq

def box12112_23_gram460 : Tree 12 := .close 22 0x325151ba5386b1a58673b563a1526532b1325132a2b8b3875386a8b576b3b8738673b863b563b26386326532
private theorem box12112_23_gram460_checked : box12112_23_gram460.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram454_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram460_run (by decide +kernel)

def box12112_23_gram454 : Tree 12 := .split 44 0xb38776b3b873b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b372b832b263b372b263b372728353822130 3 6 (-16666236474296) box12112_23_gram455 box12112_23_gram460
private theorem box12112_23_gram454_checked : box12112_23_gram454.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram452_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram454_run box12112_23_gram454_left_eq box12112_23_gram454_right_eq box12112_23_gram455_checked box12112_23_gram460_checked

def box12112_23_gram452 : Tree 12 := .split 16 0xb173b263b372b263b372b263b372b263b37251838132b2767683728381638632 2 3 (42023451933611) box12112_23_gram453 box12112_23_gram454
private theorem box12112_23_gram452_checked : box12112_23_gram452.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram451_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram452_run box12112_23_gram452_left_eq box12112_23_gram452_right_eq box12112_23_gram453_checked box12112_23_gram454_checked

private def box12112_23_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram451_right.bind (run row12112Orientation.signs 20 0xb273b26363b7b38776837283b873b863863263b7b3877683b873b863863263b73286b37676838632))).map Grid.toRows)
private def box12112_23_gram461_run0 : Option (Grid 12) := box12112_23_gram461_run0Rows.map Grid.ofRows
private theorem box12112_23_gram461_run0_eq : (box12112_23_gram451_right.bind (run row12112Orientation.signs 20 0xb273b26363b7b38776837283b873b863863263b7b3877683b873b863863263b73286b37676838632)) = box12112_23_gram461_run0 := by decide +kernel

private theorem box12112_23_gram461_run : box12112_23_gram451_right.bind (run row12112Orientation.signs 20 0xb273b26363b7b38776837283b873b863863263b7b3877683b873b863863263b73286b37676838632) = box12112_23_gram461_run0 :=
  box12112_23_gram461_run0_eq

def box12112_23_gram461 : Tree 12 := .close 20 0xb273b26363b7b38776837283b873b863863263b7b3877683b873b863863263b73286b37676838632
private theorem box12112_23_gram461_checked : box12112_23_gram461.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram451_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram461_run (by decide +kernel)

def box12112_23_gram451 : Tree 12 := .split 2 0x72636132 2 8 (-94359057447180) box12112_23_gram452 box12112_23_gram461
private theorem box12112_23_gram451_checked : box12112_23_gram451.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram450_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram451_run box12112_23_gram451_left_eq box12112_23_gram451_right_eq box12112_23_gram452_checked box12112_23_gram461_checked

private def box12112_23_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram450_right.bind (run row12112Orientation.signs 32 0xa2b85386a8b5b873b563b2636532b3875386b8328632b38782b3b873b387b873b263516351b2b832b132b387b873b563b263b832b387b873b263b832b387b873b832b263b372b173b263b372b263b372728372637683b263865265326132))).map Grid.toRows)
private def box12112_23_gram462_run0 : Option (Grid 12) := box12112_23_gram462_run0Rows.map Grid.ofRows
private theorem box12112_23_gram462_run0_eq : (box12112_23_gram450_right.bind (run row12112Orientation.signs 32 0xa2b85386a8b5b873b563b2636532b3875386b8328632b38782b3b873b387b873b263516351b2b832b132b387b873b563b263b832b387b873b263b832b387b873b832b263b372b173b263b372b263b372728372637683b263865265326132)) = box12112_23_gram462_run0 := by decide +kernel

private def box12112_23_gram462_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram462_run0.bind (run row12112Orientation.signs 15 0xa2b85386a8b5b873b563b2636532b3875386b8328632b38782b3b873b387))).map Grid.toRows)
private def box12112_23_gram462_run32 : Option (Grid 12) := box12112_23_gram462_run32Rows.map Grid.ofRows
private theorem box12112_23_gram462_run32_eq : (box12112_23_gram462_run0.bind (run row12112Orientation.signs 15 0xa2b85386a8b5b873b563b2636532b3875386b8328632b38782b3b873b387)) = box12112_23_gram462_run32 := by decide +kernel

private theorem box12112_23_gram462_run : box12112_23_gram450_right.bind (run row12112Orientation.signs 47 0xa2b85386a8b5b873b563b2636532b3875386b8328632b38782b3b873b387b873b263516351b2b832b132b387b873b563b263b832b387b873b263b832b387b873b832b263b372b173b263b372b263b372728372637683b263865265326132) = box12112_23_gram462_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0xa2b85386a8b5b873b563b2636532b3875386b8328632b38782b3b873b387b873b263516351b2b832b132b387b873b563b263b832b387b873b263b832b387b873b832b263b372b173b263b372b263b372728372637683b263865265326132 box12112_23_gram462_run0_eq (box12112_23_gram462_run32_eq)

private def box12112_23_gram462_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram462_run32 0 0 2 3 (42023451933611) false).map Grid.toRows)
private def box12112_23_gram462_left : Option (Grid 12) := box12112_23_gram462_leftRows.map Grid.ofRows
private theorem box12112_23_gram462_left_eq : splitChild? row12112Orientation.signs box12112_23_gram462_run32 0 0 2 3 (42023451933611) false = box12112_23_gram462_left := by decide +kernel

private def box12112_23_gram462_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram462_run32 0 0 2 3 (42023451933611) true).map Grid.toRows)
private def box12112_23_gram462_right : Option (Grid 12) := box12112_23_gram462_rightRows.map Grid.ofRows
private theorem box12112_23_gram462_right_eq : splitChild? row12112Orientation.signs box12112_23_gram462_run32 0 0 2 3 (42023451933611) true = box12112_23_gram462_right := by decide +kernel

private def box12112_23_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram462_left.bind (run row12112Orientation.signs 5 0xb283b873b263b3826382))).map Grid.toRows)
private def box12112_23_gram463_run0 : Option (Grid 12) := box12112_23_gram463_run0Rows.map Grid.ofRows
private theorem box12112_23_gram463_run0_eq : (box12112_23_gram462_left.bind (run row12112Orientation.signs 5 0xb283b873b263b3826382)) = box12112_23_gram463_run0 := by decide +kernel

private theorem box12112_23_gram463_run : box12112_23_gram462_left.bind (run row12112Orientation.signs 5 0xb283b873b263b3826382) = box12112_23_gram463_run0 :=
  box12112_23_gram463_run0_eq

def box12112_23_gram463 : Tree 12 := .close 5 0xb283b873b263b3826382
private theorem box12112_23_gram463_checked : box12112_23_gram463.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram462_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram463_run (by decide +kernel)

private def box12112_23_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram462_right.bind (run row12112Orientation.signs 8 0x51bab1a5b563a1526532b13251322130))).map Grid.toRows)
private def box12112_23_gram464_run0 : Option (Grid 12) := box12112_23_gram464_run0Rows.map Grid.ofRows
private theorem box12112_23_gram464_run0_eq : (box12112_23_gram462_right.bind (run row12112Orientation.signs 8 0x51bab1a5b563a1526532b13251322130)) = box12112_23_gram464_run0 := by decide +kernel

private theorem box12112_23_gram464_run : box12112_23_gram462_right.bind (run row12112Orientation.signs 8 0x51bab1a5b563a1526532b13251322130) = box12112_23_gram464_run0 :=
  box12112_23_gram464_run0_eq

def box12112_23_gram464 : Tree 12 := .close 8 0x51bab1a5b563a1526532b13251322130
private theorem box12112_23_gram464_checked : box12112_23_gram464.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram462_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram464_run (by decide +kernel)

def box12112_23_gram462 : Tree 12 := .split 47 0xa2b85386a8b5b873b563b2636532b3875386b8328632b38782b3b873b387b873b263516351b2b832b132b387b873b563b263b832b387b873b263b832b387b873b832b263b372b173b263b372b263b372728372637683b263865265326132 2 3 (42023451933611) box12112_23_gram463 box12112_23_gram464
private theorem box12112_23_gram462_checked : box12112_23_gram462.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram450_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram462_run box12112_23_gram462_left_eq box12112_23_gram462_right_eq box12112_23_gram463_checked box12112_23_gram464_checked

def box12112_23_gram450 : Tree 12 := .split 3 0x865265322130 3 6 (-4830060132401) box12112_23_gram451 box12112_23_gram462
theorem box12112_23_gram450_checked : box12112_23_gram450.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram449_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram450_run box12112_23_gram450_left_eq box12112_23_gram450_right_eq box12112_23_gram451_checked box12112_23_gram462_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
