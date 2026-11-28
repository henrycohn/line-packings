module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.Bounds

/-! # Gram checks for row 12112 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_22_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram431_left.bind (run row12112Orientation.signs 3 0x865265322130))).map Grid.toRows)
private def box12112_22_gram432_run0 : Option (Grid 12) := box12112_22_gram432_run0Rows.map Grid.ofRows
private theorem box12112_22_gram432_run0_eq : (box12112_22_gram431_left.bind (run row12112Orientation.signs 3 0x865265322130)) = box12112_22_gram432_run0 := by decide +kernel

private theorem box12112_22_gram432_run : box12112_22_gram431_left.bind (run row12112Orientation.signs 3 0x865265322130) = box12112_22_gram432_run0 :=
  box12112_22_gram432_run0_eq

private def box12112_22_gram432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram432_run0 0 0 3 6 (-5278847594277) false).map Grid.toRows)
private def box12112_22_gram432_left : Option (Grid 12) := box12112_22_gram432_leftRows.map Grid.ofRows
private theorem box12112_22_gram432_left_eq : splitChild? row12112Orientation.signs box12112_22_gram432_run0 0 0 3 6 (-5278847594277) false = box12112_22_gram432_left := by decide +kernel

private def box12112_22_gram432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram432_run0 0 0 3 6 (-5278847594277) true).map Grid.toRows)
private def box12112_22_gram432_right : Option (Grid 12) := box12112_22_gram432_rightRows.map Grid.ofRows
private theorem box12112_22_gram432_right_eq : splitChild? row12112Orientation.signs box12112_22_gram432_run0 0 0 3 6 (-5278847594277) true = box12112_22_gram432_right := by decide +kernel

private def box12112_22_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram432_left.bind (run row12112Orientation.signs 2 0x72636132))).map Grid.toRows)
private def box12112_22_gram433_run0 : Option (Grid 12) := box12112_22_gram433_run0Rows.map Grid.ofRows
private theorem box12112_22_gram433_run0_eq : (box12112_22_gram432_left.bind (run row12112Orientation.signs 2 0x72636132)) = box12112_22_gram433_run0 := by decide +kernel

private theorem box12112_22_gram433_run : box12112_22_gram432_left.bind (run row12112Orientation.signs 2 0x72636132) = box12112_22_gram433_run0 :=
  box12112_22_gram433_run0_eq

private def box12112_22_gram433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram433_run0 0 0 2 8 (-93948630028777) false).map Grid.toRows)
private def box12112_22_gram433_left : Option (Grid 12) := box12112_22_gram433_leftRows.map Grid.ofRows
private theorem box12112_22_gram433_left_eq : splitChild? row12112Orientation.signs box12112_22_gram433_run0 0 0 2 8 (-93948630028777) false = box12112_22_gram433_left := by decide +kernel

private def box12112_22_gram433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram433_run0 0 0 2 8 (-93948630028777) true).map Grid.toRows)
private def box12112_22_gram433_right : Option (Grid 12) := box12112_22_gram433_rightRows.map Grid.ofRows
private theorem box12112_22_gram433_right_eq : splitChild? row12112Orientation.signs box12112_22_gram433_run0 0 0 2 8 (-93948630028777) true = box12112_22_gram433_right := by decide +kernel

private def box12112_22_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram433_left.bind (run row12112Orientation.signs 18 0xb263b372b173b263b372b263b372b263b3725183b263b3728132b2767683728381638632))).map Grid.toRows)
private def box12112_22_gram434_run0 : Option (Grid 12) := box12112_22_gram434_run0Rows.map Grid.ofRows
private theorem box12112_22_gram434_run0_eq : (box12112_22_gram433_left.bind (run row12112Orientation.signs 18 0xb263b372b173b263b372b263b372b263b3725183b263b3728132b2767683728381638632)) = box12112_22_gram434_run0 := by decide +kernel

private theorem box12112_22_gram434_run : box12112_22_gram433_left.bind (run row12112Orientation.signs 18 0xb263b372b173b263b372b263b372b263b3725183b263b3728132b2767683728381638632) = box12112_22_gram434_run0 :=
  box12112_22_gram434_run0_eq

private def box12112_22_gram434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram434_run0 0 0 2 3 (41511699537808) false).map Grid.toRows)
private def box12112_22_gram434_left : Option (Grid 12) := box12112_22_gram434_leftRows.map Grid.ofRows
private theorem box12112_22_gram434_left_eq : splitChild? row12112Orientation.signs box12112_22_gram434_run0 0 0 2 3 (41511699537808) false = box12112_22_gram434_left := by decide +kernel

private def box12112_22_gram434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram434_run0 0 0 2 3 (41511699537808) true).map Grid.toRows)
private def box12112_22_gram434_right : Option (Grid 12) := box12112_22_gram434_rightRows.map Grid.ofRows
private theorem box12112_22_gram434_right_eq : splitChild? row12112Orientation.signs box12112_22_gram434_run0 0 0 2 3 (41511699537808) true = box12112_22_gram434_right := by decide +kernel

private def box12112_22_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram434_left.bind (run row12112Orientation.signs 32 0xb1a4b432b132a1324251a34121304310a2b832b7b387a1875496a8b5a7b5a3b5a385b873b273b563b263b8327532653251324031b38795865386a8b5b873b863b563b263516365324381b38753867283b873b863b3728632653281322130))).map Grid.toRows)
private def box12112_22_gram435_run0 : Option (Grid 12) := box12112_22_gram435_run0Rows.map Grid.ofRows
private theorem box12112_22_gram435_run0_eq : (box12112_22_gram434_left.bind (run row12112Orientation.signs 32 0xb1a4b432b132a1324251a34121304310a2b832b7b387a1875496a8b5a7b5a3b5a385b873b273b563b263b8327532653251324031b38795865386a8b5b873b863b563b263516365324381b38753867283b873b863b3728632653281322130)) = box12112_22_gram435_run0 := by decide +kernel

private def box12112_22_gram435_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram435_run0.bind (run row12112Orientation.signs 15 0xb1a4b432b132a1324251a34121304310a2b832b7b387a1875496a8b5a7b5))).map Grid.toRows)
private def box12112_22_gram435_run32 : Option (Grid 12) := box12112_22_gram435_run32Rows.map Grid.ofRows
private theorem box12112_22_gram435_run32_eq : (box12112_22_gram435_run0.bind (run row12112Orientation.signs 15 0xb1a4b432b132a1324251a34121304310a2b832b7b387a1875496a8b5a7b5)) = box12112_22_gram435_run32 := by decide +kernel

private theorem box12112_22_gram435_run : box12112_22_gram434_left.bind (run row12112Orientation.signs 47 0xb1a4b432b132a1324251a34121304310a2b832b7b387a1875496a8b5a7b5a3b5a385b873b273b563b263b8327532653251324031b38795865386a8b5b873b863b563b263516365324381b38753867283b873b863b3728632653281322130) = box12112_22_gram435_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0xb1a4b432b132a1324251a34121304310a2b832b7b387a1875496a8b5a7b5a3b5a385b873b273b563b263b8327532653251324031b38795865386a8b5b873b863b563b263516365324381b38753867283b873b863b3728632653281322130 box12112_22_gram435_run0_eq (box12112_22_gram435_run32_eq)

def box12112_22_gram435 : Tree 12 := .close 47 0xb1a4b432b132a1324251a34121304310a2b832b7b387a1875496a8b5a7b5a3b5a385b873b273b563b263b8327532653251324031b38795865386a8b5b873b863b563b263516365324381b38753867283b873b863b3728632653281322130
private theorem box12112_22_gram435_checked : box12112_22_gram435.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram434_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram435_run (by decide +kernel)

private def box12112_22_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram434_right.bind (run row12112Orientation.signs 32 0xb387b873b263b832b3875386b873b263b387b873b8326532b263b387b873b832b3875386b873b263b8326532b387b873b263b832b387b873b263b832b3875386b873b263b832b387b873b263b372b832b263b3727283b263b37281322130))).map Grid.toRows)
private def box12112_22_gram436_run0 : Option (Grid 12) := box12112_22_gram436_run0Rows.map Grid.ofRows
private theorem box12112_22_gram436_run0_eq : (box12112_22_gram434_right.bind (run row12112Orientation.signs 32 0xb387b873b263b832b3875386b873b263b387b873b8326532b263b387b873b832b3875386b873b263b8326532b387b873b263b832b387b873b263b832b3875386b873b263b832b387b873b263b372b832b263b3727283b263b37281322130)) = box12112_22_gram436_run0 := by decide +kernel

private def box12112_22_gram436_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram436_run0.bind (run row12112Orientation.signs 15 0xb387b873b263b832b3875386b873b263b387b873b8326532b263b387b873))).map Grid.toRows)
private def box12112_22_gram436_run32 : Option (Grid 12) := box12112_22_gram436_run32Rows.map Grid.ofRows
private theorem box12112_22_gram436_run32_eq : (box12112_22_gram436_run0.bind (run row12112Orientation.signs 15 0xb387b873b263b832b3875386b873b263b387b873b8326532b263b387b873)) = box12112_22_gram436_run32 := by decide +kernel

private theorem box12112_22_gram436_run : box12112_22_gram434_right.bind (run row12112Orientation.signs 47 0xb387b873b263b832b3875386b873b263b387b873b8326532b263b387b873b832b3875386b873b263b8326532b387b873b263b832b387b873b263b832b3875386b873b263b832b387b873b263b372b832b263b3727283b263b37281322130) = box12112_22_gram436_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0xb387b873b263b832b3875386b873b263b387b873b8326532b263b387b873b832b3875386b873b263b8326532b387b873b263b832b387b873b263b832b3875386b873b263b832b387b873b263b372b832b263b3727283b263b37281322130 box12112_22_gram436_run0_eq (box12112_22_gram436_run32_eq)

private def box12112_22_gram436_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram436_run32 0 0 3 6 (-17129694464417) false).map Grid.toRows)
private def box12112_22_gram436_left : Option (Grid 12) := box12112_22_gram436_leftRows.map Grid.ofRows
private theorem box12112_22_gram436_left_eq : splitChild? row12112Orientation.signs box12112_22_gram436_run32 0 0 3 6 (-17129694464417) false = box12112_22_gram436_left := by decide +kernel

private def box12112_22_gram436_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram436_run32 0 0 3 6 (-17129694464417) true).map Grid.toRows)
private def box12112_22_gram436_right : Option (Grid 12) := box12112_22_gram436_rightRows.map Grid.ofRows
private theorem box12112_22_gram436_right_eq : splitChild? row12112Orientation.signs box12112_22_gram436_run32 0 0 3 6 (-17129694464417) true = box12112_22_gram436_right := by decide +kernel

private def box12112_22_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram436_left.bind (run row12112Orientation.signs 32 0x853282513251532151bab1a5b563a1526532b1325132a251a2b8b3875386a8b5b8738673b563b263a152b83265325132a2b8b3875386a8b576b3b8738673b563b263b8326532b387538686b376b3b873b263b8326532))).map Grid.toRows)
private def box12112_22_gram437_run0 : Option (Grid 12) := box12112_22_gram437_run0Rows.map Grid.ofRows
private theorem box12112_22_gram437_run0_eq : (box12112_22_gram436_left.bind (run row12112Orientation.signs 32 0x853282513251532151bab1a5b563a1526532b1325132a251a2b8b3875386a8b5b8738673b563b263a152b83265325132a2b8b3875386a8b576b3b8738673b563b263b8326532b387538686b376b3b873b263b8326532)) = box12112_22_gram437_run0 := by decide +kernel

private def box12112_22_gram437_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram437_run0.bind (run row12112Orientation.signs 11 0x853282513251532151bab1a5b563a1526532b1325132))).map Grid.toRows)
private def box12112_22_gram437_run32 : Option (Grid 12) := box12112_22_gram437_run32Rows.map Grid.ofRows
private theorem box12112_22_gram437_run32_eq : (box12112_22_gram437_run0.bind (run row12112Orientation.signs 11 0x853282513251532151bab1a5b563a1526532b1325132)) = box12112_22_gram437_run32 := by decide +kernel

private theorem box12112_22_gram437_run : box12112_22_gram436_left.bind (run row12112Orientation.signs 43 0x853282513251532151bab1a5b563a1526532b1325132a251a2b8b3875386a8b5b8738673b563b263a152b83265325132a2b8b3875386a8b576b3b8738673b563b263b8326532b387538686b376b3b873b263b8326532) = box12112_22_gram437_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0x853282513251532151bab1a5b563a1526532b1325132a251a2b8b3875386a8b5b8738673b563b263a152b83265325132a2b8b3875386a8b576b3b8738673b563b263b8326532b387538686b376b3b873b263b8326532 box12112_22_gram437_run0_eq (box12112_22_gram437_run32_eq)

def box12112_22_gram437 : Tree 12 := .close 43 0x853282513251532151bab1a5b563a1526532b1325132a251a2b8b3875386a8b5b8738673b563b263a152b83265325132a2b8b3875386a8b576b3b8738673b563b263b8326532b387538686b376b3b873b263b8326532
private theorem box12112_22_gram437_checked : box12112_22_gram437.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram436_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram437_run (by decide +kernel)

private def box12112_22_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram436_right.bind (run row12112Orientation.signs 16 0x51baa1b8b1a5b563a1526532b1325132a2b8b3875386a8b5b863b563b2638632))).map Grid.toRows)
private def box12112_22_gram438_run0 : Option (Grid 12) := box12112_22_gram438_run0Rows.map Grid.ofRows
private theorem box12112_22_gram438_run0_eq : (box12112_22_gram436_right.bind (run row12112Orientation.signs 16 0x51baa1b8b1a5b563a1526532b1325132a2b8b3875386a8b5b863b563b2638632)) = box12112_22_gram438_run0 := by decide +kernel

private theorem box12112_22_gram438_run : box12112_22_gram436_right.bind (run row12112Orientation.signs 16 0x51baa1b8b1a5b563a1526532b1325132a2b8b3875386a8b5b863b563b2638632) = box12112_22_gram438_run0 :=
  box12112_22_gram438_run0_eq

def box12112_22_gram438 : Tree 12 := .close 16 0x51baa1b8b1a5b563a1526532b1325132a2b8b3875386a8b5b863b563b2638632
private theorem box12112_22_gram438_checked : box12112_22_gram438.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram436_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram438_run (by decide +kernel)

def box12112_22_gram436 : Tree 12 := .split 47 0xb387b873b263b832b3875386b873b263b387b873b8326532b263b387b873b832b3875386b873b263b8326532b387b873b263b832b387b873b263b832b3875386b873b263b832b387b873b263b372b832b263b3727283b263b37281322130 3 6 (-17129694464417) box12112_22_gram437 box12112_22_gram438
private theorem box12112_22_gram436_checked : box12112_22_gram436.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram434_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram436_run box12112_22_gram436_left_eq box12112_22_gram436_right_eq box12112_22_gram437_checked box12112_22_gram438_checked

def box12112_22_gram434 : Tree 12 := .split 18 0xb263b372b173b263b372b263b372b263b3725183b263b3728132b2767683728381638632 2 3 (41511699537808) box12112_22_gram435 box12112_22_gram436
private theorem box12112_22_gram434_checked : box12112_22_gram434.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram433_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram434_run box12112_22_gram434_left_eq box12112_22_gram434_right_eq box12112_22_gram435_checked box12112_22_gram436_checked

private def box12112_22_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram433_right.bind (run row12112Orientation.signs 18 0x32b772b67683b273b263863263b7b38776837283b873b863863263b73286b37676838632))).map Grid.toRows)
private def box12112_22_gram439_run0 : Option (Grid 12) := box12112_22_gram439_run0Rows.map Grid.ofRows
private theorem box12112_22_gram439_run0_eq : (box12112_22_gram433_right.bind (run row12112Orientation.signs 18 0x32b772b67683b273b263863263b7b38776837283b873b863863263b73286b37676838632)) = box12112_22_gram439_run0 := by decide +kernel

private theorem box12112_22_gram439_run : box12112_22_gram433_right.bind (run row12112Orientation.signs 18 0x32b772b67683b273b263863263b7b38776837283b873b863863263b73286b37676838632) = box12112_22_gram439_run0 :=
  box12112_22_gram439_run0_eq

def box12112_22_gram439 : Tree 12 := .close 18 0x32b772b67683b273b263863263b7b38776837283b873b863863263b73286b37676838632
private theorem box12112_22_gram439_checked : box12112_22_gram439.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram433_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram439_run (by decide +kernel)

def box12112_22_gram433 : Tree 12 := .split 2 0x72636132 2 8 (-93948630028777) box12112_22_gram434 box12112_22_gram439
private theorem box12112_22_gram433_checked : box12112_22_gram433.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram432_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram433_run box12112_22_gram433_left_eq box12112_22_gram433_right_eq box12112_22_gram434_checked box12112_22_gram439_checked

private def box12112_22_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram432_right.bind (run row12112Orientation.signs 32 0xa3b842a5b873b263a2b84298b38754969586a386a8b582b3b873b563b263a653b8326532b387a3b653869286b873b2638263b8328632b38782b3b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b372b832b263b372b263b372728372637683b26386526532))).map Grid.toRows)
private def box12112_22_gram440_run0 : Option (Grid 12) := box12112_22_gram440_run0Rows.map Grid.ofRows
private theorem box12112_22_gram440_run0_eq : (box12112_22_gram432_right.bind (run row12112Orientation.signs 32 0xa3b842a5b873b263a2b84298b38754969586a386a8b582b3b873b563b263a653b8326532b387a3b653869286b873b2638263b8328632b38782b3b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b372b832b263b372b263b372728372637683b26386526532)) = box12112_22_gram440_run0 := by decide +kernel

private def box12112_22_gram440_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram440_run0.bind (run row12112Orientation.signs 27 0xa3b842a5b873b263a2b84298b38754969586a386a8b582b3b873b563b263a653b8326532b387a3b653869286b873b2638263b8328632))).map Grid.toRows)
private def box12112_22_gram440_run32 : Option (Grid 12) := box12112_22_gram440_run32Rows.map Grid.ofRows
private theorem box12112_22_gram440_run32_eq : (box12112_22_gram440_run0.bind (run row12112Orientation.signs 27 0xa3b842a5b873b263a2b84298b38754969586a386a8b582b3b873b563b263a653b8326532b387a3b653869286b873b2638263b8328632)) = box12112_22_gram440_run32 := by decide +kernel

private theorem box12112_22_gram440_run : box12112_22_gram432_right.bind (run row12112Orientation.signs 59 0xa3b842a5b873b263a2b84298b38754969586a386a8b582b3b873b563b263a653b8326532b387a3b653869286b873b2638263b8328632b38782b3b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b372b832b263b372b263b372728372637683b26386526532) = box12112_22_gram440_run32 :=
  run_from_eq row12112Orientation.signs 32 27 0xa3b842a5b873b263a2b84298b38754969586a386a8b582b3b873b563b263a653b8326532b387a3b653869286b873b2638263b8328632b38782b3b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b372b832b263b372b263b372728372637683b26386526532 box12112_22_gram440_run0_eq (box12112_22_gram440_run32_eq)

private def box12112_22_gram440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram440_run32 0 0 2 3 (43984920834454) false).map Grid.toRows)
private def box12112_22_gram440_left : Option (Grid 12) := box12112_22_gram440_leftRows.map Grid.ofRows
private theorem box12112_22_gram440_left_eq : splitChild? row12112Orientation.signs box12112_22_gram440_run32 0 0 2 3 (43984920834454) false = box12112_22_gram440_left := by decide +kernel

private def box12112_22_gram440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram440_run32 0 0 2 3 (43984920834454) true).map Grid.toRows)
private def box12112_22_gram440_right : Option (Grid 12) := box12112_22_gram440_rightRows.map Grid.ofRows
private theorem box12112_22_gram440_right_eq : splitChild? row12112Orientation.signs box12112_22_gram440_run32 0 0 2 3 (43984920834454) true = box12112_22_gram440_right := by decide +kernel

private def box12112_22_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram440_left.bind (run row12112Orientation.signs 3 0xb873b382b832))).map Grid.toRows)
private def box12112_22_gram441_run0 : Option (Grid 12) := box12112_22_gram441_run0Rows.map Grid.ofRows
private theorem box12112_22_gram441_run0_eq : (box12112_22_gram440_left.bind (run row12112Orientation.signs 3 0xb873b382b832)) = box12112_22_gram441_run0 := by decide +kernel

private theorem box12112_22_gram441_run : box12112_22_gram440_left.bind (run row12112Orientation.signs 3 0xb873b382b832) = box12112_22_gram441_run0 :=
  box12112_22_gram441_run0_eq

def box12112_22_gram441 : Tree 12 := .close 3 0xb873b382b832
private theorem box12112_22_gram441_checked : box12112_22_gram441.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram440_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram441_run (by decide +kernel)

private def box12112_22_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram440_right.bind (run row12112Orientation.signs 8 0x42b342a342636453a253a34143212130))).map Grid.toRows)
private def box12112_22_gram442_run0 : Option (Grid 12) := box12112_22_gram442_run0Rows.map Grid.ofRows
private theorem box12112_22_gram442_run0_eq : (box12112_22_gram440_right.bind (run row12112Orientation.signs 8 0x42b342a342636453a253a34143212130)) = box12112_22_gram442_run0 := by decide +kernel

private theorem box12112_22_gram442_run : box12112_22_gram440_right.bind (run row12112Orientation.signs 8 0x42b342a342636453a253a34143212130) = box12112_22_gram442_run0 :=
  box12112_22_gram442_run0_eq

def box12112_22_gram442 : Tree 12 := .close 8 0x42b342a342636453a253a34143212130
private theorem box12112_22_gram442_checked : box12112_22_gram442.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram440_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram442_run (by decide +kernel)

def box12112_22_gram440 : Tree 12 := .split 59 0xa3b842a5b873b263a2b84298b38754969586a386a8b582b3b873b563b263a653b8326532b387a3b653869286b873b2638263b8328632b38782b3b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b372b832b263b372b263b372728372637683b26386526532 2 3 (43984920834454) box12112_22_gram441 box12112_22_gram442
private theorem box12112_22_gram440_checked : box12112_22_gram440.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram432_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram440_run box12112_22_gram440_left_eq box12112_22_gram440_right_eq box12112_22_gram441_checked box12112_22_gram442_checked

def box12112_22_gram432 : Tree 12 := .split 3 0x865265322130 3 6 (-5278847594277) box12112_22_gram433 box12112_22_gram440
theorem box12112_22_gram432_checked : box12112_22_gram432.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram431_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram432_run box12112_22_gram432_left_eq box12112_22_gram432_right_eq box12112_22_gram433_checked box12112_22_gram440_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
