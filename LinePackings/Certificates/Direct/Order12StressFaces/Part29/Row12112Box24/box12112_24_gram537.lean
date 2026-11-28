module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.Bounds

/-! # Gram checks for row 12112 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_24_gram537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram491_right.bind (run row12112Orientation.signs 1 0x5063))).map Grid.toRows)
private def box12112_24_gram537_run0 : Option (Grid 12) := box12112_24_gram537_run0Rows.map Grid.ofRows
private theorem box12112_24_gram537_run0_eq : (box12112_24_gram491_right.bind (run row12112Orientation.signs 1 0x5063)) = box12112_24_gram537_run0 := by decide +kernel

private theorem box12112_24_gram537_run : box12112_24_gram491_right.bind (run row12112Orientation.signs 1 0x5063) = box12112_24_gram537_run0 :=
  box12112_24_gram537_run0_eq

private def box12112_24_gram537_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram537_run0 0 0 2 8 (-94769787918477) false).map Grid.toRows)
private def box12112_24_gram537_left : Option (Grid 12) := box12112_24_gram537_leftRows.map Grid.ofRows
private theorem box12112_24_gram537_left_eq : splitChild? row12112Orientation.signs box12112_24_gram537_run0 0 0 2 8 (-94769787918477) false = box12112_24_gram537_left := by decide +kernel

private def box12112_24_gram537_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram537_run0 0 0 2 8 (-94769787918477) true).map Grid.toRows)
private def box12112_24_gram537_right : Option (Grid 12) := box12112_24_gram537_rightRows.map Grid.ofRows
private theorem box12112_24_gram537_right_eq : splitChild? row12112Orientation.signs box12112_24_gram537_run0 0 0 2 8 (-94769787918477) true = box12112_24_gram537_right := by decide +kernel

private def box12112_24_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram537_left.bind (run row12112Orientation.signs 1 0x5120))).map Grid.toRows)
private def box12112_24_gram538_run0 : Option (Grid 12) := box12112_24_gram538_run0Rows.map Grid.ofRows
private theorem box12112_24_gram538_run0_eq : (box12112_24_gram537_left.bind (run row12112Orientation.signs 1 0x5120)) = box12112_24_gram538_run0 := by decide +kernel

private theorem box12112_24_gram538_run : box12112_24_gram537_left.bind (run row12112Orientation.signs 1 0x5120) = box12112_24_gram538_run0 :=
  box12112_24_gram538_run0_eq

private def box12112_24_gram538_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram538_run0 0 0 2 3 (74430653756800) false).map Grid.toRows)
private def box12112_24_gram538_left : Option (Grid 12) := box12112_24_gram538_leftRows.map Grid.ofRows
private theorem box12112_24_gram538_left_eq : splitChild? row12112Orientation.signs box12112_24_gram538_run0 0 0 2 3 (74430653756800) false = box12112_24_gram538_left := by decide +kernel

private def box12112_24_gram538_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram538_run0 0 0 2 3 (74430653756800) true).map Grid.toRows)
private def box12112_24_gram538_right : Option (Grid 12) := box12112_24_gram538_rightRows.map Grid.ofRows
private theorem box12112_24_gram538_right_eq : splitChild? row12112Orientation.signs box12112_24_gram538_run0 0 0 2 3 (74430653756800) true = box12112_24_gram538_right := by decide +kernel

private def box12112_24_gram539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram538_left.bind (run row12112Orientation.signs 4 0x8652653251322130))).map Grid.toRows)
private def box12112_24_gram539_run0 : Option (Grid 12) := box12112_24_gram539_run0Rows.map Grid.ofRows
private theorem box12112_24_gram539_run0_eq : (box12112_24_gram538_left.bind (run row12112Orientation.signs 4 0x8652653251322130)) = box12112_24_gram539_run0 := by decide +kernel

private theorem box12112_24_gram539_run : box12112_24_gram538_left.bind (run row12112Orientation.signs 4 0x8652653251322130) = box12112_24_gram539_run0 :=
  box12112_24_gram539_run0_eq

private def box12112_24_gram539_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram539_run0 0 0 3 6 (7441374756564) false).map Grid.toRows)
private def box12112_24_gram539_left : Option (Grid 12) := box12112_24_gram539_leftRows.map Grid.ofRows
private theorem box12112_24_gram539_left_eq : splitChild? row12112Orientation.signs box12112_24_gram539_run0 0 0 3 6 (7441374756564) false = box12112_24_gram539_left := by decide +kernel

private def box12112_24_gram539_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram539_run0 0 0 3 6 (7441374756564) true).map Grid.toRows)
private def box12112_24_gram539_right : Option (Grid 12) := box12112_24_gram539_rightRows.map Grid.ofRows
private theorem box12112_24_gram539_right_eq : splitChild? row12112Orientation.signs box12112_24_gram539_run0 0 0 3 6 (7441374756564) true = box12112_24_gram539_right := by decide +kernel

private def box12112_24_gram540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram539_left.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b3728173b263b3727132728372637683b263b16261326032))).map Grid.toRows)
private def box12112_24_gram540_run0 : Option (Grid 12) := box12112_24_gram540_run0Rows.map Grid.ofRows
private theorem box12112_24_gram540_run0_eq : (box12112_24_gram539_left.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b3728173b263b3727132728372637683b263b16261326032)) = box12112_24_gram540_run0 := by decide +kernel

private theorem box12112_24_gram540_run : box12112_24_gram539_left.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b3728173b263b3727132728372637683b263b16261326032) = box12112_24_gram540_run0 :=
  box12112_24_gram540_run0_eq

private def box12112_24_gram540_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram540_run0 0 0 2 8 (-106133392324147) false).map Grid.toRows)
private def box12112_24_gram540_left : Option (Grid 12) := box12112_24_gram540_leftRows.map Grid.ofRows
private theorem box12112_24_gram540_left_eq : splitChild? row12112Orientation.signs box12112_24_gram540_run0 0 0 2 8 (-106133392324147) false = box12112_24_gram540_left := by decide +kernel

private def box12112_24_gram540_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram540_run0 0 0 2 8 (-106133392324147) true).map Grid.toRows)
private def box12112_24_gram540_right : Option (Grid 12) := box12112_24_gram540_rightRows.map Grid.ofRows
private theorem box12112_24_gram540_right_eq : splitChild? row12112Orientation.signs box12112_24_gram540_run0 0 0 2 8 (-106133392324147) true = box12112_24_gram540_right := by decide +kernel

private def box12112_24_gram541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram540_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_24_gram541_run0 : Option (Grid 12) := box12112_24_gram541_run0Rows.map Grid.ofRows
private theorem box12112_24_gram541_run0_eq : (box12112_24_gram540_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_24_gram541_run0 := by decide +kernel

private theorem box12112_24_gram541_run : box12112_24_gram540_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_24_gram541_run0 :=
  box12112_24_gram541_run0_eq

private def box12112_24_gram541_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram541_run0 0 0 2 3 (66456905044743) false).map Grid.toRows)
private def box12112_24_gram541_left : Option (Grid 12) := box12112_24_gram541_leftRows.map Grid.ofRows
private theorem box12112_24_gram541_left_eq : splitChild? row12112Orientation.signs box12112_24_gram541_run0 0 0 2 3 (66456905044743) false = box12112_24_gram541_left := by decide +kernel

private def box12112_24_gram541_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram541_run0 0 0 2 3 (66456905044743) true).map Grid.toRows)
private def box12112_24_gram541_right : Option (Grid 12) := box12112_24_gram541_rightRows.map Grid.ofRows
private theorem box12112_24_gram541_right_eq : splitChild? row12112Orientation.signs box12112_24_gram541_run0 0 0 2 3 (66456905044743) true = box12112_24_gram541_right := by decide +kernel

private def box12112_24_gram542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram541_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a194b563b2636582538291825182b3728632813271322130))).map Grid.toRows)
private def box12112_24_gram542_run0 : Option (Grid 12) := box12112_24_gram542_run0Rows.map Grid.ofRows
private theorem box12112_24_gram542_run0_eq : (box12112_24_gram541_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a194b563b2636582538291825182b3728632813271322130)) = box12112_24_gram542_run0 := by decide +kernel

private theorem box12112_24_gram542_run : box12112_24_gram541_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a194b563b2636582538291825182b3728632813271322130) = box12112_24_gram542_run0 :=
  box12112_24_gram542_run0_eq

def box12112_24_gram542 : Tree 12 := .close 14 0x21b7b1a5a194b563b2636582538291825182b3728632813271322130
private theorem box12112_24_gram542_checked : box12112_24_gram542.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram541_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram542_run (by decide +kernel)

private def box12112_24_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram541_right.bind (run row12112Orientation.signs 17 0x21b7b1a5a19472839183b563658253825182b3729362863281327132513292712130))).map Grid.toRows)
private def box12112_24_gram543_run0 : Option (Grid 12) := box12112_24_gram543_run0Rows.map Grid.ofRows
private theorem box12112_24_gram543_run0_eq : (box12112_24_gram541_right.bind (run row12112Orientation.signs 17 0x21b7b1a5a19472839183b563658253825182b3729362863281327132513292712130)) = box12112_24_gram543_run0 := by decide +kernel

private theorem box12112_24_gram543_run : box12112_24_gram541_right.bind (run row12112Orientation.signs 17 0x21b7b1a5a19472839183b563658253825182b3729362863281327132513292712130) = box12112_24_gram543_run0 :=
  box12112_24_gram543_run0_eq

def box12112_24_gram543 : Tree 12 := .close 17 0x21b7b1a5a19472839183b563658253825182b3729362863281327132513292712130
private theorem box12112_24_gram543_checked : box12112_24_gram543.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram541_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram543_run (by decide +kernel)

def box12112_24_gram541 : Tree 12 := .split 1 0x7283 2 3 (66456905044743) box12112_24_gram542 box12112_24_gram543
private theorem box12112_24_gram541_checked : box12112_24_gram541.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram540_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram541_run box12112_24_gram541_left_eq box12112_24_gram541_right_eq box12112_24_gram542_checked box12112_24_gram543_checked

private def box12112_24_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram540_right.bind (run row12112Orientation.signs 32 0x60434362648142814081843143214310421081524081403151bab1a543b28152b132425151bab387b873b563b263a152b832b132b387a285b873b863b263b387a8b5b873b863b563b38754969586b873b863b372653242857283b26353825182b372863281328032))).map Grid.toRows)
private def box12112_24_gram544_run0 : Option (Grid 12) := box12112_24_gram544_run0Rows.map Grid.ofRows
private theorem box12112_24_gram544_run0_eq : (box12112_24_gram540_right.bind (run row12112Orientation.signs 32 0x60434362648142814081843143214310421081524081403151bab1a543b28152b132425151bab387b873b563b263a152b832b132b387a285b873b863b263b387a8b5b873b863b563b38754969586b873b863b372653242857283b26353825182b372863281328032)) = box12112_24_gram544_run0 := by decide +kernel

private def box12112_24_gram544_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram544_run0.bind (run row12112Orientation.signs 20 0x60434362648142814081843143214310421081524081403151bab1a543b28152b132425151bab387))).map Grid.toRows)
private def box12112_24_gram544_run32 : Option (Grid 12) := box12112_24_gram544_run32Rows.map Grid.ofRows
private theorem box12112_24_gram544_run32_eq : (box12112_24_gram544_run0.bind (run row12112Orientation.signs 20 0x60434362648142814081843143214310421081524081403151bab1a543b28152b132425151bab387)) = box12112_24_gram544_run32 := by decide +kernel

private theorem box12112_24_gram544_run : box12112_24_gram540_right.bind (run row12112Orientation.signs 52 0x60434362648142814081843143214310421081524081403151bab1a543b28152b132425151bab387b873b563b263a152b832b132b387a285b873b863b263b387a8b5b873b863b563b38754969586b873b863b372653242857283b26353825182b372863281328032) = box12112_24_gram544_run32 :=
  run_from_eq row12112Orientation.signs 32 20 0x60434362648142814081843143214310421081524081403151bab1a543b28152b132425151bab387b873b563b263a152b832b132b387a285b873b863b263b387a8b5b873b863b563b38754969586b873b863b372653242857283b26353825182b372863281328032 box12112_24_gram544_run0_eq (box12112_24_gram544_run32_eq)

def box12112_24_gram544 : Tree 12 := .close 52 0x60434362648142814081843143214310421081524081403151bab1a543b28152b132425151bab387b873b563b263a152b832b132b387a285b873b863b263b387a8b5b873b863b563b38754969586b873b863b372653242857283b26353825182b372863281328032
private theorem box12112_24_gram544_checked : box12112_24_gram544.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram540_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram544_run (by decide +kernel)

def box12112_24_gram540 : Tree 12 := .split 19 0xb263b372b263b372b263b372b263b3728173b263b3727132728372637683b263b16261326032 2 8 (-106133392324147) box12112_24_gram541 box12112_24_gram544
private theorem box12112_24_gram540_checked : box12112_24_gram540.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram539_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram540_run box12112_24_gram540_left_eq box12112_24_gram540_right_eq box12112_24_gram541_checked box12112_24_gram544_checked

private def box12112_24_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram539_right.bind (run row12112Orientation.signs 16 0xb263b372b263b3728173b263b3727132728372637683b263b162865265326132))).map Grid.toRows)
private def box12112_24_gram545_run0 : Option (Grid 12) := box12112_24_gram545_run0Rows.map Grid.ofRows
private theorem box12112_24_gram545_run0_eq : (box12112_24_gram539_right.bind (run row12112Orientation.signs 16 0xb263b372b263b3728173b263b3727132728372637683b263b162865265326132)) = box12112_24_gram545_run0 := by decide +kernel

private theorem box12112_24_gram545_run : box12112_24_gram539_right.bind (run row12112Orientation.signs 16 0xb263b372b263b3728173b263b3727132728372637683b263b162865265326132) = box12112_24_gram545_run0 :=
  box12112_24_gram545_run0_eq

private def box12112_24_gram545_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram545_run0 0 0 2 8 (-106133392324147) false).map Grid.toRows)
private def box12112_24_gram545_left : Option (Grid 12) := box12112_24_gram545_leftRows.map Grid.ofRows
private theorem box12112_24_gram545_left_eq : splitChild? row12112Orientation.signs box12112_24_gram545_run0 0 0 2 8 (-106133392324147) false = box12112_24_gram545_left := by decide +kernel

private def box12112_24_gram545_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram545_run0 0 0 2 8 (-106133392324147) true).map Grid.toRows)
private def box12112_24_gram545_right : Option (Grid 12) := box12112_24_gram545_rightRows.map Grid.ofRows
private theorem box12112_24_gram545_right_eq : splitChild? row12112Orientation.signs box12112_24_gram545_run0 0 0 2 8 (-106133392324147) true = box12112_24_gram545_right := by decide +kernel

private def box12112_24_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram545_left.bind (run row12112Orientation.signs 7 0xb263b37271327283b2635382b372))).map Grid.toRows)
private def box12112_24_gram546_run0 : Option (Grid 12) := box12112_24_gram546_run0Rows.map Grid.ofRows
private theorem box12112_24_gram546_run0_eq : (box12112_24_gram545_left.bind (run row12112Orientation.signs 7 0xb263b37271327283b2635382b372)) = box12112_24_gram546_run0 := by decide +kernel

private theorem box12112_24_gram546_run : box12112_24_gram545_left.bind (run row12112Orientation.signs 7 0xb263b37271327283b2635382b372) = box12112_24_gram546_run0 :=
  box12112_24_gram546_run0_eq

private def box12112_24_gram546_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram546_run0 0 0 2 3 (66456905044743) false).map Grid.toRows)
private def box12112_24_gram546_left : Option (Grid 12) := box12112_24_gram546_leftRows.map Grid.ofRows
private theorem box12112_24_gram546_left_eq : splitChild? row12112Orientation.signs box12112_24_gram546_run0 0 0 2 3 (66456905044743) false = box12112_24_gram546_left := by decide +kernel

private def box12112_24_gram546_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram546_run0 0 0 2 3 (66456905044743) true).map Grid.toRows)
private def box12112_24_gram546_right : Option (Grid 12) := box12112_24_gram546_rightRows.map Grid.ofRows
private theorem box12112_24_gram546_right_eq : splitChild? row12112Orientation.signs box12112_24_gram546_run0 0 0 2 3 (66456905044743) true = box12112_24_gram546_right := by decide +kernel

private def box12112_24_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram546_left.bind (run row12112Orientation.signs 12 0xb1a5a194b563538291825182b3726532b132813251322130))).map Grid.toRows)
private def box12112_24_gram547_run0 : Option (Grid 12) := box12112_24_gram547_run0Rows.map Grid.ofRows
private theorem box12112_24_gram547_run0_eq : (box12112_24_gram546_left.bind (run row12112Orientation.signs 12 0xb1a5a194b563538291825182b3726532b132813251322130)) = box12112_24_gram547_run0 := by decide +kernel

private theorem box12112_24_gram547_run : box12112_24_gram546_left.bind (run row12112Orientation.signs 12 0xb1a5a194b563538291825182b3726532b132813251322130) = box12112_24_gram547_run0 :=
  box12112_24_gram547_run0_eq

def box12112_24_gram547 : Tree 12 := .close 12 0xb1a5a194b563538291825182b3726532b132813251322130
private theorem box12112_24_gram547_checked : box12112_24_gram547.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram546_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram547_run (by decide +kernel)

private def box12112_24_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram546_right.bind (run row12112Orientation.signs 14 0xb1a5a1949183b56353825182b37293626532b1328132513292712130))).map Grid.toRows)
private def box12112_24_gram548_run0 : Option (Grid 12) := box12112_24_gram548_run0Rows.map Grid.ofRows
private theorem box12112_24_gram548_run0_eq : (box12112_24_gram546_right.bind (run row12112Orientation.signs 14 0xb1a5a1949183b56353825182b37293626532b1328132513292712130)) = box12112_24_gram548_run0 := by decide +kernel

private theorem box12112_24_gram548_run : box12112_24_gram546_right.bind (run row12112Orientation.signs 14 0xb1a5a1949183b56353825182b37293626532b1328132513292712130) = box12112_24_gram548_run0 :=
  box12112_24_gram548_run0_eq

def box12112_24_gram548 : Tree 12 := .close 14 0xb1a5a1949183b56353825182b37293626532b1328132513292712130
private theorem box12112_24_gram548_checked : box12112_24_gram548.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram546_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram548_run (by decide +kernel)

def box12112_24_gram546 : Tree 12 := .split 7 0xb263b37271327283b2635382b372 2 3 (66456905044743) box12112_24_gram547 box12112_24_gram548
private theorem box12112_24_gram546_checked : box12112_24_gram546.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram545_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram546_run box12112_24_gram546_left_eq box12112_24_gram546_right_eq box12112_24_gram547_checked box12112_24_gram548_checked

private def box12112_24_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram545_right.bind (run row12112Orientation.signs 32 0x6154648254828462845265325461423164804310421051ba5386b1a5b56343b2a1526532b13240814031b387a285b873b863b26343b24251b387549695865386a8b54285b873b863b563658253825182b37286328132))).map Grid.toRows)
private def box12112_24_gram549_run0 : Option (Grid 12) := box12112_24_gram549_run0Rows.map Grid.ofRows
private theorem box12112_24_gram549_run0_eq : (box12112_24_gram545_right.bind (run row12112Orientation.signs 32 0x6154648254828462845265325461423164804310421051ba5386b1a5b56343b2a1526532b13240814031b387a285b873b863b26343b24251b387549695865386a8b54285b873b863b563658253825182b37286328132)) = box12112_24_gram549_run0 := by decide +kernel

private def box12112_24_gram549_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram549_run0.bind (run row12112Orientation.signs 11 0x61546482548284628452653254614231648043104210))).map Grid.toRows)
private def box12112_24_gram549_run32 : Option (Grid 12) := box12112_24_gram549_run32Rows.map Grid.ofRows
private theorem box12112_24_gram549_run32_eq : (box12112_24_gram549_run0.bind (run row12112Orientation.signs 11 0x61546482548284628452653254614231648043104210)) = box12112_24_gram549_run32 := by decide +kernel

private theorem box12112_24_gram549_run : box12112_24_gram545_right.bind (run row12112Orientation.signs 43 0x6154648254828462845265325461423164804310421051ba5386b1a5b56343b2a1526532b13240814031b387a285b873b863b26343b24251b387549695865386a8b54285b873b863b563658253825182b37286328132) = box12112_24_gram549_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0x6154648254828462845265325461423164804310421051ba5386b1a5b56343b2a1526532b13240814031b387a285b873b863b26343b24251b387549695865386a8b54285b873b863b563658253825182b37286328132 box12112_24_gram549_run0_eq (box12112_24_gram549_run32_eq)

def box12112_24_gram549 : Tree 12 := .close 43 0x6154648254828462845265325461423164804310421051ba5386b1a5b56343b2a1526532b13240814031b387a285b873b863b26343b24251b387549695865386a8b54285b873b863b563658253825182b37286328132
private theorem box12112_24_gram549_checked : box12112_24_gram549.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram545_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram549_run (by decide +kernel)

def box12112_24_gram545 : Tree 12 := .split 16 0xb263b372b263b3728173b263b3727132728372637683b263b162865265326132 2 8 (-106133392324147) box12112_24_gram546 box12112_24_gram549
private theorem box12112_24_gram545_checked : box12112_24_gram545.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram539_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram545_run box12112_24_gram545_left_eq box12112_24_gram545_right_eq box12112_24_gram546_checked box12112_24_gram549_checked

def box12112_24_gram539 : Tree 12 := .split 4 0x8652653251322130 3 6 (7441374756564) box12112_24_gram540 box12112_24_gram545
private theorem box12112_24_gram539_checked : box12112_24_gram539.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram538_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram539_run box12112_24_gram539_left_eq box12112_24_gram539_right_eq box12112_24_gram540_checked box12112_24_gram545_checked

private def box12112_24_gram550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram538_right.bind (run row12112Orientation.signs 4 0x9271728351322130))).map Grid.toRows)
private def box12112_24_gram550_run0 : Option (Grid 12) := box12112_24_gram550_run0Rows.map Grid.ofRows
private theorem box12112_24_gram550_run0_eq : (box12112_24_gram538_right.bind (run row12112Orientation.signs 4 0x9271728351322130)) = box12112_24_gram550_run0 := by decide +kernel

private theorem box12112_24_gram550_run : box12112_24_gram538_right.bind (run row12112Orientation.signs 4 0x9271728351322130) = box12112_24_gram550_run0 :=
  box12112_24_gram550_run0_eq

private def box12112_24_gram550_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram550_run0 0 0 3 6 (7441374756564) false).map Grid.toRows)
private def box12112_24_gram550_left : Option (Grid 12) := box12112_24_gram550_leftRows.map Grid.ofRows
private theorem box12112_24_gram550_left_eq : splitChild? row12112Orientation.signs box12112_24_gram550_run0 0 0 3 6 (7441374756564) false = box12112_24_gram550_left := by decide +kernel

private def box12112_24_gram550_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram550_run0 0 0 3 6 (7441374756564) true).map Grid.toRows)
private def box12112_24_gram550_right : Option (Grid 12) := box12112_24_gram550_rightRows.map Grid.ofRows
private theorem box12112_24_gram550_right_eq : splitChild? row12112Orientation.signs box12112_24_gram550_run0 0 0 3 6 (7441374756564) true = box12112_24_gram550_right := by decide +kernel

private def box12112_24_gram551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram550_left.bind (run row12112Orientation.signs 4 0x8673936290626032))).map Grid.toRows)
private def box12112_24_gram551_run0 : Option (Grid 12) := box12112_24_gram551_run0Rows.map Grid.ofRows
private theorem box12112_24_gram551_run0_eq : (box12112_24_gram550_left.bind (run row12112Orientation.signs 4 0x8673936290626032)) = box12112_24_gram551_run0 := by decide +kernel

private theorem box12112_24_gram551_run : box12112_24_gram550_left.bind (run row12112Orientation.signs 4 0x8673936290626032) = box12112_24_gram551_run0 :=
  box12112_24_gram551_run0_eq

private def box12112_24_gram551_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram551_run0 0 0 2 8 (-106133392324147) false).map Grid.toRows)
private def box12112_24_gram551_left : Option (Grid 12) := box12112_24_gram551_leftRows.map Grid.ofRows
private theorem box12112_24_gram551_left_eq : splitChild? row12112Orientation.signs box12112_24_gram551_run0 0 0 2 8 (-106133392324147) false = box12112_24_gram551_left := by decide +kernel

private def box12112_24_gram551_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram551_run0 0 0 2 8 (-106133392324147) true).map Grid.toRows)
private def box12112_24_gram551_right : Option (Grid 12) := box12112_24_gram551_rightRows.map Grid.ofRows
private theorem box12112_24_gram551_right_eq : splitChild? row12112Orientation.signs box12112_24_gram551_run0 0 0 2 8 (-106133392324147) true = box12112_24_gram551_right := by decide +kernel

private def box12112_24_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram551_left.bind (run row12112Orientation.signs 9 0x907172859183706375217683728386328132))).map Grid.toRows)
private def box12112_24_gram552_run0 : Option (Grid 12) := box12112_24_gram552_run0Rows.map Grid.ofRows
private theorem box12112_24_gram552_run0_eq : (box12112_24_gram551_left.bind (run row12112Orientation.signs 9 0x907172859183706375217683728386328132)) = box12112_24_gram552_run0 := by decide +kernel

private theorem box12112_24_gram552_run : box12112_24_gram551_left.bind (run row12112Orientation.signs 9 0x907172859183706375217683728386328132) = box12112_24_gram552_run0 :=
  box12112_24_gram552_run0_eq

private def box12112_24_gram552_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram552_run0 0 0 2 3 (82404402468857) false).map Grid.toRows)
private def box12112_24_gram552_left : Option (Grid 12) := box12112_24_gram552_leftRows.map Grid.ofRows
private theorem box12112_24_gram552_left_eq : splitChild? row12112Orientation.signs box12112_24_gram552_run0 0 0 2 3 (82404402468857) false = box12112_24_gram552_left := by decide +kernel

private def box12112_24_gram552_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram552_run0 0 0 2 3 (82404402468857) true).map Grid.toRows)
private def box12112_24_gram552_right : Option (Grid 12) := box12112_24_gram552_rightRows.map Grid.ofRows
private theorem box12112_24_gram552_right_eq : splitChild? row12112Orientation.signs box12112_24_gram552_run0 0 0 2 3 (82404402468857) true = box12112_24_gram552_right := by decide +kernel

private def box12112_24_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram552_left.bind (run row12112Orientation.signs 23 0x94818461869061988196908691839362906281329271907186909286718381638063869090626132603292712130))).map Grid.toRows)
private def box12112_24_gram553_run0 : Option (Grid 12) := box12112_24_gram553_run0Rows.map Grid.ofRows
private theorem box12112_24_gram553_run0_eq : (box12112_24_gram552_left.bind (run row12112Orientation.signs 23 0x94818461869061988196908691839362906281329271907186909286718381638063869090626132603292712130)) = box12112_24_gram553_run0 := by decide +kernel

private theorem box12112_24_gram553_run : box12112_24_gram552_left.bind (run row12112Orientation.signs 23 0x94818461869061988196908691839362906281329271907186909286718381638063869090626132603292712130) = box12112_24_gram553_run0 :=
  box12112_24_gram553_run0_eq

def box12112_24_gram553 : Tree 12 := .close 23 0x94818461869061988196908691839362906281329271907186909286718381638063869090626132603292712130
private theorem box12112_24_gram553_checked : box12112_24_gram553.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram552_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram553_run (by decide +kernel)

private def box12112_24_gram554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram552_right.bind (run row12112Orientation.signs 5 0x82969286863292712130))).map Grid.toRows)
private def box12112_24_gram554_run0 : Option (Grid 12) := box12112_24_gram554_run0Rows.map Grid.ofRows
private theorem box12112_24_gram554_run0_eq : (box12112_24_gram552_right.bind (run row12112Orientation.signs 5 0x82969286863292712130)) = box12112_24_gram554_run0 := by decide +kernel

private theorem box12112_24_gram554_run : box12112_24_gram552_right.bind (run row12112Orientation.signs 5 0x82969286863292712130) = box12112_24_gram554_run0 :=
  box12112_24_gram554_run0_eq

def box12112_24_gram554 : Tree 12 := .close 5 0x82969286863292712130
private theorem box12112_24_gram554_checked : box12112_24_gram554.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram552_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram554_run (by decide +kernel)

def box12112_24_gram552 : Tree 12 := .split 9 0x907172859183706375217683728386328132 2 3 (82404402468857) box12112_24_gram553 box12112_24_gram554
private theorem box12112_24_gram552_checked : box12112_24_gram552.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram551_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram552_run box12112_24_gram552_left_eq box12112_24_gram552_right_eq box12112_24_gram553_checked box12112_24_gram554_checked

private def box12112_24_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram551_right.bind (run row12112Orientation.signs 6 0x726386528152653251325382))).map Grid.toRows)
private def box12112_24_gram555_run0 : Option (Grid 12) := box12112_24_gram555_run0Rows.map Grid.ofRows
private theorem box12112_24_gram555_run0_eq : (box12112_24_gram551_right.bind (run row12112Orientation.signs 6 0x726386528152653251325382)) = box12112_24_gram555_run0 := by decide +kernel

private theorem box12112_24_gram555_run : box12112_24_gram551_right.bind (run row12112Orientation.signs 6 0x726386528152653251325382) = box12112_24_gram555_run0 :=
  box12112_24_gram555_run0_eq

private def box12112_24_gram555_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram555_run0 0 0 2 3 (82404402468857) false).map Grid.toRows)
private def box12112_24_gram555_left : Option (Grid 12) := box12112_24_gram555_leftRows.map Grid.ofRows
private theorem box12112_24_gram555_left_eq : splitChild? row12112Orientation.signs box12112_24_gram555_run0 0 0 2 3 (82404402468857) false = box12112_24_gram555_left := by decide +kernel

private def box12112_24_gram555_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram555_run0 0 0 2 3 (82404402468857) true).map Grid.toRows)
private def box12112_24_gram555_right : Option (Grid 12) := box12112_24_gram555_rightRows.map Grid.ofRows
private theorem box12112_24_gram555_right_eq : splitChild? row12112Orientation.signs box12112_24_gram555_run0 0 0 2 3 (82404402468857) true = box12112_24_gram555_right := by decide +kernel

private def box12112_24_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram555_left.bind (run row12112Orientation.signs 18 0x21b7b1a5a194b563b2639182b372653271329286b276b165768372835382518286328132))).map Grid.toRows)
private def box12112_24_gram556_run0 : Option (Grid 12) := box12112_24_gram556_run0Rows.map Grid.ofRows
private theorem box12112_24_gram556_run0_eq : (box12112_24_gram555_left.bind (run row12112Orientation.signs 18 0x21b7b1a5a194b563b2639182b372653271329286b276b165768372835382518286328132)) = box12112_24_gram556_run0 := by decide +kernel

private theorem box12112_24_gram556_run : box12112_24_gram555_left.bind (run row12112Orientation.signs 18 0x21b7b1a5a194b563b2639182b372653271329286b276b165768372835382518286328132) = box12112_24_gram556_run0 :=
  box12112_24_gram556_run0_eq

def box12112_24_gram556 : Tree 12 := .close 18 0x21b7b1a5a194b563b2639182b372653271329286b276b165768372835382518286328132
private theorem box12112_24_gram556_checked : box12112_24_gram556.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram555_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram556_run (by decide +kernel)

private def box12112_24_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram555_right.bind (run row12112Orientation.signs 24 0x948184616480619881969183869293829362803284919271928672839183718380639362863281326132603292712130))).map Grid.toRows)
private def box12112_24_gram557_run0 : Option (Grid 12) := box12112_24_gram557_run0Rows.map Grid.ofRows
private theorem box12112_24_gram557_run0_eq : (box12112_24_gram555_right.bind (run row12112Orientation.signs 24 0x948184616480619881969183869293829362803284919271928672839183718380639362863281326132603292712130)) = box12112_24_gram557_run0 := by decide +kernel

private theorem box12112_24_gram557_run : box12112_24_gram555_right.bind (run row12112Orientation.signs 24 0x948184616480619881969183869293829362803284919271928672839183718380639362863281326132603292712130) = box12112_24_gram557_run0 :=
  box12112_24_gram557_run0_eq

def box12112_24_gram557 : Tree 12 := .close 24 0x948184616480619881969183869293829362803284919271928672839183718380639362863281326132603292712130
private theorem box12112_24_gram557_checked : box12112_24_gram557.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram555_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram557_run (by decide +kernel)

def box12112_24_gram555 : Tree 12 := .split 6 0x726386528152653251325382 2 3 (82404402468857) box12112_24_gram556 box12112_24_gram557
private theorem box12112_24_gram555_checked : box12112_24_gram555.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram551_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram555_run box12112_24_gram555_left_eq box12112_24_gram555_right_eq box12112_24_gram556_checked box12112_24_gram557_checked

def box12112_24_gram551 : Tree 12 := .split 4 0x8673936290626032 2 8 (-106133392324147) box12112_24_gram552 box12112_24_gram555
private theorem box12112_24_gram551_checked : box12112_24_gram551.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram550_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram551_run box12112_24_gram551_left_eq box12112_24_gram551_right_eq box12112_24_gram552_checked box12112_24_gram555_checked

private def box12112_24_gram558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram550_right.bind (run row12112Orientation.signs 4 0x9062865265326032))).map Grid.toRows)
private def box12112_24_gram558_run0 : Option (Grid 12) := box12112_24_gram558_run0Rows.map Grid.ofRows
private theorem box12112_24_gram558_run0_eq : (box12112_24_gram550_right.bind (run row12112Orientation.signs 4 0x9062865265326032)) = box12112_24_gram558_run0 := by decide +kernel

private theorem box12112_24_gram558_run : box12112_24_gram550_right.bind (run row12112Orientation.signs 4 0x9062865265326032) = box12112_24_gram558_run0 :=
  box12112_24_gram558_run0_eq

private def box12112_24_gram558_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram558_run0 0 0 2 8 (-106133392324147) false).map Grid.toRows)
private def box12112_24_gram558_left : Option (Grid 12) := box12112_24_gram558_leftRows.map Grid.ofRows
private theorem box12112_24_gram558_left_eq : splitChild? row12112Orientation.signs box12112_24_gram558_run0 0 0 2 8 (-106133392324147) false = box12112_24_gram558_left := by decide +kernel

private def box12112_24_gram558_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram558_run0 0 0 2 8 (-106133392324147) true).map Grid.toRows)
private def box12112_24_gram558_right : Option (Grid 12) := box12112_24_gram558_rightRows.map Grid.ofRows
private theorem box12112_24_gram558_right_eq : splitChild? row12112Orientation.signs box12112_24_gram558_run0 0 0 2 8 (-106133392324147) true = box12112_24_gram558_right := by decide +kernel

private def box12112_24_gram559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram558_left.bind (run row12112Orientation.signs 8 0x90719183706393627683728386328132))).map Grid.toRows)
private def box12112_24_gram559_run0 : Option (Grid 12) := box12112_24_gram559_run0Rows.map Grid.ofRows
private theorem box12112_24_gram559_run0_eq : (box12112_24_gram558_left.bind (run row12112Orientation.signs 8 0x90719183706393627683728386328132)) = box12112_24_gram559_run0 := by decide +kernel

private theorem box12112_24_gram559_run : box12112_24_gram558_left.bind (run row12112Orientation.signs 8 0x90719183706393627683728386328132) = box12112_24_gram559_run0 :=
  box12112_24_gram559_run0_eq

private def box12112_24_gram559_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram559_run0 0 0 2 3 (82404402468857) false).map Grid.toRows)
private def box12112_24_gram559_left : Option (Grid 12) := box12112_24_gram559_leftRows.map Grid.ofRows
private theorem box12112_24_gram559_left_eq : splitChild? row12112Orientation.signs box12112_24_gram559_run0 0 0 2 3 (82404402468857) false = box12112_24_gram559_left := by decide +kernel

private def box12112_24_gram559_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram559_run0 0 0 2 3 (82404402468857) true).map Grid.toRows)
private def box12112_24_gram559_right : Option (Grid 12) := box12112_24_gram559_rightRows.map Grid.ofRows
private theorem box12112_24_gram559_right_eq : splitChild? row12112Orientation.signs box12112_24_gram559_run0 0 0 2 3 (82404402468857) true = box12112_24_gram559_right := by decide +kernel

private def box12112_24_gram560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram559_left.bind (run row12112Orientation.signs 32 0x61946481869064808063849140318690918393629062439192719071928691837183816380637063936286329271869072857283906281326132603275212130))).map Grid.toRows)
private def box12112_24_gram560_run0 : Option (Grid 12) := box12112_24_gram560_run0Rows.map Grid.ofRows
private theorem box12112_24_gram560_run0_eq : (box12112_24_gram559_left.bind (run row12112Orientation.signs 32 0x61946481869064808063849140318690918393629062439192719071928691837183816380637063936286329271869072857283906281326132603275212130)) = box12112_24_gram560_run0 := by decide +kernel

private theorem box12112_24_gram560_run : box12112_24_gram559_left.bind (run row12112Orientation.signs 32 0x61946481869064808063849140318690918393629062439192719071928691837183816380637063936286329271869072857283906281326132603275212130) = box12112_24_gram560_run0 :=
  box12112_24_gram560_run0_eq

def box12112_24_gram560 : Tree 12 := .close 32 0x61946481869064808063849140318690918393629062439192719071928691837183816380637063936286329271869072857283906281326132603275212130
private theorem box12112_24_gram560_checked : box12112_24_gram560.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram559_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram560_run (by decide +kernel)

private def box12112_24_gram561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram559_right.bind (run row12112Orientation.signs 26 0x98628632927186908296928671838163806392719071903186907285728391837063936290628632813261326032927175212130))).map Grid.toRows)
private def box12112_24_gram561_run0 : Option (Grid 12) := box12112_24_gram561_run0Rows.map Grid.ofRows
private theorem box12112_24_gram561_run0_eq : (box12112_24_gram559_right.bind (run row12112Orientation.signs 26 0x98628632927186908296928671838163806392719071903186907285728391837063936290628632813261326032927175212130)) = box12112_24_gram561_run0 := by decide +kernel

private theorem box12112_24_gram561_run : box12112_24_gram559_right.bind (run row12112Orientation.signs 26 0x98628632927186908296928671838163806392719071903186907285728391837063936290628632813261326032927175212130) = box12112_24_gram561_run0 :=
  box12112_24_gram561_run0_eq

def box12112_24_gram561 : Tree 12 := .close 26 0x98628632927186908296928671838163806392719071903186907285728391837063936290628632813261326032927175212130
private theorem box12112_24_gram561_checked : box12112_24_gram561.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram559_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram561_run (by decide +kernel)

def box12112_24_gram559 : Tree 12 := .split 8 0x90719183706393627683728386328132 2 3 (82404402468857) box12112_24_gram560 box12112_24_gram561
private theorem box12112_24_gram559_checked : box12112_24_gram559.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram558_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram559_run box12112_24_gram559_left_eq box12112_24_gram559_right_eq box12112_24_gram560_checked box12112_24_gram561_checked

private def box12112_24_gram562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram558_right.bind (run row12112Orientation.signs 6 0x768386528152653251325382))).map Grid.toRows)
private def box12112_24_gram562_run0 : Option (Grid 12) := box12112_24_gram562_run0Rows.map Grid.ofRows
private theorem box12112_24_gram562_run0_eq : (box12112_24_gram558_right.bind (run row12112Orientation.signs 6 0x768386528152653251325382)) = box12112_24_gram562_run0 := by decide +kernel

private theorem box12112_24_gram562_run : box12112_24_gram558_right.bind (run row12112Orientation.signs 6 0x768386528152653251325382) = box12112_24_gram562_run0 :=
  box12112_24_gram562_run0_eq

private def box12112_24_gram562_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram562_run0 0 0 2 3 (82404402468857) false).map Grid.toRows)
private def box12112_24_gram562_left : Option (Grid 12) := box12112_24_gram562_leftRows.map Grid.ofRows
private theorem box12112_24_gram562_left_eq : splitChild? row12112Orientation.signs box12112_24_gram562_run0 0 0 2 3 (82404402468857) false = box12112_24_gram562_left := by decide +kernel

private def box12112_24_gram562_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram562_run0 0 0 2 3 (82404402468857) true).map Grid.toRows)
private def box12112_24_gram562_right : Option (Grid 12) := box12112_24_gram562_rightRows.map Grid.ofRows
private theorem box12112_24_gram562_right_eq : splitChild? row12112Orientation.signs box12112_24_gram562_run0 0 0 2 3 (82404402468857) true = box12112_24_gram562_right := by decide +kernel

private def box12112_24_gram563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram562_left.bind (run row12112Orientation.signs 11 0x61949184648391839362438184618632813261322130))).map Grid.toRows)
private def box12112_24_gram563_run0 : Option (Grid 12) := box12112_24_gram563_run0Rows.map Grid.ofRows
private theorem box12112_24_gram563_run0_eq : (box12112_24_gram562_left.bind (run row12112Orientation.signs 11 0x61949184648391839362438184618632813261322130)) = box12112_24_gram563_run0 := by decide +kernel

private theorem box12112_24_gram563_run : box12112_24_gram562_left.bind (run row12112Orientation.signs 11 0x61949184648391839362438184618632813261322130) = box12112_24_gram563_run0 :=
  box12112_24_gram563_run0_eq

def box12112_24_gram563 : Tree 12 := .close 11 0x61949184648391839362438184618632813261322130
private theorem box12112_24_gram563_checked : box12112_24_gram563.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram562_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram563_run (by decide +kernel)

private def box12112_24_gram564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram562_right.bind (run row12112Orientation.signs 32 0x21b7b1a5a194b563b263a982b3729271a251a821a1949183b263a982b3729362653271329271a2519286b276a1947683728391837263658251829362b16286328132513292712130))).map Grid.toRows)
private def box12112_24_gram564_run0 : Option (Grid 12) := box12112_24_gram564_run0Rows.map Grid.ofRows
private theorem box12112_24_gram564_run0_eq : (box12112_24_gram562_right.bind (run row12112Orientation.signs 32 0x21b7b1a5a194b563b263a982b3729271a251a821a1949183b263a982b3729362653271329271a2519286b276a1947683728391837263658251829362b16286328132513292712130)) = box12112_24_gram564_run0 := by decide +kernel

private def box12112_24_gram564_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram564_run0.bind (run row12112Orientation.signs 4 0x21b7b1a5a194b563))).map Grid.toRows)
private def box12112_24_gram564_run32 : Option (Grid 12) := box12112_24_gram564_run32Rows.map Grid.ofRows
private theorem box12112_24_gram564_run32_eq : (box12112_24_gram564_run0.bind (run row12112Orientation.signs 4 0x21b7b1a5a194b563)) = box12112_24_gram564_run32 := by decide +kernel

private theorem box12112_24_gram564_run : box12112_24_gram562_right.bind (run row12112Orientation.signs 36 0x21b7b1a5a194b563b263a982b3729271a251a821a1949183b263a982b3729362653271329271a2519286b276a1947683728391837263658251829362b16286328132513292712130) = box12112_24_gram564_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x21b7b1a5a194b563b263a982b3729271a251a821a1949183b263a982b3729362653271329271a2519286b276a1947683728391837263658251829362b16286328132513292712130 box12112_24_gram564_run0_eq (box12112_24_gram564_run32_eq)

def box12112_24_gram564 : Tree 12 := .close 36 0x21b7b1a5a194b563b263a982b3729271a251a821a1949183b263a982b3729362653271329271a2519286b276a1947683728391837263658251829362b16286328132513292712130
private theorem box12112_24_gram564_checked : box12112_24_gram564.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram562_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram564_run (by decide +kernel)

def box12112_24_gram562 : Tree 12 := .split 6 0x768386528152653251325382 2 3 (82404402468857) box12112_24_gram563 box12112_24_gram564
private theorem box12112_24_gram562_checked : box12112_24_gram562.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram558_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram562_run box12112_24_gram562_left_eq box12112_24_gram562_right_eq box12112_24_gram563_checked box12112_24_gram564_checked

def box12112_24_gram558 : Tree 12 := .split 4 0x9062865265326032 2 8 (-106133392324147) box12112_24_gram559 box12112_24_gram562
private theorem box12112_24_gram558_checked : box12112_24_gram558.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram550_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram558_run box12112_24_gram558_left_eq box12112_24_gram558_right_eq box12112_24_gram559_checked box12112_24_gram562_checked

def box12112_24_gram550 : Tree 12 := .split 4 0x9271728351322130 3 6 (7441374756564) box12112_24_gram551 box12112_24_gram558
private theorem box12112_24_gram550_checked : box12112_24_gram550.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram538_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram550_run box12112_24_gram550_left_eq box12112_24_gram550_right_eq box12112_24_gram551_checked box12112_24_gram558_checked

def box12112_24_gram538 : Tree 12 := .split 1 0x5120 2 3 (74430653756800) box12112_24_gram539 box12112_24_gram550
private theorem box12112_24_gram538_checked : box12112_24_gram538.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram537_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram538_run box12112_24_gram538_left_eq box12112_24_gram538_right_eq box12112_24_gram539_checked box12112_24_gram550_checked

private def box12112_24_gram565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram537_right.bind (run row12112Orientation.signs 1 0x5120))).map Grid.toRows)
private def box12112_24_gram565_run0 : Option (Grid 12) := box12112_24_gram565_run0Rows.map Grid.ofRows
private theorem box12112_24_gram565_run0_eq : (box12112_24_gram537_right.bind (run row12112Orientation.signs 1 0x5120)) = box12112_24_gram565_run0 := by decide +kernel

private theorem box12112_24_gram565_run : box12112_24_gram537_right.bind (run row12112Orientation.signs 1 0x5120) = box12112_24_gram565_run0 :=
  box12112_24_gram565_run0_eq

private def box12112_24_gram565_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram565_run0 0 0 2 3 (74430653756800) false).map Grid.toRows)
private def box12112_24_gram565_left : Option (Grid 12) := box12112_24_gram565_leftRows.map Grid.ofRows
private theorem box12112_24_gram565_left_eq : splitChild? row12112Orientation.signs box12112_24_gram565_run0 0 0 2 3 (74430653756800) false = box12112_24_gram565_left := by decide +kernel

private def box12112_24_gram565_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram565_run0 0 0 2 3 (74430653756800) true).map Grid.toRows)
private def box12112_24_gram565_right : Option (Grid 12) := box12112_24_gram565_rightRows.map Grid.ofRows
private theorem box12112_24_gram565_right_eq : splitChild? row12112Orientation.signs box12112_24_gram565_run0 0 0 2 3 (74430653756800) true = box12112_24_gram565_right := by decide +kernel

private def box12112_24_gram566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram565_left.bind (run row12112Orientation.signs 15 0x432143984285936284618632927142107283726386526532813261322130))).map Grid.toRows)
private def box12112_24_gram566_run0 : Option (Grid 12) := box12112_24_gram566_run0Rows.map Grid.ofRows
private theorem box12112_24_gram566_run0_eq : (box12112_24_gram565_left.bind (run row12112Orientation.signs 15 0x432143984285936284618632927142107283726386526532813261322130)) = box12112_24_gram566_run0 := by decide +kernel

private theorem box12112_24_gram566_run : box12112_24_gram565_left.bind (run row12112Orientation.signs 15 0x432143984285936284618632927142107283726386526532813261322130) = box12112_24_gram566_run0 :=
  box12112_24_gram566_run0_eq

def box12112_24_gram566 : Tree 12 := .close 15 0x432143984285936284618632927142107283726386526532813261322130
private theorem box12112_24_gram566_checked : box12112_24_gram566.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram565_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram566_run (by decide +kernel)

private def box12112_24_gram567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram565_right.bind (run row12112Orientation.signs 14 0xb263b3728673b263b37276327283728142107283b263b16281322130))).map Grid.toRows)
private def box12112_24_gram567_run0 : Option (Grid 12) := box12112_24_gram567_run0Rows.map Grid.ofRows
private theorem box12112_24_gram567_run0_eq : (box12112_24_gram565_right.bind (run row12112Orientation.signs 14 0xb263b3728673b263b37276327283728142107283b263b16281322130)) = box12112_24_gram567_run0 := by decide +kernel

private theorem box12112_24_gram567_run : box12112_24_gram565_right.bind (run row12112Orientation.signs 14 0xb263b3728673b263b37276327283728142107283b263b16281322130) = box12112_24_gram567_run0 :=
  box12112_24_gram567_run0_eq

private def box12112_24_gram567_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram567_run0 0 0 3 6 (7441374756564) false).map Grid.toRows)
private def box12112_24_gram567_left : Option (Grid 12) := box12112_24_gram567_leftRows.map Grid.ofRows
private theorem box12112_24_gram567_left_eq : splitChild? row12112Orientation.signs box12112_24_gram567_run0 0 0 3 6 (7441374756564) false = box12112_24_gram567_left := by decide +kernel

private def box12112_24_gram567_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram567_run0 0 0 3 6 (7441374756564) true).map Grid.toRows)
private def box12112_24_gram567_right : Option (Grid 12) := box12112_24_gram567_rightRows.map Grid.ofRows
private theorem box12112_24_gram567_right_eq : splitChild? row12112Orientation.signs box12112_24_gram567_run0 0 0 3 6 (7441374756564) true = box12112_24_gram567_right := by decide +kernel

private def box12112_24_gram568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram567_left.bind (run row12112Orientation.signs 1 0x6132))).map Grid.toRows)
private def box12112_24_gram568_run0 : Option (Grid 12) := box12112_24_gram568_run0Rows.map Grid.ofRows
private theorem box12112_24_gram568_run0_eq : (box12112_24_gram567_left.bind (run row12112Orientation.signs 1 0x6132)) = box12112_24_gram568_run0 := by decide +kernel

private theorem box12112_24_gram568_run : box12112_24_gram567_left.bind (run row12112Orientation.signs 1 0x6132) = box12112_24_gram568_run0 :=
  box12112_24_gram568_run0_eq

private def box12112_24_gram568_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram568_run0 0 0 2 8 (-83406183512807) false).map Grid.toRows)
private def box12112_24_gram568_left : Option (Grid 12) := box12112_24_gram568_leftRows.map Grid.ofRows
private theorem box12112_24_gram568_left_eq : splitChild? row12112Orientation.signs box12112_24_gram568_run0 0 0 2 8 (-83406183512807) false = box12112_24_gram568_left := by decide +kernel

private def box12112_24_gram568_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram568_run0 0 0 2 8 (-83406183512807) true).map Grid.toRows)
private def box12112_24_gram568_right : Option (Grid 12) := box12112_24_gram568_rightRows.map Grid.ofRows
private theorem box12112_24_gram568_right_eq : splitChild? row12112Orientation.signs box12112_24_gram568_run0 0 0 2 8 (-83406183512807) true = box12112_24_gram568_right := by decide +kernel

private def box12112_24_gram569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram568_left.bind (run row12112Orientation.signs 7 0xb263b372b263b372b263b3727283))).map Grid.toRows)
private def box12112_24_gram569_run0 : Option (Grid 12) := box12112_24_gram569_run0Rows.map Grid.ofRows
private theorem box12112_24_gram569_run0_eq : (box12112_24_gram568_left.bind (run row12112Orientation.signs 7 0xb263b372b263b372b263b3727283)) = box12112_24_gram569_run0 := by decide +kernel

private theorem box12112_24_gram569_run : box12112_24_gram568_left.bind (run row12112Orientation.signs 7 0xb263b372b263b372b263b3727283) = box12112_24_gram569_run0 :=
  box12112_24_gram569_run0_eq

private def box12112_24_gram569_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram569_run0 0 0 2 3 (82404402468857) false).map Grid.toRows)
private def box12112_24_gram569_left : Option (Grid 12) := box12112_24_gram569_leftRows.map Grid.ofRows
private theorem box12112_24_gram569_left_eq : splitChild? row12112Orientation.signs box12112_24_gram569_run0 0 0 2 3 (82404402468857) false = box12112_24_gram569_left := by decide +kernel

private def box12112_24_gram569_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram569_run0 0 0 2 3 (82404402468857) true).map Grid.toRows)
private def box12112_24_gram569_right : Option (Grid 12) := box12112_24_gram569_rightRows.map Grid.ofRows
private theorem box12112_24_gram569_right_eq : splitChild? row12112Orientation.signs box12112_24_gram569_run0 0 0 2 3 (82404402468857) true = box12112_24_gram569_right := by decide +kernel

private def box12112_24_gram570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram569_left.bind (run row12112Orientation.signs 18 0x21b7b1a5a19472837183b563b2636582538291825182b37286326532b132813251322130))).map Grid.toRows)
private def box12112_24_gram570_run0 : Option (Grid 12) := box12112_24_gram570_run0Rows.map Grid.ofRows
private theorem box12112_24_gram570_run0_eq : (box12112_24_gram569_left.bind (run row12112Orientation.signs 18 0x21b7b1a5a19472837183b563b2636582538291825182b37286326532b132813251322130)) = box12112_24_gram570_run0 := by decide +kernel

private theorem box12112_24_gram570_run : box12112_24_gram569_left.bind (run row12112Orientation.signs 18 0x21b7b1a5a19472837183b563b2636582538291825182b37286326532b132813251322130) = box12112_24_gram570_run0 :=
  box12112_24_gram570_run0_eq

def box12112_24_gram570 : Tree 12 := .close 18 0x21b7b1a5a19472837183b563b2636582538291825182b37286326532b132813251322130
private theorem box12112_24_gram570_checked : box12112_24_gram570.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram569_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram570_run (by decide +kernel)

private def box12112_24_gram571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram569_right.bind (run row12112Orientation.signs 14 0x91848453438184615461658253829182518286328132613251322130))).map Grid.toRows)
private def box12112_24_gram571_run0 : Option (Grid 12) := box12112_24_gram571_run0Rows.map Grid.ofRows
private theorem box12112_24_gram571_run0_eq : (box12112_24_gram569_right.bind (run row12112Orientation.signs 14 0x91848453438184615461658253829182518286328132613251322130)) = box12112_24_gram571_run0 := by decide +kernel

private theorem box12112_24_gram571_run : box12112_24_gram569_right.bind (run row12112Orientation.signs 14 0x91848453438184615461658253829182518286328132613251322130) = box12112_24_gram571_run0 :=
  box12112_24_gram571_run0_eq

def box12112_24_gram571 : Tree 12 := .close 14 0x91848453438184615461658253829182518286328132613251322130
private theorem box12112_24_gram571_checked : box12112_24_gram571.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram569_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram571_run (by decide +kernel)

def box12112_24_gram569 : Tree 12 := .split 7 0xb263b372b263b372b263b3727283 2 3 (82404402468857) box12112_24_gram570 box12112_24_gram571
private theorem box12112_24_gram569_checked : box12112_24_gram569.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram568_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram569_run box12112_24_gram569_left_eq box12112_24_gram569_right_eq box12112_24_gram570_checked box12112_24_gram571_checked

private def box12112_24_gram572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram568_right.bind (run row12112Orientation.signs 9 0x619491846483918243818421428586328132))).map Grid.toRows)
private def box12112_24_gram572_run0 : Option (Grid 12) := box12112_24_gram572_run0Rows.map Grid.ofRows
private theorem box12112_24_gram572_run0_eq : (box12112_24_gram568_right.bind (run row12112Orientation.signs 9 0x619491846483918243818421428586328132)) = box12112_24_gram572_run0 := by decide +kernel

private theorem box12112_24_gram572_run : box12112_24_gram568_right.bind (run row12112Orientation.signs 9 0x619491846483918243818421428586328132) = box12112_24_gram572_run0 :=
  box12112_24_gram572_run0_eq

def box12112_24_gram572 : Tree 12 := .close 9 0x619491846483918243818421428586328132
private theorem box12112_24_gram572_checked : box12112_24_gram572.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram568_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram572_run (by decide +kernel)

def box12112_24_gram568 : Tree 12 := .split 1 0x6132 2 8 (-83406183512807) box12112_24_gram569 box12112_24_gram572
private theorem box12112_24_gram568_checked : box12112_24_gram568.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram567_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram568_run box12112_24_gram568_left_eq box12112_24_gram568_right_eq box12112_24_gram569_checked box12112_24_gram572_checked

private def box12112_24_gram573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram567_right.bind (run row12112Orientation.signs 2 0xb3728632))).map Grid.toRows)
private def box12112_24_gram573_run0 : Option (Grid 12) := box12112_24_gram573_run0Rows.map Grid.ofRows
private theorem box12112_24_gram573_run0_eq : (box12112_24_gram567_right.bind (run row12112Orientation.signs 2 0xb3728632)) = box12112_24_gram573_run0 := by decide +kernel

private theorem box12112_24_gram573_run : box12112_24_gram567_right.bind (run row12112Orientation.signs 2 0xb3728632) = box12112_24_gram573_run0 :=
  box12112_24_gram573_run0_eq

private def box12112_24_gram573_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram573_run0 0 0 2 8 (-83406183512807) false).map Grid.toRows)
private def box12112_24_gram573_left : Option (Grid 12) := box12112_24_gram573_leftRows.map Grid.ofRows
private theorem box12112_24_gram573_left_eq : splitChild? row12112Orientation.signs box12112_24_gram573_run0 0 0 2 8 (-83406183512807) false = box12112_24_gram573_left := by decide +kernel

private def box12112_24_gram573_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram573_run0 0 0 2 8 (-83406183512807) true).map Grid.toRows)
private def box12112_24_gram573_right : Option (Grid 12) := box12112_24_gram573_rightRows.map Grid.ofRows
private theorem box12112_24_gram573_right_eq : splitChild? row12112Orientation.signs box12112_24_gram573_run0 0 0 2 8 (-83406183512807) true = box12112_24_gram573_right := by decide +kernel

private def box12112_24_gram574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram573_left.bind (run row12112Orientation.signs 31 0xb387a285b873b387a8b5b873b863b563b263b387b873b863b387b873b863b387b873b863b387b873b387b873b863b387b873b86365825382518265328132))).map Grid.toRows)
private def box12112_24_gram574_run0 : Option (Grid 12) := box12112_24_gram574_run0Rows.map Grid.ofRows
private theorem box12112_24_gram574_run0_eq : (box12112_24_gram573_left.bind (run row12112Orientation.signs 31 0xb387a285b873b387a8b5b873b863b563b263b387b873b863b387b873b863b387b873b863b387b873b387b873b863b387b873b86365825382518265328132)) = box12112_24_gram574_run0 := by decide +kernel

private theorem box12112_24_gram574_run : box12112_24_gram573_left.bind (run row12112Orientation.signs 31 0xb387a285b873b387a8b5b873b863b563b263b387b873b863b387b873b863b387b873b863b387b873b387b873b863b387b873b86365825382518265328132) = box12112_24_gram574_run0 :=
  box12112_24_gram574_run0_eq

private def box12112_24_gram574_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram574_run0 0 0 2 3 (82404402468857) false).map Grid.toRows)
private def box12112_24_gram574_left : Option (Grid 12) := box12112_24_gram574_leftRows.map Grid.ofRows
private theorem box12112_24_gram574_left_eq : splitChild? row12112Orientation.signs box12112_24_gram574_run0 0 0 2 3 (82404402468857) false = box12112_24_gram574_left := by decide +kernel

private def box12112_24_gram574_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram574_run0 0 0 2 3 (82404402468857) true).map Grid.toRows)
private def box12112_24_gram574_right : Option (Grid 12) := box12112_24_gram574_rightRows.map Grid.ofRows
private theorem box12112_24_gram574_right_eq : splitChild? row12112Orientation.signs box12112_24_gram574_run0 0 0 2 3 (82404402468857) true = box12112_24_gram574_right := by decide +kernel

private def box12112_24_gram575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram574_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a19472837183b56365825382918251828632813251322130))).map Grid.toRows)
private def box12112_24_gram575_run0 : Option (Grid 12) := box12112_24_gram575_run0Rows.map Grid.ofRows
private theorem box12112_24_gram575_run0_eq : (box12112_24_gram574_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a19472837183b56365825382918251828632813251322130)) = box12112_24_gram575_run0 := by decide +kernel

private theorem box12112_24_gram575_run : box12112_24_gram574_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a19472837183b56365825382918251828632813251322130) = box12112_24_gram575_run0 :=
  box12112_24_gram575_run0_eq

def box12112_24_gram575 : Tree 12 := .close 14 0x21b7b1a5a19472837183b56365825382918251828632813251322130
private theorem box12112_24_gram575_checked : box12112_24_gram575.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram574_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram575_run (by decide +kernel)

private def box12112_24_gram576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram574_right.bind (run row12112Orientation.signs 25 0xa1545483a1b2a152a2b1438184615461a25151baa1b5b1a5a194b563538291825182a1526532b132813261325132a2512130))).map Grid.toRows)
private def box12112_24_gram576_run0 : Option (Grid 12) := box12112_24_gram576_run0Rows.map Grid.ofRows
private theorem box12112_24_gram576_run0_eq : (box12112_24_gram574_right.bind (run row12112Orientation.signs 25 0xa1545483a1b2a152a2b1438184615461a25151baa1b5b1a5a194b563538291825182a1526532b132813261325132a2512130)) = box12112_24_gram576_run0 := by decide +kernel

private theorem box12112_24_gram576_run : box12112_24_gram574_right.bind (run row12112Orientation.signs 25 0xa1545483a1b2a152a2b1438184615461a25151baa1b5b1a5a194b563538291825182a1526532b132813261325132a2512130) = box12112_24_gram576_run0 :=
  box12112_24_gram576_run0_eq

def box12112_24_gram576 : Tree 12 := .close 25 0xa1545483a1b2a152a2b1438184615461a25151baa1b5b1a5a194b563538291825182a1526532b132813261325132a2512130
private theorem box12112_24_gram576_checked : box12112_24_gram576.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram574_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram576_run (by decide +kernel)

def box12112_24_gram574 : Tree 12 := .split 31 0xb387a285b873b387a8b5b873b863b563b263b387b873b863b387b873b863b387b873b863b387b873b387b873b863b387b873b86365825382518265328132 2 3 (82404402468857) box12112_24_gram575 box12112_24_gram576
private theorem box12112_24_gram574_checked : box12112_24_gram574.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram573_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram574_run box12112_24_gram574_left_eq box12112_24_gram574_right_eq box12112_24_gram575_checked box12112_24_gram576_checked

private def box12112_24_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram573_right.bind (run row12112Orientation.signs 17 0x80948063908260829062408184219286428584658163806365826182608286328132))).map Grid.toRows)
private def box12112_24_gram577_run0 : Option (Grid 12) := box12112_24_gram577_run0Rows.map Grid.ofRows
private theorem box12112_24_gram577_run0_eq : (box12112_24_gram573_right.bind (run row12112Orientation.signs 17 0x80948063908260829062408184219286428584658163806365826182608286328132)) = box12112_24_gram577_run0 := by decide +kernel

private theorem box12112_24_gram577_run : box12112_24_gram573_right.bind (run row12112Orientation.signs 17 0x80948063908260829062408184219286428584658163806365826182608286328132) = box12112_24_gram577_run0 :=
  box12112_24_gram577_run0_eq

def box12112_24_gram577 : Tree 12 := .close 17 0x80948063908260829062408184219286428584658163806365826182608286328132
private theorem box12112_24_gram577_checked : box12112_24_gram577.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram573_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram577_run (by decide +kernel)

def box12112_24_gram573 : Tree 12 := .split 2 0xb3728632 2 8 (-83406183512807) box12112_24_gram574 box12112_24_gram577
private theorem box12112_24_gram573_checked : box12112_24_gram573.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram567_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram573_run box12112_24_gram573_left_eq box12112_24_gram573_right_eq box12112_24_gram574_checked box12112_24_gram577_checked

def box12112_24_gram567 : Tree 12 := .split 14 0xb263b3728673b263b37276327283728142107283b263b16281322130 3 6 (7441374756564) box12112_24_gram568 box12112_24_gram573
private theorem box12112_24_gram567_checked : box12112_24_gram567.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram565_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram567_run box12112_24_gram567_left_eq box12112_24_gram567_right_eq box12112_24_gram568_checked box12112_24_gram573_checked

def box12112_24_gram565 : Tree 12 := .split 1 0x5120 2 3 (74430653756800) box12112_24_gram566 box12112_24_gram567
private theorem box12112_24_gram565_checked : box12112_24_gram565.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram537_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram565_run box12112_24_gram565_left_eq box12112_24_gram565_right_eq box12112_24_gram566_checked box12112_24_gram567_checked

def box12112_24_gram537 : Tree 12 := .split 1 0x5063 2 8 (-94769787918477) box12112_24_gram538 box12112_24_gram565
theorem box12112_24_gram537_checked : box12112_24_gram537.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram491_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram537_run box12112_24_gram537_left_eq box12112_24_gram537_right_eq box12112_24_gram538_checked box12112_24_gram565_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
