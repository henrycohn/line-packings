module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.Bounds

/-! # Gram checks for row 12112 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_27_gram308_run : box12112_27_gram278_right.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram278_right :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram278_right

private def box12112_27_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram278_right 0 0 2 3 (40611498548930) false).map Grid.toRows)
private def box12112_27_gram308_left : Option (Grid 12) := box12112_27_gram308_leftRows.map Grid.ofRows
private theorem box12112_27_gram308_left_eq : splitChild? row12112Orientation.signs box12112_27_gram278_right 0 0 2 3 (40611498548930) false = box12112_27_gram308_left := by decide +kernel

private def box12112_27_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram278_right 0 0 2 3 (40611498548930) true).map Grid.toRows)
private def box12112_27_gram308_right : Option (Grid 12) := box12112_27_gram308_rightRows.map Grid.ofRows
private theorem box12112_27_gram308_right_eq : splitChild? row12112Orientation.signs box12112_27_gram278_right 0 0 2 3 (40611498548930) true = box12112_27_gram308_right := by decide +kernel

private def box12112_27_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram308_left.bind (run row12112Orientation.signs 28 0xa38576b3b873b3725386a8b5b873b863b563b263b3726532b263b37281325386b276b1657683728372638163863276838652653261322130))).map Grid.toRows)
private def box12112_27_gram309_run0 : Option (Grid 12) := box12112_27_gram309_run0Rows.map Grid.ofRows
private theorem box12112_27_gram309_run0_eq : (box12112_27_gram308_left.bind (run row12112Orientation.signs 28 0xa38576b3b873b3725386a8b5b873b863b563b263b3726532b263b37281325386b276b1657683728372638163863276838652653261322130)) = box12112_27_gram309_run0 := by decide +kernel

private theorem box12112_27_gram309_run : box12112_27_gram308_left.bind (run row12112Orientation.signs 28 0xa38576b3b873b3725386a8b5b873b863b563b263b3726532b263b37281325386b276b1657683728372638163863276838652653261322130) = box12112_27_gram309_run0 :=
  box12112_27_gram309_run0_eq

private def box12112_27_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram309_run0 0 0 3 6 (8754010218727) false).map Grid.toRows)
private def box12112_27_gram309_left : Option (Grid 12) := box12112_27_gram309_leftRows.map Grid.ofRows
private theorem box12112_27_gram309_left_eq : splitChild? row12112Orientation.signs box12112_27_gram309_run0 0 0 3 6 (8754010218727) false = box12112_27_gram309_left := by decide +kernel

private def box12112_27_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram309_run0 0 0 3 6 (8754010218727) true).map Grid.toRows)
private def box12112_27_gram309_right : Option (Grid 12) := box12112_27_gram309_rightRows.map Grid.ofRows
private theorem box12112_27_gram309_right_eq : splitChild? row12112Orientation.signs box12112_27_gram309_run0 0 0 3 6 (8754010218727) true = box12112_27_gram309_right := by decide +kernel

private def box12112_27_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram309_left.bind (run row12112Orientation.signs 32 0x51baa1b8a186a8b5b1a5a6b3b873b5635163a653b372b8326532b13251325386a186a8b5a3b5a6b3b873b563b2637263a653b372b83265325386a3b5a36576b3b563b263816365326132))).map Grid.toRows)
private def box12112_27_gram310_run0 : Option (Grid 12) := box12112_27_gram310_run0Rows.map Grid.ofRows
private theorem box12112_27_gram310_run0_eq : (box12112_27_gram309_left.bind (run row12112Orientation.signs 32 0x51baa1b8a186a8b5b1a5a6b3b873b5635163a653b372b8326532b13251325386a186a8b5a3b5a6b3b873b563b2637263a653b372b83265325386a3b5a36576b3b563b263816365326132)) = box12112_27_gram310_run0 := by decide +kernel

private def box12112_27_gram310_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram310_run0.bind (run row12112Orientation.signs 5 0x51baa1b8a186a8b5b1a5))).map Grid.toRows)
private def box12112_27_gram310_run32 : Option (Grid 12) := box12112_27_gram310_run32Rows.map Grid.ofRows
private theorem box12112_27_gram310_run32_eq : (box12112_27_gram310_run0.bind (run row12112Orientation.signs 5 0x51baa1b8a186a8b5b1a5)) = box12112_27_gram310_run32 := by decide +kernel

private theorem box12112_27_gram310_run : box12112_27_gram309_left.bind (run row12112Orientation.signs 37 0x51baa1b8a186a8b5b1a5a6b3b873b5635163a653b372b8326532b13251325386a186a8b5a3b5a6b3b873b563b2637263a653b372b83265325386a3b5a36576b3b563b263816365326132) = box12112_27_gram310_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0x51baa1b8a186a8b5b1a5a6b3b873b5635163a653b372b8326532b13251325386a186a8b5a3b5a6b3b873b563b2637263a653b372b83265325386a3b5a36576b3b563b263816365326132 box12112_27_gram310_run0_eq (box12112_27_gram310_run32_eq)

def box12112_27_gram310 : Tree 12 := .close 37 0x51baa1b8a186a8b5b1a5a6b3b873b5635163a653b372b8326532b13251325386a186a8b5a3b5a6b3b873b563b2637263a653b372b83265325386a3b5a36576b3b563b263816365326132
private theorem box12112_27_gram310_checked : box12112_27_gram310.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram309_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram310_run (by decide +kernel)

private def box12112_27_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram309_right.bind (run row12112Orientation.signs 24 0x51baa1b8a186a8b5b1a5b873b563a653b372a152b8326532b1325132a2b85386a8b5a3b5b563b2637263516386326532))).map Grid.toRows)
private def box12112_27_gram311_run0 : Option (Grid 12) := box12112_27_gram311_run0Rows.map Grid.ofRows
private theorem box12112_27_gram311_run0_eq : (box12112_27_gram309_right.bind (run row12112Orientation.signs 24 0x51baa1b8a186a8b5b1a5b873b563a653b372a152b8326532b1325132a2b85386a8b5a3b5b563b2637263516386326532)) = box12112_27_gram311_run0 := by decide +kernel

private theorem box12112_27_gram311_run : box12112_27_gram309_right.bind (run row12112Orientation.signs 24 0x51baa1b8a186a8b5b1a5b873b563a653b372a152b8326532b1325132a2b85386a8b5a3b5b563b2637263516386326532) = box12112_27_gram311_run0 :=
  box12112_27_gram311_run0_eq

def box12112_27_gram311 : Tree 12 := .close 24 0x51baa1b8a186a8b5b1a5b873b563a653b372a152b8326532b1325132a2b85386a8b5a3b5b563b2637263516386326532
private theorem box12112_27_gram311_checked : box12112_27_gram311.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram309_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram311_run (by decide +kernel)

def box12112_27_gram309 : Tree 12 := .split 28 0xa38576b3b873b3725386a8b5b873b863b563b263b3726532b263b37281325386b276b1657683728372638163863276838652653261322130 3 6 (8754010218727) box12112_27_gram310 box12112_27_gram311
private theorem box12112_27_gram309_checked : box12112_27_gram309.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram308_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram309_run box12112_27_gram309_left_eq box12112_27_gram309_right_eq box12112_27_gram310_checked box12112_27_gram311_checked

private def box12112_27_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram308_right.bind (run row12112Orientation.signs 5 0xb1628652653261322130))).map Grid.toRows)
private def box12112_27_gram312_run0 : Option (Grid 12) := box12112_27_gram312_run0Rows.map Grid.ofRows
private theorem box12112_27_gram312_run0_eq : (box12112_27_gram308_right.bind (run row12112Orientation.signs 5 0xb1628652653261322130)) = box12112_27_gram312_run0 := by decide +kernel

private theorem box12112_27_gram312_run : box12112_27_gram308_right.bind (run row12112Orientation.signs 5 0xb1628652653261322130) = box12112_27_gram312_run0 :=
  box12112_27_gram312_run0_eq

private def box12112_27_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram312_run0 0 0 3 6 (8754010218727) false).map Grid.toRows)
private def box12112_27_gram312_left : Option (Grid 12) := box12112_27_gram312_leftRows.map Grid.ofRows
private theorem box12112_27_gram312_left_eq : splitChild? row12112Orientation.signs box12112_27_gram312_run0 0 0 3 6 (8754010218727) false = box12112_27_gram312_left := by decide +kernel

private def box12112_27_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram312_run0 0 0 3 6 (8754010218727) true).map Grid.toRows)
private def box12112_27_gram312_right : Option (Grid 12) := box12112_27_gram312_rightRows.map Grid.ofRows
private theorem box12112_27_gram312_right_eq : splitChild? row12112Orientation.signs box12112_27_gram312_run0 0 0 3 6 (8754010218727) true = box12112_27_gram312_right := by decide +kernel

private def box12112_27_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram312_left.bind (run row12112Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12112_27_gram313_run0 : Option (Grid 12) := box12112_27_gram313_run0Rows.map Grid.ofRows
private theorem box12112_27_gram313_run0_eq : (box12112_27_gram312_left.bind (run row12112Orientation.signs 1 0x7263)) = box12112_27_gram313_run0 := by decide +kernel

private theorem box12112_27_gram313_run : box12112_27_gram312_left.bind (run row12112Orientation.signs 1 0x7263) = box12112_27_gram313_run0 :=
  box12112_27_gram313_run0_eq

private def box12112_27_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram313_run0 0 0 2 8 (-129890654105475) false).map Grid.toRows)
private def box12112_27_gram313_left : Option (Grid 12) := box12112_27_gram313_leftRows.map Grid.ofRows
private theorem box12112_27_gram313_left_eq : splitChild? row12112Orientation.signs box12112_27_gram313_run0 0 0 2 8 (-129890654105475) false = box12112_27_gram313_left := by decide +kernel

private def box12112_27_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram313_run0 0 0 2 8 (-129890654105475) true).map Grid.toRows)
private def box12112_27_gram313_right : Option (Grid 12) := box12112_27_gram313_rightRows.map Grid.ofRows
private theorem box12112_27_gram313_right_eq : splitChild? row12112Orientation.signs box12112_27_gram313_run0 0 0 2 8 (-129890654105475) true = box12112_27_gram313_right := by decide +kernel

private def box12112_27_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram313_left.bind (run row12112Orientation.signs 25 0xa8b5a285b873b563b263b372a8b5b873b563b263b372b263b372b263b37271327283b26372636532b3767683816353828632))).map Grid.toRows)
private def box12112_27_gram314_run0 : Option (Grid 12) := box12112_27_gram314_run0Rows.map Grid.ofRows
private theorem box12112_27_gram314_run0_eq : (box12112_27_gram313_left.bind (run row12112Orientation.signs 25 0xa8b5a285b873b563b263b372a8b5b873b563b263b372b263b372b263b37271327283b26372636532b3767683816353828632)) = box12112_27_gram314_run0 := by decide +kernel

private theorem box12112_27_gram314_run : box12112_27_gram313_left.bind (run row12112Orientation.signs 25 0xa8b5a285b873b563b263b372a8b5b873b563b263b372b263b372b263b37271327283b26372636532b3767683816353828632) = box12112_27_gram314_run0 :=
  box12112_27_gram314_run0_eq

private def box12112_27_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram314_run0 0 0 2 3 (46802205454293) false).map Grid.toRows)
private def box12112_27_gram314_left : Option (Grid 12) := box12112_27_gram314_leftRows.map Grid.ofRows
private theorem box12112_27_gram314_left_eq : splitChild? row12112Orientation.signs box12112_27_gram314_run0 0 0 2 3 (46802205454293) false = box12112_27_gram314_left := by decide +kernel

private def box12112_27_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram314_run0 0 0 2 3 (46802205454293) true).map Grid.toRows)
private def box12112_27_gram314_right : Option (Grid 12) := box12112_27_gram314_rightRows.map Grid.ofRows
private theorem box12112_27_gram314_right_eq : splitChild? row12112Orientation.signs box12112_27_gram314_run0 0 0 2 3 (46802205454293) true = box12112_27_gram314_right := by decide +kernel

private def box12112_27_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram314_left.bind (run row12112Orientation.signs 25 0x543254b142b154616451425154ba51bab1a5a1949183b563b2635382a1825182b37293626532b13281326132513292712130))).map Grid.toRows)
private def box12112_27_gram315_run0 : Option (Grid 12) := box12112_27_gram315_run0Rows.map Grid.ofRows
private theorem box12112_27_gram315_run0_eq : (box12112_27_gram314_left.bind (run row12112Orientation.signs 25 0x543254b142b154616451425154ba51bab1a5a1949183b563b2635382a1825182b37293626532b13281326132513292712130)) = box12112_27_gram315_run0 := by decide +kernel

private theorem box12112_27_gram315_run : box12112_27_gram314_left.bind (run row12112Orientation.signs 25 0x543254b142b154616451425154ba51bab1a5a1949183b563b2635382a1825182b37293626532b13281326132513292712130) = box12112_27_gram315_run0 :=
  box12112_27_gram315_run0_eq

def box12112_27_gram315 : Tree 12 := .close 25 0x543254b142b154616451425154ba51bab1a5a1949183b563b2635382a1825182b37293626532b13281326132513292712130
private theorem box12112_27_gram315_checked : box12112_27_gram315.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram314_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram315_run (by decide +kernel)

private def box12112_27_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram314_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130))).map Grid.toRows)
private def box12112_27_gram316_run0 : Option (Grid 12) := box12112_27_gram316_run0Rows.map Grid.ofRows
private theorem box12112_27_gram316_run0_eq : (box12112_27_gram314_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130)) = box12112_27_gram316_run0 := by decide +kernel

private theorem box12112_27_gram316_run : box12112_27_gram314_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130) = box12112_27_gram316_run0 :=
  box12112_27_gram316_run0_eq

def box12112_27_gram316 : Tree 12 := .close 9 0xb1a5a19491839362b1328132513292712130
private theorem box12112_27_gram316_checked : box12112_27_gram316.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram314_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram316_run (by decide +kernel)

def box12112_27_gram314 : Tree 12 := .split 25 0xa8b5a285b873b563b263b372a8b5b873b563b263b372b263b372b263b37271327283b26372636532b3767683816353828632 2 3 (46802205454293) box12112_27_gram315 box12112_27_gram316
private theorem box12112_27_gram314_checked : box12112_27_gram314.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram313_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram314_run box12112_27_gram314_left_eq box12112_27_gram314_right_eq box12112_27_gram315_checked box12112_27_gram316_checked

private def box12112_27_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram313_right.bind (run row12112Orientation.signs 23 0x51bab1a5b563b372a1526532b1325132a2b85386a8b5b873b863b563b263b3726532b263b372b276768372838632))).map Grid.toRows)
private def box12112_27_gram317_run0 : Option (Grid 12) := box12112_27_gram317_run0Rows.map Grid.ofRows
private theorem box12112_27_gram317_run0_eq : (box12112_27_gram313_right.bind (run row12112Orientation.signs 23 0x51bab1a5b563b372a1526532b1325132a2b85386a8b5b873b863b563b263b3726532b263b372b276768372838632)) = box12112_27_gram317_run0 := by decide +kernel

private theorem box12112_27_gram317_run : box12112_27_gram313_right.bind (run row12112Orientation.signs 23 0x51bab1a5b563b372a1526532b1325132a2b85386a8b5b873b863b563b263b3726532b263b372b276768372838632) = box12112_27_gram317_run0 :=
  box12112_27_gram317_run0_eq

def box12112_27_gram317 : Tree 12 := .close 23 0x51bab1a5b563b372a1526532b1325132a2b85386a8b5b873b863b563b263b3726532b263b372b276768372838632
private theorem box12112_27_gram317_checked : box12112_27_gram317.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram313_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram317_run (by decide +kernel)

def box12112_27_gram313 : Tree 12 := .split 1 0x7263 2 8 (-129890654105475) box12112_27_gram314 box12112_27_gram317
private theorem box12112_27_gram313_checked : box12112_27_gram313.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram312_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram313_run box12112_27_gram313_left_eq box12112_27_gram313_right_eq box12112_27_gram314_checked box12112_27_gram317_checked

private def box12112_27_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram312_right.bind (run row12112Orientation.signs 6 0x728575637683865265326032))).map Grid.toRows)
private def box12112_27_gram318_run0 : Option (Grid 12) := box12112_27_gram318_run0Rows.map Grid.ofRows
private theorem box12112_27_gram318_run0_eq : (box12112_27_gram312_right.bind (run row12112Orientation.signs 6 0x728575637683865265326032)) = box12112_27_gram318_run0 := by decide +kernel

private theorem box12112_27_gram318_run : box12112_27_gram312_right.bind (run row12112Orientation.signs 6 0x728575637683865265326032) = box12112_27_gram318_run0 :=
  box12112_27_gram318_run0_eq

private def box12112_27_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram318_run0 0 0 2 8 (-129890654105475) false).map Grid.toRows)
private def box12112_27_gram318_left : Option (Grid 12) := box12112_27_gram318_leftRows.map Grid.ofRows
private theorem box12112_27_gram318_left_eq : splitChild? row12112Orientation.signs box12112_27_gram318_run0 0 0 2 8 (-129890654105475) false = box12112_27_gram318_left := by decide +kernel

private def box12112_27_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram318_run0 0 0 2 8 (-129890654105475) true).map Grid.toRows)
private def box12112_27_gram318_right : Option (Grid 12) := box12112_27_gram318_rightRows.map Grid.ofRows
private theorem box12112_27_gram318_right_eq : splitChild? row12112Orientation.signs box12112_27_gram318_run0 0 0 2 8 (-129890654105475) true = box12112_27_gram318_right := by decide +kernel

private def box12112_27_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram318_left.bind (run row12112Orientation.signs 21 0xa8b5a285b873b372a8b5b873b563b263b372b263b372b263b372b2637132b37676837283816353828632))).map Grid.toRows)
private def box12112_27_gram319_run0 : Option (Grid 12) := box12112_27_gram319_run0Rows.map Grid.ofRows
private theorem box12112_27_gram319_run0_eq : (box12112_27_gram318_left.bind (run row12112Orientation.signs 21 0xa8b5a285b873b372a8b5b873b563b263b372b263b372b263b372b2637132b37676837283816353828632)) = box12112_27_gram319_run0 := by decide +kernel

private theorem box12112_27_gram319_run : box12112_27_gram318_left.bind (run row12112Orientation.signs 21 0xa8b5a285b873b372a8b5b873b563b263b372b263b372b263b372b2637132b37676837283816353828632) = box12112_27_gram319_run0 :=
  box12112_27_gram319_run0_eq

private def box12112_27_gram319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram319_run0 0 0 2 3 (46802205454293) false).map Grid.toRows)
private def box12112_27_gram319_left : Option (Grid 12) := box12112_27_gram319_leftRows.map Grid.ofRows
private theorem box12112_27_gram319_left_eq : splitChild? row12112Orientation.signs box12112_27_gram319_run0 0 0 2 3 (46802205454293) false = box12112_27_gram319_left := by decide +kernel

private def box12112_27_gram319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram319_run0 0 0 2 3 (46802205454293) true).map Grid.toRows)
private def box12112_27_gram319_right : Option (Grid 12) := box12112_27_gram319_rightRows.map Grid.ofRows
private theorem box12112_27_gram319_right_eq : splitChild? row12112Orientation.signs box12112_27_gram319_run0 0 0 2 3 (46802205454293) true = box12112_27_gram319_right := by decide +kernel

private def box12112_27_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram319_left.bind (run row12112Orientation.signs 15 0xb1a5a1949183b5635382a1825182b37293626532b1328132513292712130))).map Grid.toRows)
private def box12112_27_gram320_run0 : Option (Grid 12) := box12112_27_gram320_run0Rows.map Grid.ofRows
private theorem box12112_27_gram320_run0_eq : (box12112_27_gram319_left.bind (run row12112Orientation.signs 15 0xb1a5a1949183b5635382a1825182b37293626532b1328132513292712130)) = box12112_27_gram320_run0 := by decide +kernel

private theorem box12112_27_gram320_run : box12112_27_gram319_left.bind (run row12112Orientation.signs 15 0xb1a5a1949183b5635382a1825182b37293626532b1328132513292712130) = box12112_27_gram320_run0 :=
  box12112_27_gram320_run0_eq

def box12112_27_gram320 : Tree 12 := .close 15 0xb1a5a1949183b5635382a1825182b37293626532b1328132513292712130
private theorem box12112_27_gram320_checked : box12112_27_gram320.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram319_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram320_run (by decide +kernel)

private def box12112_27_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram319_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130))).map Grid.toRows)
private def box12112_27_gram321_run0 : Option (Grid 12) := box12112_27_gram321_run0Rows.map Grid.ofRows
private theorem box12112_27_gram321_run0_eq : (box12112_27_gram319_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130)) = box12112_27_gram321_run0 := by decide +kernel

private theorem box12112_27_gram321_run : box12112_27_gram319_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130) = box12112_27_gram321_run0 :=
  box12112_27_gram321_run0_eq

def box12112_27_gram321 : Tree 12 := .close 9 0xb1a5a19491839362b1328132513292712130
private theorem box12112_27_gram321_checked : box12112_27_gram321.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram319_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram321_run (by decide +kernel)

def box12112_27_gram319 : Tree 12 := .split 21 0xa8b5a285b873b372a8b5b873b563b263b372b263b372b263b372b2637132b37676837283816353828632 2 3 (46802205454293) box12112_27_gram320 box12112_27_gram321
private theorem box12112_27_gram319_checked : box12112_27_gram319.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram318_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram319_run box12112_27_gram319_left_eq box12112_27_gram319_right_eq box12112_27_gram320_checked box12112_27_gram321_checked

private def box12112_27_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram318_right.bind (run row12112Orientation.signs 29 0x21b7b1a5b563b263b37265325132a150a0b85386a8b5b873b863b563b263b063b372a05265327132513250325386b27676837283806350638632))).map Grid.toRows)
private def box12112_27_gram322_run0 : Option (Grid 12) := box12112_27_gram322_run0Rows.map Grid.ofRows
private theorem box12112_27_gram322_run0_eq : (box12112_27_gram318_right.bind (run row12112Orientation.signs 29 0x21b7b1a5b563b263b37265325132a150a0b85386a8b5b873b863b563b263b063b372a05265327132513250325386b27676837283806350638632)) = box12112_27_gram322_run0 := by decide +kernel

private theorem box12112_27_gram322_run : box12112_27_gram318_right.bind (run row12112Orientation.signs 29 0x21b7b1a5b563b263b37265325132a150a0b85386a8b5b873b863b563b263b063b372a05265327132513250325386b27676837283806350638632) = box12112_27_gram322_run0 :=
  box12112_27_gram322_run0_eq

def box12112_27_gram322 : Tree 12 := .close 29 0x21b7b1a5b563b263b37265325132a150a0b85386a8b5b873b863b563b263b063b372a05265327132513250325386b27676837283806350638632
private theorem box12112_27_gram322_checked : box12112_27_gram322.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram318_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram322_run (by decide +kernel)

def box12112_27_gram318 : Tree 12 := .split 6 0x728575637683865265326032 2 8 (-129890654105475) box12112_27_gram319 box12112_27_gram322
private theorem box12112_27_gram318_checked : box12112_27_gram318.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram312_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram318_run box12112_27_gram318_left_eq box12112_27_gram318_right_eq box12112_27_gram319_checked box12112_27_gram322_checked

def box12112_27_gram312 : Tree 12 := .split 5 0xb1628652653261322130 3 6 (8754010218727) box12112_27_gram313 box12112_27_gram318
private theorem box12112_27_gram312_checked : box12112_27_gram312.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram308_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram312_run box12112_27_gram312_left_eq box12112_27_gram312_right_eq box12112_27_gram313_checked box12112_27_gram318_checked

def box12112_27_gram308 : Tree 12 := .split 0 0x0 2 3 (40611498548930) box12112_27_gram309 box12112_27_gram312
theorem box12112_27_gram308_checked : box12112_27_gram308.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram278_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram308_run box12112_27_gram308_left_eq box12112_27_gram308_right_eq box12112_27_gram309_checked box12112_27_gram312_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
