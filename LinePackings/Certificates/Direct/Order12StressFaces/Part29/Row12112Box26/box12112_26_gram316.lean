module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.Bounds

/-! # Gram checks for row 12112 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_26_gram316_run : box12112_26_gram286_right.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram286_right :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram286_right

private def box12112_26_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram286_right 0 0 2 3 (40203911896087) false).map Grid.toRows)
private def box12112_26_gram316_left : Option (Grid 12) := box12112_26_gram316_leftRows.map Grid.ofRows
private theorem box12112_26_gram316_left_eq : splitChild? row12112Orientation.signs box12112_26_gram286_right 0 0 2 3 (40203911896087) false = box12112_26_gram316_left := by decide +kernel

private def box12112_26_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram286_right 0 0 2 3 (40203911896087) true).map Grid.toRows)
private def box12112_26_gram316_right : Option (Grid 12) := box12112_26_gram316_rightRows.map Grid.ofRows
private theorem box12112_26_gram316_right_eq : splitChild? row12112Orientation.signs box12112_26_gram286_right 0 0 2 3 (40203911896087) true = box12112_26_gram316_right := by decide +kernel

private def box12112_26_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram316_left.bind (run row12112Orientation.signs 23 0xb873b372b83276b3b263b372b263b3728132b1305386b2638163b063b37286327283b26372638652653261322130))).map Grid.toRows)
private def box12112_26_gram317_run0 : Option (Grid 12) := box12112_26_gram317_run0Rows.map Grid.ofRows
private theorem box12112_26_gram317_run0_eq : (box12112_26_gram316_left.bind (run row12112Orientation.signs 23 0xb873b372b83276b3b263b372b263b3728132b1305386b2638163b063b37286327283b26372638652653261322130)) = box12112_26_gram317_run0 := by decide +kernel

private theorem box12112_26_gram317_run : box12112_26_gram316_left.bind (run row12112Orientation.signs 23 0xb873b372b83276b3b263b372b263b3728132b1305386b2638163b063b37286327283b26372638652653261322130) = box12112_26_gram317_run0 :=
  box12112_26_gram317_run0_eq

private def box12112_26_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram317_run0 0 0 3 6 (8315320747142) false).map Grid.toRows)
private def box12112_26_gram317_left : Option (Grid 12) := box12112_26_gram317_leftRows.map Grid.ofRows
private theorem box12112_26_gram317_left_eq : splitChild? row12112Orientation.signs box12112_26_gram317_run0 0 0 3 6 (8315320747142) false = box12112_26_gram317_left := by decide +kernel

private def box12112_26_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram317_run0 0 0 3 6 (8315320747142) true).map Grid.toRows)
private def box12112_26_gram317_right : Option (Grid 12) := box12112_26_gram317_rightRows.map Grid.ofRows
private theorem box12112_26_gram317_right_eq : splitChild? row12112Orientation.signs box12112_26_gram317_run0 0 0 3 6 (8315320747142) true = box12112_26_gram317_right := by decide +kernel

private def box12112_26_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram317_left.bind (run row12112Orientation.signs 20 0x51baa1b8b1a5b873b563b3726532b1327263a1525132a2b85386a8b576b3b563b263516365326132))).map Grid.toRows)
private def box12112_26_gram318_run0 : Option (Grid 12) := box12112_26_gram318_run0Rows.map Grid.ofRows
private theorem box12112_26_gram318_run0_eq : (box12112_26_gram317_left.bind (run row12112Orientation.signs 20 0x51baa1b8b1a5b873b563b3726532b1327263a1525132a2b85386a8b576b3b563b263516365326132)) = box12112_26_gram318_run0 := by decide +kernel

private theorem box12112_26_gram318_run : box12112_26_gram317_left.bind (run row12112Orientation.signs 20 0x51baa1b8b1a5b873b563b3726532b1327263a1525132a2b85386a8b576b3b563b263516365326132) = box12112_26_gram318_run0 :=
  box12112_26_gram318_run0_eq

def box12112_26_gram318 : Tree 12 := .close 20 0x51baa1b8b1a5b873b563b3726532b1327263a1525132a2b85386a8b576b3b563b263516365326132
private theorem box12112_26_gram318_checked : box12112_26_gram318.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram317_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram318_run (by decide +kernel)

private def box12112_26_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram317_right.bind (run row12112Orientation.signs 18 0x51baa1b5b1a5b563b372a1526532b1325132a2b85386a8b5b563b2637263516386326532))).map Grid.toRows)
private def box12112_26_gram319_run0 : Option (Grid 12) := box12112_26_gram319_run0Rows.map Grid.ofRows
private theorem box12112_26_gram319_run0_eq : (box12112_26_gram317_right.bind (run row12112Orientation.signs 18 0x51baa1b5b1a5b563b372a1526532b1325132a2b85386a8b5b563b2637263516386326532)) = box12112_26_gram319_run0 := by decide +kernel

private theorem box12112_26_gram319_run : box12112_26_gram317_right.bind (run row12112Orientation.signs 18 0x51baa1b5b1a5b563b372a1526532b1325132a2b85386a8b5b563b2637263516386326532) = box12112_26_gram319_run0 :=
  box12112_26_gram319_run0_eq

def box12112_26_gram319 : Tree 12 := .close 18 0x51baa1b5b1a5b563b372a1526532b1325132a2b85386a8b5b563b2637263516386326532
private theorem box12112_26_gram319_checked : box12112_26_gram319.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram317_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram319_run (by decide +kernel)

def box12112_26_gram317 : Tree 12 := .split 23 0xb873b372b83276b3b263b372b263b3728132b1305386b2638163b063b37286327283b26372638652653261322130 3 6 (8315320747142) box12112_26_gram318 box12112_26_gram319
private theorem box12112_26_gram317_checked : box12112_26_gram317.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram316_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram317_run box12112_26_gram317_left_eq box12112_26_gram317_right_eq box12112_26_gram318_checked box12112_26_gram319_checked

private def box12112_26_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram316_right.bind (run row12112Orientation.signs 4 0xb162865261322130))).map Grid.toRows)
private def box12112_26_gram320_run0 : Option (Grid 12) := box12112_26_gram320_run0Rows.map Grid.ofRows
private theorem box12112_26_gram320_run0_eq : (box12112_26_gram316_right.bind (run row12112Orientation.signs 4 0xb162865261322130)) = box12112_26_gram320_run0 := by decide +kernel

private theorem box12112_26_gram320_run : box12112_26_gram316_right.bind (run row12112Orientation.signs 4 0xb162865261322130) = box12112_26_gram320_run0 :=
  box12112_26_gram320_run0_eq

private def box12112_26_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram320_run0 0 0 3 6 (8315320747142) false).map Grid.toRows)
private def box12112_26_gram320_left : Option (Grid 12) := box12112_26_gram320_leftRows.map Grid.ofRows
private theorem box12112_26_gram320_left_eq : splitChild? row12112Orientation.signs box12112_26_gram320_run0 0 0 3 6 (8315320747142) false = box12112_26_gram320_left := by decide +kernel

private def box12112_26_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram320_run0 0 0 3 6 (8315320747142) true).map Grid.toRows)
private def box12112_26_gram320_right : Option (Grid 12) := box12112_26_gram320_rightRows.map Grid.ofRows
private theorem box12112_26_gram320_right_eq : splitChild? row12112Orientation.signs box12112_26_gram320_run0 0 0 3 6 (8315320747142) true = box12112_26_gram320_right := by decide +kernel

private def box12112_26_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram320_left.bind (run row12112Orientation.signs 4 0x7263768381636132))).map Grid.toRows)
private def box12112_26_gram321_run0 : Option (Grid 12) := box12112_26_gram321_run0Rows.map Grid.ofRows
private theorem box12112_26_gram321_run0_eq : (box12112_26_gram320_left.bind (run row12112Orientation.signs 4 0x7263768381636132)) = box12112_26_gram321_run0 := by decide +kernel

private theorem box12112_26_gram321_run : box12112_26_gram320_left.bind (run row12112Orientation.signs 4 0x7263768381636132) = box12112_26_gram321_run0 :=
  box12112_26_gram321_run0_eq

private def box12112_26_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram321_run0 0 0 2 8 (-129547090978454) false).map Grid.toRows)
private def box12112_26_gram321_left : Option (Grid 12) := box12112_26_gram321_leftRows.map Grid.ofRows
private theorem box12112_26_gram321_left_eq : splitChild? row12112Orientation.signs box12112_26_gram321_run0 0 0 2 8 (-129547090978454) false = box12112_26_gram321_left := by decide +kernel

private def box12112_26_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram321_run0 0 0 2 8 (-129547090978454) true).map Grid.toRows)
private def box12112_26_gram321_right : Option (Grid 12) := box12112_26_gram321_rightRows.map Grid.ofRows
private theorem box12112_26_gram321_right_eq : splitChild? row12112Orientation.signs box12112_26_gram321_run0 0 0 2 8 (-129547090978454) true = box12112_26_gram321_right := by decide +kernel

private def box12112_26_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram321_left.bind (run row12112Orientation.signs 23 0xa8b5a285b873b563b263b372b832a8b5b873b563b263b372b263b372b263b37291726532b2767683728353828632))).map Grid.toRows)
private def box12112_26_gram322_run0 : Option (Grid 12) := box12112_26_gram322_run0Rows.map Grid.ofRows
private theorem box12112_26_gram322_run0_eq : (box12112_26_gram321_left.bind (run row12112Orientation.signs 23 0xa8b5a285b873b563b263b372b832a8b5b873b563b263b372b263b372b263b37291726532b2767683728353828632)) = box12112_26_gram322_run0 := by decide +kernel

private theorem box12112_26_gram322_run : box12112_26_gram321_left.bind (run row12112Orientation.signs 23 0xa8b5a285b873b563b263b372b832a8b5b873b563b263b372b263b372b263b37291726532b2767683728353828632) = box12112_26_gram322_run0 :=
  box12112_26_gram322_run0_eq

private def box12112_26_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram322_run0 0 0 2 3 (46464721792967) false).map Grid.toRows)
private def box12112_26_gram322_left : Option (Grid 12) := box12112_26_gram322_leftRows.map Grid.ofRows
private theorem box12112_26_gram322_left_eq : splitChild? row12112Orientation.signs box12112_26_gram322_run0 0 0 2 3 (46464721792967) false = box12112_26_gram322_left := by decide +kernel

private def box12112_26_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram322_run0 0 0 2 3 (46464721792967) true).map Grid.toRows)
private def box12112_26_gram322_right : Option (Grid 12) := box12112_26_gram322_rightRows.map Grid.ofRows
private theorem box12112_26_gram322_right_eq : splitChild? row12112Orientation.signs box12112_26_gram322_run0 0 0 2 3 (46464721792967) true = box12112_26_gram322_right := by decide +kernel

private def box12112_26_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram322_left.bind (run row12112Orientation.signs 15 0xb1a5a1949183b5635382a1825182b37293626532b1328132513292712130))).map Grid.toRows)
private def box12112_26_gram323_run0 : Option (Grid 12) := box12112_26_gram323_run0Rows.map Grid.ofRows
private theorem box12112_26_gram323_run0_eq : (box12112_26_gram322_left.bind (run row12112Orientation.signs 15 0xb1a5a1949183b5635382a1825182b37293626532b1328132513292712130)) = box12112_26_gram323_run0 := by decide +kernel

private theorem box12112_26_gram323_run : box12112_26_gram322_left.bind (run row12112Orientation.signs 15 0xb1a5a1949183b5635382a1825182b37293626532b1328132513292712130) = box12112_26_gram323_run0 :=
  box12112_26_gram323_run0_eq

def box12112_26_gram323 : Tree 12 := .close 15 0xb1a5a1949183b5635382a1825182b37293626532b1328132513292712130
private theorem box12112_26_gram323_checked : box12112_26_gram323.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram322_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram323_run (by decide +kernel)

private def box12112_26_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram322_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130))).map Grid.toRows)
private def box12112_26_gram324_run0 : Option (Grid 12) := box12112_26_gram324_run0Rows.map Grid.ofRows
private theorem box12112_26_gram324_run0_eq : (box12112_26_gram322_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130)) = box12112_26_gram324_run0 := by decide +kernel

private theorem box12112_26_gram324_run : box12112_26_gram322_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130) = box12112_26_gram324_run0 :=
  box12112_26_gram324_run0_eq

def box12112_26_gram324 : Tree 12 := .close 9 0xb1a5a19491839362b1328132513292712130
private theorem box12112_26_gram324_checked : box12112_26_gram324.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram322_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram324_run (by decide +kernel)

def box12112_26_gram322 : Tree 12 := .split 23 0xa8b5a285b873b563b263b372b832a8b5b873b563b263b372b263b372b263b37291726532b2767683728353828632 2 3 (46464721792967) box12112_26_gram323 box12112_26_gram324
private theorem box12112_26_gram322_checked : box12112_26_gram322.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram321_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram322_run box12112_26_gram322_left_eq box12112_26_gram322_right_eq box12112_26_gram323_checked box12112_26_gram324_checked

private def box12112_26_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram321_right.bind (run row12112Orientation.signs 30 0x51baa1b8a186a8b5b1a5b873b863b563a653a182b372b17265325132a3b65386a8b5a265b873b863b563b263b3726532b27676837283538286328132))).map Grid.toRows)
private def box12112_26_gram325_run0 : Option (Grid 12) := box12112_26_gram325_run0Rows.map Grid.ofRows
private theorem box12112_26_gram325_run0_eq : (box12112_26_gram321_right.bind (run row12112Orientation.signs 30 0x51baa1b8a186a8b5b1a5b873b863b563a653a182b372b17265325132a3b65386a8b5a265b873b863b563b263b3726532b27676837283538286328132)) = box12112_26_gram325_run0 := by decide +kernel

private theorem box12112_26_gram325_run : box12112_26_gram321_right.bind (run row12112Orientation.signs 30 0x51baa1b8a186a8b5b1a5b873b863b563a653a182b372b17265325132a3b65386a8b5a265b873b863b563b263b3726532b27676837283538286328132) = box12112_26_gram325_run0 :=
  box12112_26_gram325_run0_eq

def box12112_26_gram325 : Tree 12 := .close 30 0x51baa1b8a186a8b5b1a5b873b863b563a653a182b372b17265325132a3b65386a8b5a265b873b863b563b263b3726532b27676837283538286328132
private theorem box12112_26_gram325_checked : box12112_26_gram325.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram321_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram325_run (by decide +kernel)

def box12112_26_gram321 : Tree 12 := .split 4 0x7263768381636132 2 8 (-129547090978454) box12112_26_gram322 box12112_26_gram325
private theorem box12112_26_gram321_checked : box12112_26_gram321.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram320_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram321_run box12112_26_gram321_left_eq box12112_26_gram321_right_eq box12112_26_gram322_checked box12112_26_gram325_checked

private def box12112_26_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram320_right.bind (run row12112Orientation.signs 5 0x72857563768365326032))).map Grid.toRows)
private def box12112_26_gram326_run0 : Option (Grid 12) := box12112_26_gram326_run0Rows.map Grid.ofRows
private theorem box12112_26_gram326_run0_eq : (box12112_26_gram320_right.bind (run row12112Orientation.signs 5 0x72857563768365326032)) = box12112_26_gram326_run0 := by decide +kernel

private theorem box12112_26_gram326_run : box12112_26_gram320_right.bind (run row12112Orientation.signs 5 0x72857563768365326032) = box12112_26_gram326_run0 :=
  box12112_26_gram326_run0_eq

private def box12112_26_gram326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram326_run0 0 0 2 8 (-129547090978454) false).map Grid.toRows)
private def box12112_26_gram326_left : Option (Grid 12) := box12112_26_gram326_leftRows.map Grid.ofRows
private theorem box12112_26_gram326_left_eq : splitChild? row12112Orientation.signs box12112_26_gram326_run0 0 0 2 8 (-129547090978454) false = box12112_26_gram326_left := by decide +kernel

private def box12112_26_gram326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram326_run0 0 0 2 8 (-129547090978454) true).map Grid.toRows)
private def box12112_26_gram326_right : Option (Grid 12) := box12112_26_gram326_rightRows.map Grid.ofRows
private theorem box12112_26_gram326_right_eq : splitChild? row12112Orientation.signs box12112_26_gram326_run0 0 0 2 8 (-129547090978454) true = box12112_26_gram326_right := by decide +kernel

private def box12112_26_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram326_left.bind (run row12112Orientation.signs 14 0xa285a8b5b873b563b263b372b263b372b263b372b263917272835382))).map Grid.toRows)
private def box12112_26_gram327_run0 : Option (Grid 12) := box12112_26_gram327_run0Rows.map Grid.ofRows
private theorem box12112_26_gram327_run0_eq : (box12112_26_gram326_left.bind (run row12112Orientation.signs 14 0xa285a8b5b873b563b263b372b263b372b263b372b263917272835382)) = box12112_26_gram327_run0 := by decide +kernel

private theorem box12112_26_gram327_run : box12112_26_gram326_left.bind (run row12112Orientation.signs 14 0xa285a8b5b873b563b263b372b263b372b263b372b263917272835382) = box12112_26_gram327_run0 :=
  box12112_26_gram327_run0_eq

private def box12112_26_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram327_run0 0 0 2 3 (46464721792967) false).map Grid.toRows)
private def box12112_26_gram327_left : Option (Grid 12) := box12112_26_gram327_leftRows.map Grid.ofRows
private theorem box12112_26_gram327_left_eq : splitChild? row12112Orientation.signs box12112_26_gram327_run0 0 0 2 3 (46464721792967) false = box12112_26_gram327_left := by decide +kernel

private def box12112_26_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram327_run0 0 0 2 3 (46464721792967) true).map Grid.toRows)
private def box12112_26_gram327_right : Option (Grid 12) := box12112_26_gram327_rightRows.map Grid.ofRows
private theorem box12112_26_gram327_right_eq : splitChild? row12112Orientation.signs box12112_26_gram327_run0 0 0 2 3 (46464721792967) true = box12112_26_gram327_right := by decide +kernel

private def box12112_26_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram327_left.bind (run row12112Orientation.signs 14 0xb1a5a1949183b5635382b3729362a1526532b1328132513292712130))).map Grid.toRows)
private def box12112_26_gram328_run0 : Option (Grid 12) := box12112_26_gram328_run0Rows.map Grid.ofRows
private theorem box12112_26_gram328_run0_eq : (box12112_26_gram327_left.bind (run row12112Orientation.signs 14 0xb1a5a1949183b5635382b3729362a1526532b1328132513292712130)) = box12112_26_gram328_run0 := by decide +kernel

private theorem box12112_26_gram328_run : box12112_26_gram327_left.bind (run row12112Orientation.signs 14 0xb1a5a1949183b5635382b3729362a1526532b1328132513292712130) = box12112_26_gram328_run0 :=
  box12112_26_gram328_run0_eq

def box12112_26_gram328 : Tree 12 := .close 14 0xb1a5a1949183b5635382b3729362a1526532b1328132513292712130
private theorem box12112_26_gram328_checked : box12112_26_gram328.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram327_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram328_run (by decide +kernel)

private def box12112_26_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram327_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130))).map Grid.toRows)
private def box12112_26_gram329_run0 : Option (Grid 12) := box12112_26_gram329_run0Rows.map Grid.ofRows
private theorem box12112_26_gram329_run0_eq : (box12112_26_gram327_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130)) = box12112_26_gram329_run0 := by decide +kernel

private theorem box12112_26_gram329_run : box12112_26_gram327_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130) = box12112_26_gram329_run0 :=
  box12112_26_gram329_run0_eq

def box12112_26_gram329 : Tree 12 := .close 9 0xb1a5a19491839362b1328132513292712130
private theorem box12112_26_gram329_checked : box12112_26_gram329.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram327_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram329_run (by decide +kernel)

def box12112_26_gram327 : Tree 12 := .split 14 0xa285a8b5b873b563b263b372b263b372b263b372b263917272835382 2 3 (46464721792967) box12112_26_gram328 box12112_26_gram329
private theorem box12112_26_gram327_checked : box12112_26_gram327.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram326_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram327_run box12112_26_gram327_left_eq box12112_26_gram327_right_eq box12112_26_gram328_checked box12112_26_gram329_checked

private def box12112_26_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram326_right.bind (run row12112Orientation.signs 29 0x21b7b1a5b563b263b37265325132a150a0b85386a8b5b873b863b563b263b063b372a052653271325132b2767683728380635063538250828632))).map Grid.toRows)
private def box12112_26_gram330_run0 : Option (Grid 12) := box12112_26_gram330_run0Rows.map Grid.ofRows
private theorem box12112_26_gram330_run0_eq : (box12112_26_gram326_right.bind (run row12112Orientation.signs 29 0x21b7b1a5b563b263b37265325132a150a0b85386a8b5b873b863b563b263b063b372a052653271325132b2767683728380635063538250828632)) = box12112_26_gram330_run0 := by decide +kernel

private theorem box12112_26_gram330_run : box12112_26_gram326_right.bind (run row12112Orientation.signs 29 0x21b7b1a5b563b263b37265325132a150a0b85386a8b5b873b863b563b263b063b372a052653271325132b2767683728380635063538250828632) = box12112_26_gram330_run0 :=
  box12112_26_gram330_run0_eq

def box12112_26_gram330 : Tree 12 := .close 29 0x21b7b1a5b563b263b37265325132a150a0b85386a8b5b873b863b563b263b063b372a052653271325132b2767683728380635063538250828632
private theorem box12112_26_gram330_checked : box12112_26_gram330.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram326_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram330_run (by decide +kernel)

def box12112_26_gram326 : Tree 12 := .split 5 0x72857563768365326032 2 8 (-129547090978454) box12112_26_gram327 box12112_26_gram330
private theorem box12112_26_gram326_checked : box12112_26_gram326.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram320_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram326_run box12112_26_gram326_left_eq box12112_26_gram326_right_eq box12112_26_gram327_checked box12112_26_gram330_checked

def box12112_26_gram320 : Tree 12 := .split 4 0xb162865261322130 3 6 (8315320747142) box12112_26_gram321 box12112_26_gram326
private theorem box12112_26_gram320_checked : box12112_26_gram320.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram316_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram320_run box12112_26_gram320_left_eq box12112_26_gram320_right_eq box12112_26_gram321_checked box12112_26_gram326_checked

def box12112_26_gram316 : Tree 12 := .split 0 0x0 2 3 (40203911896087) box12112_26_gram317 box12112_26_gram320
theorem box12112_26_gram316_checked : box12112_26_gram316.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram286_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram316_run box12112_26_gram316_left_eq box12112_26_gram316_right_eq box12112_26_gram317_checked box12112_26_gram320_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
