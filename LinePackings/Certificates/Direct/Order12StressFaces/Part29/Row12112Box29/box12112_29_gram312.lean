module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.Bounds

/-! # Gram checks for row 12112 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_29_gram312_run : box12112_29_gram276_right.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram276_right :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram276_right

private def box12112_29_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram276_right 0 0 2 3 (41425312911852) false).map Grid.toRows)
private def box12112_29_gram312_left : Option (Grid 12) := box12112_29_gram312_leftRows.map Grid.ofRows
private theorem box12112_29_gram312_left_eq : splitChild? row12112Orientation.signs box12112_29_gram276_right 0 0 2 3 (41425312911852) false = box12112_29_gram312_left := by decide +kernel

private def box12112_29_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram276_right 0 0 2 3 (41425312911852) true).map Grid.toRows)
private def box12112_29_gram312_right : Option (Grid 12) := box12112_29_gram312_rightRows.map Grid.ofRows
private theorem box12112_29_gram312_right_eq : splitChild? row12112Orientation.signs box12112_29_gram276_right 0 0 2 3 (41425312911852) true = box12112_29_gram312_right := by decide +kernel

private def box12112_29_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram312_left.bind (run row12112Orientation.signs 20 0xa3b65386a653b3726532a3b65386b263b372b263b372b1657283726386327683b263865265322130))).map Grid.toRows)
private def box12112_29_gram313_run0 : Option (Grid 12) := box12112_29_gram313_run0Rows.map Grid.ofRows
private theorem box12112_29_gram313_run0_eq : (box12112_29_gram312_left.bind (run row12112Orientation.signs 20 0xa3b65386a653b3726532a3b65386b263b372b263b372b1657283726386327683b263865265322130)) = box12112_29_gram313_run0 := by decide +kernel

private theorem box12112_29_gram313_run : box12112_29_gram312_left.bind (run row12112Orientation.signs 20 0xa3b65386a653b3726532a3b65386b263b372b263b372b1657283726386327683b263865265322130) = box12112_29_gram313_run0 :=
  box12112_29_gram313_run0_eq

private def box12112_29_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram313_run0 0 0 3 6 (9634827184666) false).map Grid.toRows)
private def box12112_29_gram313_left : Option (Grid 12) := box12112_29_gram313_leftRows.map Grid.ofRows
private theorem box12112_29_gram313_left_eq : splitChild? row12112Orientation.signs box12112_29_gram313_run0 0 0 3 6 (9634827184666) false = box12112_29_gram313_left := by decide +kernel

private def box12112_29_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram313_run0 0 0 3 6 (9634827184666) true).map Grid.toRows)
private def box12112_29_gram313_right : Option (Grid 12) := box12112_29_gram313_rightRows.map Grid.ofRows
private theorem box12112_29_gram313_right_eq : splitChild? row12112Orientation.signs box12112_29_gram313_run0 0 0 3 6 (9634827184666) true = box12112_29_gram313_right := by decide +kernel

private def box12112_29_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram313_left.bind (run row12112Orientation.signs 6 0xb37265325386b26381636132))).map Grid.toRows)
private def box12112_29_gram314_run0 : Option (Grid 12) := box12112_29_gram314_run0Rows.map Grid.ofRows
private theorem box12112_29_gram314_run0_eq : (box12112_29_gram313_left.bind (run row12112Orientation.signs 6 0xb37265325386b26381636132)) = box12112_29_gram314_run0 := by decide +kernel

private theorem box12112_29_gram314_run : box12112_29_gram313_left.bind (run row12112Orientation.signs 6 0xb37265325386b26381636132) = box12112_29_gram314_run0 :=
  box12112_29_gram314_run0_eq

private def box12112_29_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram314_run0 0 0 2 8 (-130578416770590) false).map Grid.toRows)
private def box12112_29_gram314_left : Option (Grid 12) := box12112_29_gram314_leftRows.map Grid.ofRows
private theorem box12112_29_gram314_left_eq : splitChild? row12112Orientation.signs box12112_29_gram314_run0 0 0 2 8 (-130578416770590) false = box12112_29_gram314_left := by decide +kernel

private def box12112_29_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram314_run0 0 0 2 8 (-130578416770590) true).map Grid.toRows)
private def box12112_29_gram314_right : Option (Grid 12) := box12112_29_gram314_rightRows.map Grid.ofRows
private theorem box12112_29_gram314_right_eq : splitChild? row12112Orientation.signs box12112_29_gram314_run0 0 0 2 8 (-130578416770590) true = box12112_29_gram314_right := by decide +kernel

private def box12112_29_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram314_left.bind (run row12112Orientation.signs 9 0xa2b8a8b5a3b5a365b873b563b372b8327283))).map Grid.toRows)
private def box12112_29_gram315_run0 : Option (Grid 12) := box12112_29_gram315_run0Rows.map Grid.ofRows
private theorem box12112_29_gram315_run0_eq : (box12112_29_gram314_left.bind (run row12112Orientation.signs 9 0xa2b8a8b5a3b5a365b873b563b372b8327283)) = box12112_29_gram315_run0 := by decide +kernel

private theorem box12112_29_gram315_run : box12112_29_gram314_left.bind (run row12112Orientation.signs 9 0xa2b8a8b5a3b5a365b873b563b372b8327283) = box12112_29_gram315_run0 :=
  box12112_29_gram315_run0_eq

private def box12112_29_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram315_run0 0 0 2 3 (35376218787846) false).map Grid.toRows)
private def box12112_29_gram315_left : Option (Grid 12) := box12112_29_gram315_leftRows.map Grid.ofRows
private theorem box12112_29_gram315_left_eq : splitChild? row12112Orientation.signs box12112_29_gram315_run0 0 0 2 3 (35376218787846) false = box12112_29_gram315_left := by decide +kernel

private def box12112_29_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram315_run0 0 0 2 3 (35376218787846) true).map Grid.toRows)
private def box12112_29_gram315_right : Option (Grid 12) := box12112_29_gram315_rightRows.map Grid.ofRows
private theorem box12112_29_gram315_right_eq : splitChild? row12112Orientation.signs box12112_29_gram315_run0 0 0 2 3 (35376218787846) true = box12112_29_gram315_right := by decide +kernel

private def box12112_29_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram315_left.bind (run row12112Orientation.signs 12 0xb1a5b563a1635163a6535382a1526532b132613251322130))).map Grid.toRows)
private def box12112_29_gram316_run0 : Option (Grid 12) := box12112_29_gram316_run0Rows.map Grid.ofRows
private theorem box12112_29_gram316_run0_eq : (box12112_29_gram315_left.bind (run row12112Orientation.signs 12 0xb1a5b563a1635163a6535382a1526532b132613251322130)) = box12112_29_gram316_run0 := by decide +kernel

private theorem box12112_29_gram316_run : box12112_29_gram315_left.bind (run row12112Orientation.signs 12 0xb1a5b563a1635163a6535382a1526532b132613251322130) = box12112_29_gram316_run0 :=
  box12112_29_gram316_run0_eq

def box12112_29_gram316 : Tree 12 := .close 12 0xb1a5b563a1635163a6535382a1526532b132613251322130
private theorem box12112_29_gram316_checked : box12112_29_gram316.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram315_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram316_run (by decide +kernel)

private def box12112_29_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram315_right.bind (run row12112Orientation.signs 5 0xb1a5a152b13251322130))).map Grid.toRows)
private def box12112_29_gram317_run0 : Option (Grid 12) := box12112_29_gram317_run0Rows.map Grid.ofRows
private theorem box12112_29_gram317_run0_eq : (box12112_29_gram315_right.bind (run row12112Orientation.signs 5 0xb1a5a152b13251322130)) = box12112_29_gram317_run0 := by decide +kernel

private theorem box12112_29_gram317_run : box12112_29_gram315_right.bind (run row12112Orientation.signs 5 0xb1a5a152b13251322130) = box12112_29_gram317_run0 :=
  box12112_29_gram317_run0_eq

def box12112_29_gram317 : Tree 12 := .close 5 0xb1a5a152b13251322130
private theorem box12112_29_gram317_checked : box12112_29_gram317.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram315_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram317_run (by decide +kernel)

def box12112_29_gram315 : Tree 12 := .split 9 0xa2b8a8b5a3b5a365b873b563b372b8327283 2 3 (35376218787846) box12112_29_gram316 box12112_29_gram317
private theorem box12112_29_gram315_checked : box12112_29_gram315.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram314_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram315_run box12112_29_gram315_left_eq box12112_29_gram315_right_eq box12112_29_gram316_checked box12112_29_gram317_checked

private def box12112_29_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram314_right.bind (run row12112Orientation.signs 13 0x51baa1b8a186a8b5b873b5635163a6535382b8328632b1328132))).map Grid.toRows)
private def box12112_29_gram318_run0 : Option (Grid 12) := box12112_29_gram318_run0Rows.map Grid.ofRows
private theorem box12112_29_gram318_run0_eq : (box12112_29_gram314_right.bind (run row12112Orientation.signs 13 0x51baa1b8a186a8b5b873b5635163a6535382b8328632b1328132)) = box12112_29_gram318_run0 := by decide +kernel

private theorem box12112_29_gram318_run : box12112_29_gram314_right.bind (run row12112Orientation.signs 13 0x51baa1b8a186a8b5b873b5635163a6535382b8328632b1328132) = box12112_29_gram318_run0 :=
  box12112_29_gram318_run0_eq

def box12112_29_gram318 : Tree 12 := .close 13 0x51baa1b8a186a8b5b873b5635163a6535382b8328632b1328132
private theorem box12112_29_gram318_checked : box12112_29_gram318.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram314_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram318_run (by decide +kernel)

def box12112_29_gram314 : Tree 12 := .split 6 0xb37265325386b26381636132 2 8 (-130578416770590) box12112_29_gram315 box12112_29_gram318
private theorem box12112_29_gram314_checked : box12112_29_gram314.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram313_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram314_run box12112_29_gram314_left_eq box12112_29_gram314_right_eq box12112_29_gram315_checked box12112_29_gram318_checked

private def box12112_29_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram313_right.bind (run row12112Orientation.signs 32 0x51baa1b8a186a8b5b1a5b873b563a653b37251325386a186a8b5a3b5b873b5637263a653b372b8326532b1325386a3b576b3b563b26381635163863265326132))).map Grid.toRows)
private def box12112_29_gram319_run0 : Option (Grid 12) := box12112_29_gram319_run0Rows.map Grid.ofRows
private theorem box12112_29_gram319_run0_eq : (box12112_29_gram313_right.bind (run row12112Orientation.signs 32 0x51baa1b8a186a8b5b1a5b873b563a653b37251325386a186a8b5a3b5b873b5637263a653b372b8326532b1325386a3b576b3b563b26381635163863265326132)) = box12112_29_gram319_run0 := by decide +kernel

private theorem box12112_29_gram319_run : box12112_29_gram313_right.bind (run row12112Orientation.signs 32 0x51baa1b8a186a8b5b1a5b873b563a653b37251325386a186a8b5a3b5b873b5637263a653b372b8326532b1325386a3b576b3b563b26381635163863265326132) = box12112_29_gram319_run0 :=
  box12112_29_gram319_run0_eq

def box12112_29_gram319 : Tree 12 := .close 32 0x51baa1b8a186a8b5b1a5b873b563a653b37251325386a186a8b5a3b5b873b5637263a653b372b8326532b1325386a3b576b3b563b26381635163863265326132
private theorem box12112_29_gram319_checked : box12112_29_gram319.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram313_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram319_run (by decide +kernel)

def box12112_29_gram313 : Tree 12 := .split 20 0xa3b65386a653b3726532a3b65386b263b372b263b372b1657283726386327683b263865265322130 3 6 (9634827184666) box12112_29_gram314 box12112_29_gram319
private theorem box12112_29_gram313_checked : box12112_29_gram313.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram312_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram313_run box12112_29_gram313_left_eq box12112_29_gram313_right_eq box12112_29_gram314_checked box12112_29_gram319_checked

private def box12112_29_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram312_right.bind (run row12112Orientation.signs 6 0xb16286526532613251322130))).map Grid.toRows)
private def box12112_29_gram320_run0 : Option (Grid 12) := box12112_29_gram320_run0Rows.map Grid.ofRows
private theorem box12112_29_gram320_run0_eq : (box12112_29_gram312_right.bind (run row12112Orientation.signs 6 0xb16286526532613251322130)) = box12112_29_gram320_run0 := by decide +kernel

private theorem box12112_29_gram320_run : box12112_29_gram312_right.bind (run row12112Orientation.signs 6 0xb16286526532613251322130) = box12112_29_gram320_run0 :=
  box12112_29_gram320_run0_eq

private def box12112_29_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram320_run0 0 0 3 6 (9634827184666) false).map Grid.toRows)
private def box12112_29_gram320_left : Option (Grid 12) := box12112_29_gram320_leftRows.map Grid.ofRows
private theorem box12112_29_gram320_left_eq : splitChild? row12112Orientation.signs box12112_29_gram320_run0 0 0 3 6 (9634827184666) false = box12112_29_gram320_left := by decide +kernel

private def box12112_29_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram320_run0 0 0 3 6 (9634827184666) true).map Grid.toRows)
private def box12112_29_gram320_right : Option (Grid 12) := box12112_29_gram320_rightRows.map Grid.ofRows
private theorem box12112_29_gram320_right_eq : splitChild? row12112Orientation.signs box12112_29_gram320_run0 0 0 3 6 (9634827184666) true = box12112_29_gram320_right := by decide +kernel

private def box12112_29_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram320_left.bind (run row12112Orientation.signs 5 0x72637683816350636032))).map Grid.toRows)
private def box12112_29_gram321_run0 : Option (Grid 12) := box12112_29_gram321_run0Rows.map Grid.ofRows
private theorem box12112_29_gram321_run0_eq : (box12112_29_gram320_left.bind (run row12112Orientation.signs 5 0x72637683816350636032)) = box12112_29_gram321_run0 := by decide +kernel

private theorem box12112_29_gram321_run : box12112_29_gram320_left.bind (run row12112Orientation.signs 5 0x72637683816350636032) = box12112_29_gram321_run0 :=
  box12112_29_gram321_run0_eq

private def box12112_29_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram321_run0 0 0 2 8 (-130578416770590) false).map Grid.toRows)
private def box12112_29_gram321_left : Option (Grid 12) := box12112_29_gram321_leftRows.map Grid.ofRows
private theorem box12112_29_gram321_left_eq : splitChild? row12112Orientation.signs box12112_29_gram321_run0 0 0 2 8 (-130578416770590) false = box12112_29_gram321_left := by decide +kernel

private def box12112_29_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram321_run0 0 0 2 8 (-130578416770590) true).map Grid.toRows)
private def box12112_29_gram321_right : Option (Grid 12) := box12112_29_gram321_rightRows.map Grid.ofRows
private theorem box12112_29_gram321_right_eq : splitChild? row12112Orientation.signs box12112_29_gram321_run0 0 0 2 8 (-130578416770590) true = box12112_29_gram321_right := by decide +kernel

private def box12112_29_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram321_left.bind (run row12112Orientation.signs 26 0xb263b372b263b372b263b372b263b063b372b2638163b37291838673b26393627632713292717283728575327521728350828132))).map Grid.toRows)
private def box12112_29_gram322_run0 : Option (Grid 12) := box12112_29_gram322_run0Rows.map Grid.ofRows
private theorem box12112_29_gram322_run0_eq : (box12112_29_gram321_left.bind (run row12112Orientation.signs 26 0xb263b372b263b372b263b372b263b063b372b2638163b37291838673b26393627632713292717283728575327521728350828132)) = box12112_29_gram322_run0 := by decide +kernel

private theorem box12112_29_gram322_run : box12112_29_gram321_left.bind (run row12112Orientation.signs 26 0xb263b372b263b372b263b372b263b063b372b2638163b37291838673b26393627632713292717283728575327521728350828132) = box12112_29_gram322_run0 :=
  box12112_29_gram322_run0_eq

private def box12112_29_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram322_run0 0 0 2 3 (47474407035858) false).map Grid.toRows)
private def box12112_29_gram322_left : Option (Grid 12) := box12112_29_gram322_leftRows.map Grid.ofRows
private theorem box12112_29_gram322_left_eq : splitChild? row12112Orientation.signs box12112_29_gram322_run0 0 0 2 3 (47474407035858) false = box12112_29_gram322_left := by decide +kernel

private def box12112_29_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram322_run0 0 0 2 3 (47474407035858) true).map Grid.toRows)
private def box12112_29_gram322_right : Option (Grid 12) := box12112_29_gram322_rightRows.map Grid.ofRows
private theorem box12112_29_gram322_right_eq : splitChild? row12112Orientation.signs box12112_29_gram322_run0 0 0 2 3 (47474407035858) true = box12112_29_gram322_right := by decide +kernel

private def box12112_29_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram322_left.bind (run row12112Orientation.signs 18 0xb1a5a1949183b563b372b172936265327132927192867283538251828632813251322130))).map Grid.toRows)
private def box12112_29_gram323_run0 : Option (Grid 12) := box12112_29_gram323_run0Rows.map Grid.ofRows
private theorem box12112_29_gram323_run0_eq : (box12112_29_gram322_left.bind (run row12112Orientation.signs 18 0xb1a5a1949183b563b372b172936265327132927192867283538251828632813251322130)) = box12112_29_gram323_run0 := by decide +kernel

private theorem box12112_29_gram323_run : box12112_29_gram322_left.bind (run row12112Orientation.signs 18 0xb1a5a1949183b563b372b172936265327132927192867283538251828632813251322130) = box12112_29_gram323_run0 :=
  box12112_29_gram323_run0_eq

def box12112_29_gram323 : Tree 12 := .close 18 0xb1a5a1949183b563b372b172936265327132927192867283538251828632813251322130
private theorem box12112_29_gram323_checked : box12112_29_gram323.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram322_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram323_run (by decide +kernel)

private def box12112_29_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram322_right.bind (run row12112Orientation.signs 27 0xa2b1a251a15051baa0b8a0b6a8b5b1a5a1949183b5638063a6535382b3729362b83286326532b13281325132b0326032503292712130))).map Grid.toRows)
private def box12112_29_gram324_run0 : Option (Grid 12) := box12112_29_gram324_run0Rows.map Grid.ofRows
private theorem box12112_29_gram324_run0_eq : (box12112_29_gram322_right.bind (run row12112Orientation.signs 27 0xa2b1a251a15051baa0b8a0b6a8b5b1a5a1949183b5638063a6535382b3729362b83286326532b13281325132b0326032503292712130)) = box12112_29_gram324_run0 := by decide +kernel

private theorem box12112_29_gram324_run : box12112_29_gram322_right.bind (run row12112Orientation.signs 27 0xa2b1a251a15051baa0b8a0b6a8b5b1a5a1949183b5638063a6535382b3729362b83286326532b13281325132b0326032503292712130) = box12112_29_gram324_run0 :=
  box12112_29_gram324_run0_eq

def box12112_29_gram324 : Tree 12 := .close 27 0xa2b1a251a15051baa0b8a0b6a8b5b1a5a1949183b5638063a6535382b3729362b83286326532b13281325132b0326032503292712130
private theorem box12112_29_gram324_checked : box12112_29_gram324.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram322_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram324_run (by decide +kernel)

def box12112_29_gram322 : Tree 12 := .split 26 0xb263b372b263b372b263b372b263b063b372b2638163b37291838673b26393627632713292717283728575327521728350828132 2 3 (47474407035858) box12112_29_gram323 box12112_29_gram324
private theorem box12112_29_gram322_checked : box12112_29_gram322.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram321_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram322_run box12112_29_gram322_left_eq box12112_29_gram322_right_eq box12112_29_gram323_checked box12112_29_gram324_checked

private def box12112_29_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram321_right.bind (run row12112Orientation.signs 25 0x825151bab1a5b563a152a2b8a8b5b263b372b832b132b873b563b263b372b263b37265325132b27676837283538286328132))).map Grid.toRows)
private def box12112_29_gram325_run0 : Option (Grid 12) := box12112_29_gram325_run0Rows.map Grid.ofRows
private theorem box12112_29_gram325_run0_eq : (box12112_29_gram321_right.bind (run row12112Orientation.signs 25 0x825151bab1a5b563a152a2b8a8b5b263b372b832b132b873b563b263b372b263b37265325132b27676837283538286328132)) = box12112_29_gram325_run0 := by decide +kernel

private theorem box12112_29_gram325_run : box12112_29_gram321_right.bind (run row12112Orientation.signs 25 0x825151bab1a5b563a152a2b8a8b5b263b372b832b132b873b563b263b372b263b37265325132b27676837283538286328132) = box12112_29_gram325_run0 :=
  box12112_29_gram325_run0_eq

def box12112_29_gram325 : Tree 12 := .close 25 0x825151bab1a5b563a152a2b8a8b5b263b372b832b132b873b563b263b372b263b37265325132b27676837283538286328132
private theorem box12112_29_gram325_checked : box12112_29_gram325.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram321_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram325_run (by decide +kernel)

def box12112_29_gram321 : Tree 12 := .split 5 0x72637683816350636032 2 8 (-130578416770590) box12112_29_gram322 box12112_29_gram325
private theorem box12112_29_gram321_checked : box12112_29_gram321.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram320_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram321_run box12112_29_gram321_left_eq box12112_29_gram321_right_eq box12112_29_gram322_checked box12112_29_gram325_checked

private def box12112_29_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram320_right.bind (run row12112Orientation.signs 5 0x75637263768350636032))).map Grid.toRows)
private def box12112_29_gram326_run0 : Option (Grid 12) := box12112_29_gram326_run0Rows.map Grid.ofRows
private theorem box12112_29_gram326_run0_eq : (box12112_29_gram320_right.bind (run row12112Orientation.signs 5 0x75637263768350636032)) = box12112_29_gram326_run0 := by decide +kernel

private theorem box12112_29_gram326_run : box12112_29_gram320_right.bind (run row12112Orientation.signs 5 0x75637263768350636032) = box12112_29_gram326_run0 :=
  box12112_29_gram326_run0_eq

private def box12112_29_gram326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram326_run0 0 0 2 8 (-130578416770590) false).map Grid.toRows)
private def box12112_29_gram326_left : Option (Grid 12) := box12112_29_gram326_leftRows.map Grid.ofRows
private theorem box12112_29_gram326_left_eq : splitChild? row12112Orientation.signs box12112_29_gram326_run0 0 0 2 8 (-130578416770590) false = box12112_29_gram326_left := by decide +kernel

private def box12112_29_gram326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram326_run0 0 0 2 8 (-130578416770590) true).map Grid.toRows)
private def box12112_29_gram326_right : Option (Grid 12) := box12112_29_gram326_rightRows.map Grid.ofRows
private theorem box12112_29_gram326_right_eq : splitChild? row12112Orientation.signs box12112_29_gram326_run0 0 0 2 8 (-130578416770590) true = box12112_29_gram326_right := by decide +kernel

private def box12112_29_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram326_left.bind (run row12112Orientation.signs 23 0xa0b6b372b032b263a653b372b2638163b063b37286328673b263b372763271327283b26372857532752172857283))).map Grid.toRows)
private def box12112_29_gram327_run0 : Option (Grid 12) := box12112_29_gram327_run0Rows.map Grid.ofRows
private theorem box12112_29_gram327_run0_eq : (box12112_29_gram326_left.bind (run row12112Orientation.signs 23 0xa0b6b372b032b263a653b372b2638163b063b37286328673b263b372763271327283b26372857532752172857283)) = box12112_29_gram327_run0 := by decide +kernel

private theorem box12112_29_gram327_run : box12112_29_gram326_left.bind (run row12112Orientation.signs 23 0xa0b6b372b032b263a653b372b2638163b063b37286328673b263b372763271327283b26372857532752172857283) = box12112_29_gram327_run0 :=
  box12112_29_gram327_run0_eq

private def box12112_29_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram327_run0 0 0 2 3 (47474407035858) false).map Grid.toRows)
private def box12112_29_gram327_left : Option (Grid 12) := box12112_29_gram327_leftRows.map Grid.ofRows
private theorem box12112_29_gram327_left_eq : splitChild? row12112Orientation.signs box12112_29_gram327_run0 0 0 2 3 (47474407035858) false = box12112_29_gram327_left := by decide +kernel

private def box12112_29_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram327_run0 0 0 2 3 (47474407035858) true).map Grid.toRows)
private def box12112_29_gram327_right : Option (Grid 12) := box12112_29_gram327_rightRows.map Grid.ofRows
private theorem box12112_29_gram327_right_eq : splitChild? row12112Orientation.signs box12112_29_gram327_run0 0 0 2 3 (47474407035858) true = box12112_29_gram327_right := by decide +kernel

private def box12112_29_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram327_left.bind (run row12112Orientation.signs 30 0xb1a2b172a1527132a2b1a251a15051baa0b8a8b5b1a5a19472839183b873b563806353825182b3729362b8326532b13281325132b032503292712130))).map Grid.toRows)
private def box12112_29_gram328_run0 : Option (Grid 12) := box12112_29_gram328_run0Rows.map Grid.ofRows
private theorem box12112_29_gram328_run0_eq : (box12112_29_gram327_left.bind (run row12112Orientation.signs 30 0xb1a2b172a1527132a2b1a251a15051baa0b8a8b5b1a5a19472839183b873b563806353825182b3729362b8326532b13281325132b032503292712130)) = box12112_29_gram328_run0 := by decide +kernel

private theorem box12112_29_gram328_run : box12112_29_gram327_left.bind (run row12112Orientation.signs 30 0xb1a2b172a1527132a2b1a251a15051baa0b8a8b5b1a5a19472839183b873b563806353825182b3729362b8326532b13281325132b032503292712130) = box12112_29_gram328_run0 :=
  box12112_29_gram328_run0_eq

def box12112_29_gram328 : Tree 12 := .close 30 0xb1a2b172a1527132a2b1a251a15051baa0b8a8b5b1a5a19472839183b873b563806353825182b3729362b8326532b13281325132b032503292712130
private theorem box12112_29_gram328_checked : box12112_29_gram328.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram327_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram328_run (by decide +kernel)

private def box12112_29_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram327_right.bind (run row12112Orientation.signs 12 0xb1a5a1949183b563538293626532b1328132513292712130))).map Grid.toRows)
private def box12112_29_gram329_run0 : Option (Grid 12) := box12112_29_gram329_run0Rows.map Grid.ofRows
private theorem box12112_29_gram329_run0_eq : (box12112_29_gram327_right.bind (run row12112Orientation.signs 12 0xb1a5a1949183b563538293626532b1328132513292712130)) = box12112_29_gram329_run0 := by decide +kernel

private theorem box12112_29_gram329_run : box12112_29_gram327_right.bind (run row12112Orientation.signs 12 0xb1a5a1949183b563538293626532b1328132513292712130) = box12112_29_gram329_run0 :=
  box12112_29_gram329_run0_eq

def box12112_29_gram329 : Tree 12 := .close 12 0xb1a5a1949183b563538293626532b1328132513292712130
private theorem box12112_29_gram329_checked : box12112_29_gram329.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram327_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram329_run (by decide +kernel)

def box12112_29_gram327 : Tree 12 := .split 23 0xa0b6b372b032b263a653b372b2638163b063b37286328673b263b372763271327283b26372857532752172857283 2 3 (47474407035858) box12112_29_gram328 box12112_29_gram329
private theorem box12112_29_gram327_checked : box12112_29_gram327.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram326_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram327_run box12112_29_gram327_left_eq box12112_29_gram327_right_eq box12112_29_gram328_checked box12112_29_gram329_checked

private def box12112_29_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram326_right.bind (run row12112Orientation.signs 23 0x51bab1a5b563b372a1526532b1325132a2b85386a8b5b873b863b563b263b3726532b2635386b376768372838632))).map Grid.toRows)
private def box12112_29_gram330_run0 : Option (Grid 12) := box12112_29_gram330_run0Rows.map Grid.ofRows
private theorem box12112_29_gram330_run0_eq : (box12112_29_gram326_right.bind (run row12112Orientation.signs 23 0x51bab1a5b563b372a1526532b1325132a2b85386a8b5b873b863b563b263b3726532b2635386b376768372838632)) = box12112_29_gram330_run0 := by decide +kernel

private theorem box12112_29_gram330_run : box12112_29_gram326_right.bind (run row12112Orientation.signs 23 0x51bab1a5b563b372a1526532b1325132a2b85386a8b5b873b863b563b263b3726532b2635386b376768372838632) = box12112_29_gram330_run0 :=
  box12112_29_gram330_run0_eq

def box12112_29_gram330 : Tree 12 := .close 23 0x51bab1a5b563b372a1526532b1325132a2b85386a8b5b873b863b563b263b3726532b2635386b376768372838632
private theorem box12112_29_gram330_checked : box12112_29_gram330.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram326_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram330_run (by decide +kernel)

def box12112_29_gram326 : Tree 12 := .split 5 0x75637263768350636032 2 8 (-130578416770590) box12112_29_gram327 box12112_29_gram330
private theorem box12112_29_gram326_checked : box12112_29_gram326.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram320_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram326_run box12112_29_gram326_left_eq box12112_29_gram326_right_eq box12112_29_gram327_checked box12112_29_gram330_checked

def box12112_29_gram320 : Tree 12 := .split 6 0xb16286526532613251322130 3 6 (9634827184666) box12112_29_gram321 box12112_29_gram326
private theorem box12112_29_gram320_checked : box12112_29_gram320.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram312_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram320_run box12112_29_gram320_left_eq box12112_29_gram320_right_eq box12112_29_gram321_checked box12112_29_gram326_checked

def box12112_29_gram312 : Tree 12 := .split 0 0x0 2 3 (41425312911852) box12112_29_gram313 box12112_29_gram320
theorem box12112_29_gram312_checked : box12112_29_gram312.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram276_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram312_run box12112_29_gram312_left_eq box12112_29_gram312_right_eq box12112_29_gram313_checked box12112_29_gram320_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
