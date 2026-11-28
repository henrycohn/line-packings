module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box30.Bounds

/-! # Gram checks for row 12112 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_30_gram312_run : box12112_30_gram272_right.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram272_right :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram272_right

private def box12112_30_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram272_right 0 0 2 3 (41831480650853) false).map Grid.toRows)
private def box12112_30_gram312_left : Option (Grid 12) := box12112_30_gram312_leftRows.map Grid.ofRows
private theorem box12112_30_gram312_left_eq : splitChild? row12112Orientation.signs box12112_30_gram272_right 0 0 2 3 (41831480650853) false = box12112_30_gram312_left := by decide +kernel

private def box12112_30_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram272_right 0 0 2 3 (41831480650853) true).map Grid.toRows)
private def box12112_30_gram312_right : Option (Grid 12) := box12112_30_gram312_rightRows.map Grid.ofRows
private theorem box12112_30_gram312_right_eq : splitChild? row12112Orientation.signs box12112_30_gram272_right 0 0 2 3 (41831480650853) true = box12112_30_gram312_right := by decide +kernel

private def box12112_30_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram312_left.bind (run row12112Orientation.signs 17 0xb372b263b372b2638132b37676837283726381638632b16576838652653261322130))).map Grid.toRows)
private def box12112_30_gram313_run0 : Option (Grid 12) := box12112_30_gram313_run0Rows.map Grid.ofRows
private theorem box12112_30_gram313_run0_eq : (box12112_30_gram312_left.bind (run row12112Orientation.signs 17 0xb372b263b372b2638132b37676837283726381638632b16576838652653261322130)) = box12112_30_gram313_run0 := by decide +kernel

private theorem box12112_30_gram313_run : box12112_30_gram312_left.bind (run row12112Orientation.signs 17 0xb372b263b372b2638132b37676837283726381638632b16576838652653261322130) = box12112_30_gram313_run0 :=
  box12112_30_gram313_run0_eq

private def box12112_30_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram313_run0 0 0 3 6 (10076956707081) false).map Grid.toRows)
private def box12112_30_gram313_left : Option (Grid 12) := box12112_30_gram313_leftRows.map Grid.ofRows
private theorem box12112_30_gram313_left_eq : splitChild? row12112Orientation.signs box12112_30_gram313_run0 0 0 3 6 (10076956707081) false = box12112_30_gram313_left := by decide +kernel

private def box12112_30_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram313_run0 0 0 3 6 (10076956707081) true).map Grid.toRows)
private def box12112_30_gram313_right : Option (Grid 12) := box12112_30_gram313_rightRows.map Grid.ofRows
private theorem box12112_30_gram313_right_eq : splitChild? row12112Orientation.signs box12112_30_gram313_run0 0 0 3 6 (10076956707081) true = box12112_30_gram313_right := by decide +kernel

private def box12112_30_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram313_left.bind (run row12112Orientation.signs 22 0x7263a253b37265325386a8b5a3b5a26576b3b873b563b2637263b372b8326532a3b6538676b3b26365326132))).map Grid.toRows)
private def box12112_30_gram314_run0 : Option (Grid 12) := box12112_30_gram314_run0Rows.map Grid.ofRows
private theorem box12112_30_gram314_run0_eq : (box12112_30_gram313_left.bind (run row12112Orientation.signs 22 0x7263a253b37265325386a8b5a3b5a26576b3b873b563b2637263b372b8326532a3b6538676b3b26365326132)) = box12112_30_gram314_run0 := by decide +kernel

private theorem box12112_30_gram314_run : box12112_30_gram313_left.bind (run row12112Orientation.signs 22 0x7263a253b37265325386a8b5a3b5a26576b3b873b563b2637263b372b8326532a3b6538676b3b26365326132) = box12112_30_gram314_run0 :=
  box12112_30_gram314_run0_eq

private def box12112_30_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram314_run0 0 0 2 8 (-130922616308686) false).map Grid.toRows)
private def box12112_30_gram314_left : Option (Grid 12) := box12112_30_gram314_leftRows.map Grid.ofRows
private theorem box12112_30_gram314_left_eq : splitChild? row12112Orientation.signs box12112_30_gram314_run0 0 0 2 8 (-130922616308686) false = box12112_30_gram314_left := by decide +kernel

private def box12112_30_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram314_run0 0 0 2 8 (-130922616308686) true).map Grid.toRows)
private def box12112_30_gram314_right : Option (Grid 12) := box12112_30_gram314_rightRows.map Grid.ofRows
private theorem box12112_30_gram314_right_eq : splitChild? row12112Orientation.signs box12112_30_gram314_run0 0 0 2 8 (-130922616308686) true = box12112_30_gram314_right := by decide +kernel

private def box12112_30_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram314_left.bind (run row12112Orientation.signs 16 0xb263b3725386a186a8b5b873b563b263a653b372b832a3b5a3657283b563b263))).map Grid.toRows)
private def box12112_30_gram315_run0 : Option (Grid 12) := box12112_30_gram315_run0Rows.map Grid.ofRows
private theorem box12112_30_gram315_run0_eq : (box12112_30_gram314_left.bind (run row12112Orientation.signs 16 0xb263b3725386a186a8b5b873b563b263a653b372b832a3b5a3657283b563b263)) = box12112_30_gram315_run0 := by decide +kernel

private theorem box12112_30_gram315_run : box12112_30_gram314_left.bind (run row12112Orientation.signs 16 0xb263b3725386a186a8b5b873b563b263a653b372b832a3b5a3657283b563b263) = box12112_30_gram315_run0 :=
  box12112_30_gram315_run0_eq

private def box12112_30_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram315_run0 0 0 2 3 (35853926302227) false).map Grid.toRows)
private def box12112_30_gram315_left : Option (Grid 12) := box12112_30_gram315_leftRows.map Grid.ofRows
private theorem box12112_30_gram315_left_eq : splitChild? row12112Orientation.signs box12112_30_gram315_run0 0 0 2 3 (35853926302227) false = box12112_30_gram315_left := by decide +kernel

private def box12112_30_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram315_run0 0 0 2 3 (35853926302227) true).map Grid.toRows)
private def box12112_30_gram315_right : Option (Grid 12) := box12112_30_gram315_rightRows.map Grid.ofRows
private theorem box12112_30_gram315_right_eq : splitChild? row12112Orientation.signs box12112_30_gram315_run0 0 0 2 3 (35853926302227) true = box12112_30_gram315_right := by decide +kernel

private def box12112_30_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram315_left.bind (run row12112Orientation.signs 7 0x51baa1b8a152b132813251322130))).map Grid.toRows)
private def box12112_30_gram316_run0 : Option (Grid 12) := box12112_30_gram316_run0Rows.map Grid.ofRows
private theorem box12112_30_gram316_run0_eq : (box12112_30_gram315_left.bind (run row12112Orientation.signs 7 0x51baa1b8a152b132813251322130)) = box12112_30_gram316_run0 := by decide +kernel

private theorem box12112_30_gram316_run : box12112_30_gram315_left.bind (run row12112Orientation.signs 7 0x51baa1b8a152b132813251322130) = box12112_30_gram316_run0 :=
  box12112_30_gram316_run0_eq

def box12112_30_gram316 : Tree 12 := .close 7 0x51baa1b8a152b132813251322130
private theorem box12112_30_gram316_checked : box12112_30_gram316.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram315_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram316_run (by decide +kernel)

private def box12112_30_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram315_right.bind (run row12112Orientation.signs 8 0xb1a5b5635382b3726532b13251322130))).map Grid.toRows)
private def box12112_30_gram317_run0 : Option (Grid 12) := box12112_30_gram317_run0Rows.map Grid.ofRows
private theorem box12112_30_gram317_run0_eq : (box12112_30_gram315_right.bind (run row12112Orientation.signs 8 0xb1a5b5635382b3726532b13251322130)) = box12112_30_gram317_run0 := by decide +kernel

private theorem box12112_30_gram317_run : box12112_30_gram315_right.bind (run row12112Orientation.signs 8 0xb1a5b5635382b3726532b13251322130) = box12112_30_gram317_run0 :=
  box12112_30_gram317_run0_eq

def box12112_30_gram317 : Tree 12 := .close 8 0xb1a5b5635382b3726532b13251322130
private theorem box12112_30_gram317_checked : box12112_30_gram317.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram315_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram317_run (by decide +kernel)

def box12112_30_gram315 : Tree 12 := .split 16 0xb263b3725386a186a8b5b873b563b263a653b372b832a3b5a3657283b563b263 2 3 (35853926302227) box12112_30_gram316 box12112_30_gram317
private theorem box12112_30_gram315_checked : box12112_30_gram315.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram314_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram315_run box12112_30_gram315_left_eq box12112_30_gram315_right_eq box12112_30_gram316_checked box12112_30_gram317_checked

private def box12112_30_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram314_right.bind (run row12112Orientation.signs 16 0x51baa1b8a186a8b5b1a5b873b5635163a6535382a182b372b8328632b1328132))).map Grid.toRows)
private def box12112_30_gram318_run0 : Option (Grid 12) := box12112_30_gram318_run0Rows.map Grid.ofRows
private theorem box12112_30_gram318_run0_eq : (box12112_30_gram314_right.bind (run row12112Orientation.signs 16 0x51baa1b8a186a8b5b1a5b873b5635163a6535382a182b372b8328632b1328132)) = box12112_30_gram318_run0 := by decide +kernel

private theorem box12112_30_gram318_run : box12112_30_gram314_right.bind (run row12112Orientation.signs 16 0x51baa1b8a186a8b5b1a5b873b5635163a6535382a182b372b8328632b1328132) = box12112_30_gram318_run0 :=
  box12112_30_gram318_run0_eq

def box12112_30_gram318 : Tree 12 := .close 16 0x51baa1b8a186a8b5b1a5b873b5635163a6535382a182b372b8328632b1328132
private theorem box12112_30_gram318_checked : box12112_30_gram318.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram314_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram318_run (by decide +kernel)

def box12112_30_gram314 : Tree 12 := .split 22 0x7263a253b37265325386a8b5a3b5a26576b3b873b563b2637263b372b8326532a3b6538676b3b26365326132 2 8 (-130922616308686) box12112_30_gram315 box12112_30_gram318
private theorem box12112_30_gram314_checked : box12112_30_gram314.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram313_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram314_run box12112_30_gram314_left_eq box12112_30_gram314_right_eq box12112_30_gram315_checked box12112_30_gram318_checked

private def box12112_30_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram313_right.bind (run row12112Orientation.signs 32 0x51baa1b8a186a8b5b1a5b873b563a653b372b832b13251325386a186a8b5a3b5b873b563b2637263a653b372b83265325386a3b576b3b563b2637263b3726532a3b6538676b3b26381635163863265326132))).map Grid.toRows)
private def box12112_30_gram319_run0 : Option (Grid 12) := box12112_30_gram319_run0Rows.map Grid.ofRows
private theorem box12112_30_gram319_run0_eq : (box12112_30_gram313_right.bind (run row12112Orientation.signs 32 0x51baa1b8a186a8b5b1a5b873b563a653b372b832b13251325386a186a8b5a3b5b873b563b2637263a653b372b83265325386a3b576b3b563b2637263b3726532a3b6538676b3b26381635163863265326132)) = box12112_30_gram319_run0 := by decide +kernel

private def box12112_30_gram319_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram319_run0.bind (run row12112Orientation.signs 9 0x51baa1b8a186a8b5b1a5b873b563a653b372))).map Grid.toRows)
private def box12112_30_gram319_run32 : Option (Grid 12) := box12112_30_gram319_run32Rows.map Grid.ofRows
private theorem box12112_30_gram319_run32_eq : (box12112_30_gram319_run0.bind (run row12112Orientation.signs 9 0x51baa1b8a186a8b5b1a5b873b563a653b372)) = box12112_30_gram319_run32 := by decide +kernel

private theorem box12112_30_gram319_run : box12112_30_gram313_right.bind (run row12112Orientation.signs 41 0x51baa1b8a186a8b5b1a5b873b563a653b372b832b13251325386a186a8b5a3b5b873b563b2637263a653b372b83265325386a3b576b3b563b2637263b3726532a3b6538676b3b26381635163863265326132) = box12112_30_gram319_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0x51baa1b8a186a8b5b1a5b873b563a653b372b832b13251325386a186a8b5a3b5b873b563b2637263a653b372b83265325386a3b576b3b563b2637263b3726532a3b6538676b3b26381635163863265326132 box12112_30_gram319_run0_eq (box12112_30_gram319_run32_eq)

def box12112_30_gram319 : Tree 12 := .close 41 0x51baa1b8a186a8b5b1a5b873b563a653b372b832b13251325386a186a8b5a3b5b873b563b2637263a653b372b83265325386a3b576b3b563b2637263b3726532a3b6538676b3b26381635163863265326132
private theorem box12112_30_gram319_checked : box12112_30_gram319.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram313_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram319_run (by decide +kernel)

def box12112_30_gram313 : Tree 12 := .split 17 0xb372b263b372b2638132b37676837283726381638632b16576838652653261322130 3 6 (10076956707081) box12112_30_gram314 box12112_30_gram319
private theorem box12112_30_gram313_checked : box12112_30_gram313.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram312_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram313_run box12112_30_gram313_left_eq box12112_30_gram313_right_eq box12112_30_gram314_checked box12112_30_gram319_checked

private def box12112_30_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram312_right.bind (run row12112Orientation.signs 5 0xb1628652653261322130))).map Grid.toRows)
private def box12112_30_gram320_run0 : Option (Grid 12) := box12112_30_gram320_run0Rows.map Grid.ofRows
private theorem box12112_30_gram320_run0_eq : (box12112_30_gram312_right.bind (run row12112Orientation.signs 5 0xb1628652653261322130)) = box12112_30_gram320_run0 := by decide +kernel

private theorem box12112_30_gram320_run : box12112_30_gram312_right.bind (run row12112Orientation.signs 5 0xb1628652653261322130) = box12112_30_gram320_run0 :=
  box12112_30_gram320_run0_eq

private def box12112_30_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram320_run0 0 0 3 6 (10076956707081) false).map Grid.toRows)
private def box12112_30_gram320_left : Option (Grid 12) := box12112_30_gram320_leftRows.map Grid.ofRows
private theorem box12112_30_gram320_left_eq : splitChild? row12112Orientation.signs box12112_30_gram320_run0 0 0 3 6 (10076956707081) false = box12112_30_gram320_left := by decide +kernel

private def box12112_30_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram320_run0 0 0 3 6 (10076956707081) true).map Grid.toRows)
private def box12112_30_gram320_right : Option (Grid 12) := box12112_30_gram320_rightRows.map Grid.ofRows
private theorem box12112_30_gram320_right_eq : splitChild? row12112Orientation.signs box12112_30_gram320_run0 0 0 3 6 (10076956707081) true = box12112_30_gram320_right := by decide +kernel

private def box12112_30_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram320_left.bind (run row12112Orientation.signs 3 0x726381636132))).map Grid.toRows)
private def box12112_30_gram321_run0 : Option (Grid 12) := box12112_30_gram321_run0Rows.map Grid.ofRows
private theorem box12112_30_gram321_run0_eq : (box12112_30_gram320_left.bind (run row12112Orientation.signs 3 0x726381636132)) = box12112_30_gram321_run0 := by decide +kernel

private theorem box12112_30_gram321_run : box12112_30_gram320_left.bind (run row12112Orientation.signs 3 0x726381636132) = box12112_30_gram321_run0 :=
  box12112_30_gram321_run0_eq

private def box12112_30_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram321_run0 0 0 2 8 (-130922616308686) false).map Grid.toRows)
private def box12112_30_gram321_left : Option (Grid 12) := box12112_30_gram321_leftRows.map Grid.ofRows
private theorem box12112_30_gram321_left_eq : splitChild? row12112Orientation.signs box12112_30_gram321_run0 0 0 2 8 (-130922616308686) false = box12112_30_gram321_left := by decide +kernel

private def box12112_30_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram321_run0 0 0 2 8 (-130922616308686) true).map Grid.toRows)
private def box12112_30_gram321_right : Option (Grid 12) := box12112_30_gram321_rightRows.map Grid.ofRows
private theorem box12112_30_gram321_right_eq : splitChild? row12112Orientation.signs box12112_30_gram321_run0 0 0 2 8 (-130922616308686) true = box12112_30_gram321_right := by decide +kernel

private def box12112_30_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram321_left.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b372b263b372b26372837285756376838632))).map Grid.toRows)
private def box12112_30_gram322_run0 : Option (Grid 12) := box12112_30_gram322_run0Rows.map Grid.ofRows
private theorem box12112_30_gram322_run0_eq : (box12112_30_gram321_left.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b372b263b372b26372837285756376838632)) = box12112_30_gram322_run0 := by decide +kernel

private theorem box12112_30_gram322_run : box12112_30_gram321_left.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b372b263b372b26372837285756376838632) = box12112_30_gram322_run0 :=
  box12112_30_gram322_run0_eq

private def box12112_30_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram322_run0 0 0 2 3 (47809034999479) false).map Grid.toRows)
private def box12112_30_gram322_left : Option (Grid 12) := box12112_30_gram322_leftRows.map Grid.ofRows
private theorem box12112_30_gram322_left_eq : splitChild? row12112Orientation.signs box12112_30_gram322_run0 0 0 2 3 (47809034999479) false = box12112_30_gram322_left := by decide +kernel

private def box12112_30_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram322_run0 0 0 2 3 (47809034999479) true).map Grid.toRows)
private def box12112_30_gram322_right : Option (Grid 12) := box12112_30_gram322_rightRows.map Grid.ofRows
private theorem box12112_30_gram322_right_eq : splitChild? row12112Orientation.signs box12112_30_gram322_run0 0 0 2 3 (47809034999479) true = box12112_30_gram322_right := by decide +kernel

private def box12112_30_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram322_left.bind (run row12112Orientation.signs 21 0xb1a5a1949183b563b372b172936265327132513292719286728391835382936286328132713292712130))).map Grid.toRows)
private def box12112_30_gram323_run0 : Option (Grid 12) := box12112_30_gram323_run0Rows.map Grid.ofRows
private theorem box12112_30_gram323_run0_eq : (box12112_30_gram322_left.bind (run row12112Orientation.signs 21 0xb1a5a1949183b563b372b172936265327132513292719286728391835382936286328132713292712130)) = box12112_30_gram323_run0 := by decide +kernel

private theorem box12112_30_gram323_run : box12112_30_gram322_left.bind (run row12112Orientation.signs 21 0xb1a5a1949183b563b372b172936265327132513292719286728391835382936286328132713292712130) = box12112_30_gram323_run0 :=
  box12112_30_gram323_run0_eq

def box12112_30_gram323 : Tree 12 := .close 21 0xb1a5a1949183b563b372b172936265327132513292719286728391835382936286328132713292712130
private theorem box12112_30_gram323_checked : box12112_30_gram323.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram322_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram323_run (by decide +kernel)

private def box12112_30_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram322_right.bind (run row12112Orientation.signs 17 0xb1a2a152a2b1a25151bab1a5a1949183b563b37293626532b1328132513292712130))).map Grid.toRows)
private def box12112_30_gram324_run0 : Option (Grid 12) := box12112_30_gram324_run0Rows.map Grid.ofRows
private theorem box12112_30_gram324_run0_eq : (box12112_30_gram322_right.bind (run row12112Orientation.signs 17 0xb1a2a152a2b1a25151bab1a5a1949183b563b37293626532b1328132513292712130)) = box12112_30_gram324_run0 := by decide +kernel

private theorem box12112_30_gram324_run : box12112_30_gram322_right.bind (run row12112Orientation.signs 17 0xb1a2a152a2b1a25151bab1a5a1949183b563b37293626532b1328132513292712130) = box12112_30_gram324_run0 :=
  box12112_30_gram324_run0_eq

def box12112_30_gram324 : Tree 12 := .close 17 0xb1a2a152a2b1a25151bab1a5a1949183b563b37293626532b1328132513292712130
private theorem box12112_30_gram324_checked : box12112_30_gram324.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram322_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram324_run (by decide +kernel)

def box12112_30_gram322 : Tree 12 := .split 14 0xb263b372b263b372b263b372b263b372b26372837285756376838632 2 3 (47809034999479) box12112_30_gram323 box12112_30_gram324
private theorem box12112_30_gram322_checked : box12112_30_gram322.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram321_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram322_run box12112_30_gram322_left_eq box12112_30_gram322_right_eq box12112_30_gram323_checked box12112_30_gram324_checked

private def box12112_30_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram321_right.bind (run row12112Orientation.signs 25 0x825151bab1a5b563a152b132a253b372a3b5a385a8b5b863b563b263b372b263b37265325132b27676837283538286328132))).map Grid.toRows)
private def box12112_30_gram325_run0 : Option (Grid 12) := box12112_30_gram325_run0Rows.map Grid.ofRows
private theorem box12112_30_gram325_run0_eq : (box12112_30_gram321_right.bind (run row12112Orientation.signs 25 0x825151bab1a5b563a152b132a253b372a3b5a385a8b5b863b563b263b372b263b37265325132b27676837283538286328132)) = box12112_30_gram325_run0 := by decide +kernel

private theorem box12112_30_gram325_run : box12112_30_gram321_right.bind (run row12112Orientation.signs 25 0x825151bab1a5b563a152b132a253b372a3b5a385a8b5b863b563b263b372b263b37265325132b27676837283538286328132) = box12112_30_gram325_run0 :=
  box12112_30_gram325_run0_eq

def box12112_30_gram325 : Tree 12 := .close 25 0x825151bab1a5b563a152b132a253b372a3b5a385a8b5b863b563b263b372b263b37265325132b27676837283538286328132
private theorem box12112_30_gram325_checked : box12112_30_gram325.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram321_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram325_run (by decide +kernel)

def box12112_30_gram321 : Tree 12 := .split 3 0x726381636132 2 8 (-130922616308686) box12112_30_gram322 box12112_30_gram325
private theorem box12112_30_gram321_checked : box12112_30_gram321.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram320_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram321_run box12112_30_gram321_left_eq box12112_30_gram321_right_eq box12112_30_gram322_checked box12112_30_gram325_checked

private def box12112_30_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram320_right.bind (run row12112Orientation.signs 5 0x72857563768386526532))).map Grid.toRows)
private def box12112_30_gram326_run0 : Option (Grid 12) := box12112_30_gram326_run0Rows.map Grid.ofRows
private theorem box12112_30_gram326_run0_eq : (box12112_30_gram320_right.bind (run row12112Orientation.signs 5 0x72857563768386526532)) = box12112_30_gram326_run0 := by decide +kernel

private theorem box12112_30_gram326_run : box12112_30_gram320_right.bind (run row12112Orientation.signs 5 0x72857563768386526532) = box12112_30_gram326_run0 :=
  box12112_30_gram326_run0_eq

private def box12112_30_gram326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram326_run0 0 0 2 8 (-130922616308686) false).map Grid.toRows)
private def box12112_30_gram326_left : Option (Grid 12) := box12112_30_gram326_leftRows.map Grid.ofRows
private theorem box12112_30_gram326_left_eq : splitChild? row12112Orientation.signs box12112_30_gram326_run0 0 0 2 8 (-130922616308686) false = box12112_30_gram326_left := by decide +kernel

private def box12112_30_gram326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram326_run0 0 0 2 8 (-130922616308686) true).map Grid.toRows)
private def box12112_30_gram326_right : Option (Grid 12) := box12112_30_gram326_rightRows.map Grid.ofRows
private theorem box12112_30_gram326_right_eq : splitChild? row12112Orientation.signs box12112_30_gram326_run0 0 0 2 8 (-130922616308686) true = box12112_30_gram326_right := by decide +kernel

private def box12112_30_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram326_left.bind (run row12112Orientation.signs 27 0xb263b372b263b372b263b372b263b3729183b263b37293629271b263b372b263b372713272839183b263728593627532927172838132))).map Grid.toRows)
private def box12112_30_gram327_run0 : Option (Grid 12) := box12112_30_gram327_run0Rows.map Grid.ofRows
private theorem box12112_30_gram327_run0_eq : (box12112_30_gram326_left.bind (run row12112Orientation.signs 27 0xb263b372b263b372b263b372b263b3729183b263b37293629271b263b372b263b372713272839183b263728593627532927172838132)) = box12112_30_gram327_run0 := by decide +kernel

private theorem box12112_30_gram327_run : box12112_30_gram326_left.bind (run row12112Orientation.signs 27 0xb263b372b263b372b263b372b263b3729183b263b37293629271b263b372b263b372713272839183b263728593627532927172838132) = box12112_30_gram327_run0 :=
  box12112_30_gram327_run0_eq

private def box12112_30_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram327_run0 0 0 2 3 (47809034999479) false).map Grid.toRows)
private def box12112_30_gram327_left : Option (Grid 12) := box12112_30_gram327_leftRows.map Grid.ofRows
private theorem box12112_30_gram327_left_eq : splitChild? row12112Orientation.signs box12112_30_gram327_run0 0 0 2 3 (47809034999479) false = box12112_30_gram327_left := by decide +kernel

private def box12112_30_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram327_run0 0 0 2 3 (47809034999479) true).map Grid.toRows)
private def box12112_30_gram327_right : Option (Grid 12) := box12112_30_gram327_rightRows.map Grid.ofRows
private theorem box12112_30_gram327_right_eq : splitChild? row12112Orientation.signs box12112_30_gram327_run0 0 0 2 3 (47809034999479) true = box12112_30_gram327_right := by decide +kernel

private def box12112_30_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram327_left.bind (run row12112Orientation.signs 26 0xb1a5a1949183b563b3729362a15265325132a2b19271b1a5a285a19472839183b563b2635382b37293626532b132813251322130))).map Grid.toRows)
private def box12112_30_gram328_run0 : Option (Grid 12) := box12112_30_gram328_run0Rows.map Grid.ofRows
private theorem box12112_30_gram328_run0_eq : (box12112_30_gram327_left.bind (run row12112Orientation.signs 26 0xb1a5a1949183b563b3729362a15265325132a2b19271b1a5a285a19472839183b563b2635382b37293626532b132813251322130)) = box12112_30_gram328_run0 := by decide +kernel

private theorem box12112_30_gram328_run : box12112_30_gram327_left.bind (run row12112Orientation.signs 26 0xb1a5a1949183b563b3729362a15265325132a2b19271b1a5a285a19472839183b563b2635382b37293626532b132813251322130) = box12112_30_gram328_run0 :=
  box12112_30_gram328_run0_eq

def box12112_30_gram328 : Tree 12 := .close 26 0xb1a5a1949183b563b3729362a15265325132a2b19271b1a5a285a19472839183b563b2635382b37293626532b132813251322130
private theorem box12112_30_gram328_checked : box12112_30_gram328.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram327_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram328_run (by decide +kernel)

private def box12112_30_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram327_right.bind (run row12112Orientation.signs 15 0x523151bab1a5a1949183b5635382b37293626532b1328132513292712130))).map Grid.toRows)
private def box12112_30_gram329_run0 : Option (Grid 12) := box12112_30_gram329_run0Rows.map Grid.ofRows
private theorem box12112_30_gram329_run0_eq : (box12112_30_gram327_right.bind (run row12112Orientation.signs 15 0x523151bab1a5a1949183b5635382b37293626532b1328132513292712130)) = box12112_30_gram329_run0 := by decide +kernel

private theorem box12112_30_gram329_run : box12112_30_gram327_right.bind (run row12112Orientation.signs 15 0x523151bab1a5a1949183b5635382b37293626532b1328132513292712130) = box12112_30_gram329_run0 :=
  box12112_30_gram329_run0_eq

def box12112_30_gram329 : Tree 12 := .close 15 0x523151bab1a5a1949183b5635382b37293626532b1328132513292712130
private theorem box12112_30_gram329_checked : box12112_30_gram329.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram327_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram329_run (by decide +kernel)

def box12112_30_gram327 : Tree 12 := .split 27 0xb263b372b263b372b263b372b263b3729183b263b37293629271b263b372b263b372713272839183b263728593627532927172838132 2 3 (47809034999479) box12112_30_gram328 box12112_30_gram329
private theorem box12112_30_gram327_checked : box12112_30_gram327.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram326_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram327_run box12112_30_gram327_left_eq box12112_30_gram327_right_eq box12112_30_gram328_checked box12112_30_gram329_checked

private def box12112_30_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram326_right.bind (run row12112Orientation.signs 25 0x51baa1b5b1a5b563b372a1526532b1325132a2b85386a8b5b873b863b563b263b3726532b263b3725386b276768372838632))).map Grid.toRows)
private def box12112_30_gram330_run0 : Option (Grid 12) := box12112_30_gram330_run0Rows.map Grid.ofRows
private theorem box12112_30_gram330_run0_eq : (box12112_30_gram326_right.bind (run row12112Orientation.signs 25 0x51baa1b5b1a5b563b372a1526532b1325132a2b85386a8b5b873b863b563b263b3726532b263b3725386b276768372838632)) = box12112_30_gram330_run0 := by decide +kernel

private theorem box12112_30_gram330_run : box12112_30_gram326_right.bind (run row12112Orientation.signs 25 0x51baa1b5b1a5b563b372a1526532b1325132a2b85386a8b5b873b863b563b263b3726532b263b3725386b276768372838632) = box12112_30_gram330_run0 :=
  box12112_30_gram330_run0_eq

def box12112_30_gram330 : Tree 12 := .close 25 0x51baa1b5b1a5b563b372a1526532b1325132a2b85386a8b5b873b863b563b263b3726532b263b3725386b276768372838632
private theorem box12112_30_gram330_checked : box12112_30_gram330.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram326_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram330_run (by decide +kernel)

def box12112_30_gram326 : Tree 12 := .split 5 0x72857563768386526532 2 8 (-130922616308686) box12112_30_gram327 box12112_30_gram330
private theorem box12112_30_gram326_checked : box12112_30_gram326.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram320_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram326_run box12112_30_gram326_left_eq box12112_30_gram326_right_eq box12112_30_gram327_checked box12112_30_gram330_checked

def box12112_30_gram320 : Tree 12 := .split 5 0xb1628652653261322130 3 6 (10076956707081) box12112_30_gram321 box12112_30_gram326
private theorem box12112_30_gram320_checked : box12112_30_gram320.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram312_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram320_run box12112_30_gram320_left_eq box12112_30_gram320_right_eq box12112_30_gram321_checked box12112_30_gram326_checked

def box12112_30_gram312 : Tree 12 := .split 0 0x0 2 3 (41831480650853) box12112_30_gram313 box12112_30_gram320
theorem box12112_30_gram312_checked : box12112_30_gram312.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram272_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram312_run box12112_30_gram312_left_eq box12112_30_gram312_right_eq box12112_30_gram313_checked box12112_30_gram320_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
