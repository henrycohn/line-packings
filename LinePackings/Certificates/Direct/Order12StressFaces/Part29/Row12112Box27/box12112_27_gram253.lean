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
private theorem box12112_27_gram253_run : box12112_27_gram211_right.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram211_right :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram211_right

private def box12112_27_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram211_right 0 0 2 3 (40611498548930) false).map Grid.toRows)
private def box12112_27_gram253_left : Option (Grid 12) := box12112_27_gram253_leftRows.map Grid.ofRows
private theorem box12112_27_gram253_left_eq : splitChild? row12112Orientation.signs box12112_27_gram211_right 0 0 2 3 (40611498548930) false = box12112_27_gram253_left := by decide +kernel

private def box12112_27_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram211_right 0 0 2 3 (40611498548930) true).map Grid.toRows)
private def box12112_27_gram253_right : Option (Grid 12) := box12112_27_gram253_rightRows.map Grid.ofRows
private theorem box12112_27_gram253_right_eq : splitChild? row12112Orientation.signs box12112_27_gram211_right 0 0 2 3 (40611498548930) true = box12112_27_gram253_right := by decide +kernel

private def box12112_27_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram253_left.bind (run row12112Orientation.signs 11 0xb263b372b276b1658163863276327283865265322130))).map Grid.toRows)
private def box12112_27_gram254_run0 : Option (Grid 12) := box12112_27_gram254_run0Rows.map Grid.ofRows
private theorem box12112_27_gram254_run0_eq : (box12112_27_gram253_left.bind (run row12112Orientation.signs 11 0xb263b372b276b1658163863276327283865265322130)) = box12112_27_gram254_run0 := by decide +kernel

private theorem box12112_27_gram254_run : box12112_27_gram253_left.bind (run row12112Orientation.signs 11 0xb263b372b276b1658163863276327283865265322130) = box12112_27_gram254_run0 :=
  box12112_27_gram254_run0_eq

private def box12112_27_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram254_run0 0 0 3 6 (-14799633971490) false).map Grid.toRows)
private def box12112_27_gram254_left : Option (Grid 12) := box12112_27_gram254_leftRows.map Grid.ofRows
private theorem box12112_27_gram254_left_eq : splitChild? row12112Orientation.signs box12112_27_gram254_run0 0 0 3 6 (-14799633971490) false = box12112_27_gram254_left := by decide +kernel

private def box12112_27_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram254_run0 0 0 3 6 (-14799633971490) true).map Grid.toRows)
private def box12112_27_gram254_right : Option (Grid 12) := box12112_27_gram254_rightRows.map Grid.ofRows
private theorem box12112_27_gram254_right_eq : splitChild? row12112Orientation.signs box12112_27_gram254_run0 0 0 3 6 (-14799633971490) true = box12112_27_gram254_right := by decide +kernel

private def box12112_27_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram254_left.bind (run row12112Orientation.signs 7 0xb263b372b263b372b263b3726132))).map Grid.toRows)
private def box12112_27_gram255_run0 : Option (Grid 12) := box12112_27_gram255_run0Rows.map Grid.ofRows
private theorem box12112_27_gram255_run0_eq : (box12112_27_gram254_left.bind (run row12112Orientation.signs 7 0xb263b372b263b372b263b3726132)) = box12112_27_gram255_run0 := by decide +kernel

private theorem box12112_27_gram255_run : box12112_27_gram254_left.bind (run row12112Orientation.signs 7 0xb263b372b263b372b263b3726132) = box12112_27_gram255_run0 :=
  box12112_27_gram255_run0_eq

private def box12112_27_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram255_run0 0 0 2 8 (-129890654105475) false).map Grid.toRows)
private def box12112_27_gram255_left : Option (Grid 12) := box12112_27_gram255_leftRows.map Grid.ofRows
private theorem box12112_27_gram255_left_eq : splitChild? row12112Orientation.signs box12112_27_gram255_run0 0 0 2 8 (-129890654105475) false = box12112_27_gram255_left := by decide +kernel

private def box12112_27_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram255_run0 0 0 2 8 (-129890654105475) true).map Grid.toRows)
private def box12112_27_gram255_right : Option (Grid 12) := box12112_27_gram255_rightRows.map Grid.ofRows
private theorem box12112_27_gram255_right_eq : splitChild? row12112Orientation.signs box12112_27_gram255_run0 0 0 2 8 (-129890654105475) true = box12112_27_gram255_right := by decide +kernel

private def box12112_27_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram255_left.bind (run row12112Orientation.signs 13 0xa285b263b372a8b5b873b563b2635163b372653272835382b832))).map Grid.toRows)
private def box12112_27_gram256_run0 : Option (Grid 12) := box12112_27_gram256_run0Rows.map Grid.ofRows
private theorem box12112_27_gram256_run0_eq : (box12112_27_gram255_left.bind (run row12112Orientation.signs 13 0xa285b263b372a8b5b873b563b2635163b372653272835382b832)) = box12112_27_gram256_run0 := by decide +kernel

private theorem box12112_27_gram256_run : box12112_27_gram255_left.bind (run row12112Orientation.signs 13 0xa285b263b372a8b5b873b563b2635163b372653272835382b832) = box12112_27_gram256_run0 :=
  box12112_27_gram256_run0_eq

private def box12112_27_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram256_run0 0 0 2 3 (34420791643567) false).map Grid.toRows)
private def box12112_27_gram256_left : Option (Grid 12) := box12112_27_gram256_leftRows.map Grid.ofRows
private theorem box12112_27_gram256_left_eq : splitChild? row12112Orientation.signs box12112_27_gram256_run0 0 0 2 3 (34420791643567) false = box12112_27_gram256_left := by decide +kernel

private def box12112_27_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram256_run0 0 0 2 3 (34420791643567) true).map Grid.toRows)
private def box12112_27_gram256_right : Option (Grid 12) := box12112_27_gram256_rightRows.map Grid.ofRows
private theorem box12112_27_gram256_right_eq : splitChild? row12112Orientation.signs box12112_27_gram256_run0 0 0 2 3 (34420791643567) true = box12112_27_gram256_right := by decide +kernel

private def box12112_27_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram256_left.bind (run row12112Orientation.signs 16 0x51baa1b8a8b5b873b56381635382b372a152b83286326532b132813251322130))).map Grid.toRows)
private def box12112_27_gram257_run0 : Option (Grid 12) := box12112_27_gram257_run0Rows.map Grid.ofRows
private theorem box12112_27_gram257_run0_eq : (box12112_27_gram256_left.bind (run row12112Orientation.signs 16 0x51baa1b8a8b5b873b56381635382b372a152b83286326532b132813251322130)) = box12112_27_gram257_run0 := by decide +kernel

private theorem box12112_27_gram257_run : box12112_27_gram256_left.bind (run row12112Orientation.signs 16 0x51baa1b8a8b5b873b56381635382b372a152b83286326532b132813251322130) = box12112_27_gram257_run0 :=
  box12112_27_gram257_run0_eq

def box12112_27_gram257 : Tree 12 := .close 16 0x51baa1b8a8b5b873b56381635382b372a152b83286326532b132813251322130
private theorem box12112_27_gram257_checked : box12112_27_gram257.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram256_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram257_run (by decide +kernel)

private def box12112_27_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram256_right.bind (run row12112Orientation.signs 6 0x51bab1a5a152b13251322130))).map Grid.toRows)
private def box12112_27_gram258_run0 : Option (Grid 12) := box12112_27_gram258_run0Rows.map Grid.ofRows
private theorem box12112_27_gram258_run0_eq : (box12112_27_gram256_right.bind (run row12112Orientation.signs 6 0x51bab1a5a152b13251322130)) = box12112_27_gram258_run0 := by decide +kernel

private theorem box12112_27_gram258_run : box12112_27_gram256_right.bind (run row12112Orientation.signs 6 0x51bab1a5a152b13251322130) = box12112_27_gram258_run0 :=
  box12112_27_gram258_run0_eq

def box12112_27_gram258 : Tree 12 := .close 6 0x51bab1a5a152b13251322130
private theorem box12112_27_gram258_checked : box12112_27_gram258.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram256_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram258_run (by decide +kernel)

def box12112_27_gram256 : Tree 12 := .split 13 0xa285b263b372a8b5b873b563b2635163b372653272835382b832 2 3 (34420791643567) box12112_27_gram257 box12112_27_gram258
private theorem box12112_27_gram256_checked : box12112_27_gram256.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram255_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram256_run box12112_27_gram256_left_eq box12112_27_gram256_right_eq box12112_27_gram257_checked box12112_27_gram258_checked

private def box12112_27_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram255_right.bind (run row12112Orientation.signs 28 0x51baa1b8a187a8b5a7b5b1a5b873b5635163a182b83275326532b1325132a2b8b3875386a8b5b873b563b372653272835382b83286328132))).map Grid.toRows)
private def box12112_27_gram259_run0 : Option (Grid 12) := box12112_27_gram259_run0Rows.map Grid.ofRows
private theorem box12112_27_gram259_run0_eq : (box12112_27_gram255_right.bind (run row12112Orientation.signs 28 0x51baa1b8a187a8b5a7b5b1a5b873b5635163a182b83275326532b1325132a2b8b3875386a8b5b873b563b372653272835382b83286328132)) = box12112_27_gram259_run0 := by decide +kernel

private theorem box12112_27_gram259_run : box12112_27_gram255_right.bind (run row12112Orientation.signs 28 0x51baa1b8a187a8b5a7b5b1a5b873b5635163a182b83275326532b1325132a2b8b3875386a8b5b873b563b372653272835382b83286328132) = box12112_27_gram259_run0 :=
  box12112_27_gram259_run0_eq

def box12112_27_gram259 : Tree 12 := .close 28 0x51baa1b8a187a8b5a7b5b1a5b873b5635163a182b83275326532b1325132a2b8b3875386a8b5b873b563b372653272835382b83286328132
private theorem box12112_27_gram259_checked : box12112_27_gram259.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram255_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram259_run (by decide +kernel)

def box12112_27_gram255 : Tree 12 := .split 7 0xb263b372b263b372b263b3726132 2 8 (-129890654105475) box12112_27_gram256 box12112_27_gram259
private theorem box12112_27_gram255_checked : box12112_27_gram255.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram254_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram255_run box12112_27_gram255_left_eq box12112_27_gram255_right_eq box12112_27_gram256_checked box12112_27_gram259_checked

private def box12112_27_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram254_right.bind (run row12112Orientation.signs 32 0xa265a6b3a253b3725386a8b5a3b58673b563b2637263b372b832653276b3b873b263b372a3855386a8b5b873b563b263b372b83265325386b263b372863265326132))).map Grid.toRows)
private def box12112_27_gram260_run0 : Option (Grid 12) := box12112_27_gram260_run0Rows.map Grid.ofRows
private theorem box12112_27_gram260_run0_eq : (box12112_27_gram254_right.bind (run row12112Orientation.signs 32 0xa265a6b3a253b3725386a8b5a3b58673b563b2637263b372b832653276b3b873b263b372a3855386a8b5b873b563b263b372b83265325386b263b372863265326132)) = box12112_27_gram260_run0 := by decide +kernel

private def box12112_27_gram260_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram260_run0.bind (run row12112Orientation.signs 1 0xa265))).map Grid.toRows)
private def box12112_27_gram260_run32 : Option (Grid 12) := box12112_27_gram260_run32Rows.map Grid.ofRows
private theorem box12112_27_gram260_run32_eq : (box12112_27_gram260_run0.bind (run row12112Orientation.signs 1 0xa265)) = box12112_27_gram260_run32 := by decide +kernel

private theorem box12112_27_gram260_run : box12112_27_gram254_right.bind (run row12112Orientation.signs 33 0xa265a6b3a253b3725386a8b5a3b58673b563b2637263b372b832653276b3b873b263b372a3855386a8b5b873b563b263b372b83265325386b263b372863265326132) = box12112_27_gram260_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0xa265a6b3a253b3725386a8b5a3b58673b563b2637263b372b832653276b3b873b263b372a3855386a8b5b873b563b263b372b83265325386b263b372863265326132 box12112_27_gram260_run0_eq (box12112_27_gram260_run32_eq)

private def box12112_27_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram260_run32 0 0 2 8 (-129890654105475) false).map Grid.toRows)
private def box12112_27_gram260_left : Option (Grid 12) := box12112_27_gram260_leftRows.map Grid.ofRows
private theorem box12112_27_gram260_left_eq : splitChild? row12112Orientation.signs box12112_27_gram260_run32 0 0 2 8 (-129890654105475) false = box12112_27_gram260_left := by decide +kernel

private def box12112_27_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram260_run32 0 0 2 8 (-129890654105475) true).map Grid.toRows)
private def box12112_27_gram260_right : Option (Grid 12) := box12112_27_gram260_rightRows.map Grid.ofRows
private theorem box12112_27_gram260_right_eq : splitChild? row12112Orientation.signs box12112_27_gram260_run32 0 0 2 8 (-129890654105475) true = box12112_27_gram260_right := by decide +kernel

private theorem box12112_27_gram261_run : box12112_27_gram260_left.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram260_left :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram260_left

private def box12112_27_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram260_left 0 0 2 3 (34420791643567) false).map Grid.toRows)
private def box12112_27_gram261_left : Option (Grid 12) := box12112_27_gram261_leftRows.map Grid.ofRows
private theorem box12112_27_gram261_left_eq : splitChild? row12112Orientation.signs box12112_27_gram260_left 0 0 2 3 (34420791643567) false = box12112_27_gram261_left := by decide +kernel

private def box12112_27_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram260_left 0 0 2 3 (34420791643567) true).map Grid.toRows)
private def box12112_27_gram261_right : Option (Grid 12) := box12112_27_gram261_rightRows.map Grid.ofRows
private theorem box12112_27_gram261_right_eq : splitChild? row12112Orientation.signs box12112_27_gram260_left 0 0 2 3 (34420791643567) true = box12112_27_gram261_right := by decide +kernel

private def box12112_27_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram261_left.bind (run row12112Orientation.signs 8 0x51baa1b85163a182b132813261322130))).map Grid.toRows)
private def box12112_27_gram262_run0 : Option (Grid 12) := box12112_27_gram262_run0Rows.map Grid.ofRows
private theorem box12112_27_gram262_run0_eq : (box12112_27_gram261_left.bind (run row12112Orientation.signs 8 0x51baa1b85163a182b132813261322130)) = box12112_27_gram262_run0 := by decide +kernel

private theorem box12112_27_gram262_run : box12112_27_gram261_left.bind (run row12112Orientation.signs 8 0x51baa1b85163a182b132813261322130) = box12112_27_gram262_run0 :=
  box12112_27_gram262_run0_eq

def box12112_27_gram262 : Tree 12 := .close 8 0x51baa1b85163a182b132813261322130
private theorem box12112_27_gram262_checked : box12112_27_gram262.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram261_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram262_run (by decide +kernel)

private def box12112_27_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram261_right.bind (run row12112Orientation.signs 6 0xb1a5b563a152b13251322130))).map Grid.toRows)
private def box12112_27_gram263_run0 : Option (Grid 12) := box12112_27_gram263_run0Rows.map Grid.ofRows
private theorem box12112_27_gram263_run0_eq : (box12112_27_gram261_right.bind (run row12112Orientation.signs 6 0xb1a5b563a152b13251322130)) = box12112_27_gram263_run0 := by decide +kernel

private theorem box12112_27_gram263_run : box12112_27_gram261_right.bind (run row12112Orientation.signs 6 0xb1a5b563a152b13251322130) = box12112_27_gram263_run0 :=
  box12112_27_gram263_run0_eq

def box12112_27_gram263 : Tree 12 := .close 6 0xb1a5b563a152b13251322130
private theorem box12112_27_gram263_checked : box12112_27_gram263.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram261_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram263_run (by decide +kernel)

def box12112_27_gram261 : Tree 12 := .split 0 0x0 2 3 (34420791643567) box12112_27_gram262 box12112_27_gram263
private theorem box12112_27_gram261_checked : box12112_27_gram261.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram260_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram261_run box12112_27_gram261_left_eq box12112_27_gram261_right_eq box12112_27_gram262_checked box12112_27_gram263_checked

private def box12112_27_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram260_right.bind (run row12112Orientation.signs 16 0x51baa1b8a186a8b5b1a5b873b5635163a6535382a182b83286326532b1328132))).map Grid.toRows)
private def box12112_27_gram264_run0 : Option (Grid 12) := box12112_27_gram264_run0Rows.map Grid.ofRows
private theorem box12112_27_gram264_run0_eq : (box12112_27_gram260_right.bind (run row12112Orientation.signs 16 0x51baa1b8a186a8b5b1a5b873b5635163a6535382a182b83286326532b1328132)) = box12112_27_gram264_run0 := by decide +kernel

private theorem box12112_27_gram264_run : box12112_27_gram260_right.bind (run row12112Orientation.signs 16 0x51baa1b8a186a8b5b1a5b873b5635163a6535382a182b83286326532b1328132) = box12112_27_gram264_run0 :=
  box12112_27_gram264_run0_eq

def box12112_27_gram264 : Tree 12 := .close 16 0x51baa1b8a186a8b5b1a5b873b5635163a6535382a182b83286326532b1328132
private theorem box12112_27_gram264_checked : box12112_27_gram264.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram260_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram264_run (by decide +kernel)

def box12112_27_gram260 : Tree 12 := .split 33 0xa265a6b3a253b3725386a8b5a3b58673b563b2637263b372b832653276b3b873b263b372a3855386a8b5b873b563b263b372b83265325386b263b372863265326132 2 8 (-129890654105475) box12112_27_gram261 box12112_27_gram264
private theorem box12112_27_gram260_checked : box12112_27_gram260.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram254_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram260_run box12112_27_gram260_left_eq box12112_27_gram260_right_eq box12112_27_gram261_checked box12112_27_gram264_checked

def box12112_27_gram254 : Tree 12 := .split 11 0xb263b372b276b1658163863276327283865265322130 3 6 (-14799633971490) box12112_27_gram255 box12112_27_gram260
private theorem box12112_27_gram254_checked : box12112_27_gram254.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram253_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram254_run box12112_27_gram254_left_eq box12112_27_gram254_right_eq box12112_27_gram255_checked box12112_27_gram260_checked

private def box12112_27_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram253_right.bind (run row12112Orientation.signs 2 0x51322130))).map Grid.toRows)
private def box12112_27_gram265_run0 : Option (Grid 12) := box12112_27_gram265_run0Rows.map Grid.ofRows
private theorem box12112_27_gram265_run0_eq : (box12112_27_gram253_right.bind (run row12112Orientation.signs 2 0x51322130)) = box12112_27_gram265_run0 := by decide +kernel

private theorem box12112_27_gram265_run : box12112_27_gram253_right.bind (run row12112Orientation.signs 2 0x51322130) = box12112_27_gram265_run0 :=
  box12112_27_gram265_run0_eq

private def box12112_27_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram265_run0 0 0 3 6 (-14799633971490) false).map Grid.toRows)
private def box12112_27_gram265_left : Option (Grid 12) := box12112_27_gram265_leftRows.map Grid.ofRows
private theorem box12112_27_gram265_left_eq : splitChild? row12112Orientation.signs box12112_27_gram265_run0 0 0 3 6 (-14799633971490) false = box12112_27_gram265_left := by decide +kernel

private def box12112_27_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram265_run0 0 0 3 6 (-14799633971490) true).map Grid.toRows)
private def box12112_27_gram265_right : Option (Grid 12) := box12112_27_gram265_rightRows.map Grid.ofRows
private theorem box12112_27_gram265_right_eq : splitChild? row12112Orientation.signs box12112_27_gram265_run0 0 0 3 6 (-14799633971490) true = box12112_27_gram265_right := by decide +kernel

private def box12112_27_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram265_left.bind (run row12112Orientation.signs 7 0x816386737632b165728372638632))).map Grid.toRows)
private def box12112_27_gram266_run0 : Option (Grid 12) := box12112_27_gram266_run0Rows.map Grid.ofRows
private theorem box12112_27_gram266_run0_eq : (box12112_27_gram265_left.bind (run row12112Orientation.signs 7 0x816386737632b165728372638632)) = box12112_27_gram266_run0 := by decide +kernel

private theorem box12112_27_gram266_run : box12112_27_gram265_left.bind (run row12112Orientation.signs 7 0x816386737632b165728372638632) = box12112_27_gram266_run0 :=
  box12112_27_gram266_run0_eq

private def box12112_27_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram266_run0 0 0 2 8 (-129890654105475) false).map Grid.toRows)
private def box12112_27_gram266_left : Option (Grid 12) := box12112_27_gram266_leftRows.map Grid.ofRows
private theorem box12112_27_gram266_left_eq : splitChild? row12112Orientation.signs box12112_27_gram266_run0 0 0 2 8 (-129890654105475) false = box12112_27_gram266_left := by decide +kernel

private def box12112_27_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram266_run0 0 0 2 8 (-129890654105475) true).map Grid.toRows)
private def box12112_27_gram266_right : Option (Grid 12) := box12112_27_gram266_rightRows.map Grid.ofRows
private theorem box12112_27_gram266_right_eq : splitChild? row12112Orientation.signs box12112_27_gram266_run0 0 0 2 8 (-129890654105475) true = box12112_27_gram266_right := by decide +kernel

private def box12112_27_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram266_left.bind (run row12112Orientation.signs 6 0x917271329286728381638632))).map Grid.toRows)
private def box12112_27_gram267_run0 : Option (Grid 12) := box12112_27_gram267_run0Rows.map Grid.ofRows
private theorem box12112_27_gram267_run0_eq : (box12112_27_gram266_left.bind (run row12112Orientation.signs 6 0x917271329286728381638632)) = box12112_27_gram267_run0 := by decide +kernel

private theorem box12112_27_gram267_run : box12112_27_gram266_left.bind (run row12112Orientation.signs 6 0x917271329286728381638632) = box12112_27_gram267_run0 :=
  box12112_27_gram267_run0_eq

private def box12112_27_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram267_run0 0 0 2 3 (46802205454293) false).map Grid.toRows)
private def box12112_27_gram267_left : Option (Grid 12) := box12112_27_gram267_leftRows.map Grid.ofRows
private theorem box12112_27_gram267_left_eq : splitChild? row12112Orientation.signs box12112_27_gram267_run0 0 0 2 3 (46802205454293) false = box12112_27_gram267_left := by decide +kernel

private def box12112_27_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram267_run0 0 0 2 3 (46802205454293) true).map Grid.toRows)
private def box12112_27_gram267_right : Option (Grid 12) := box12112_27_gram267_rightRows.map Grid.ofRows
private theorem box12112_27_gram267_right_eq : splitChild? row12112Orientation.signs box12112_27_gram267_run0 0 0 2 3 (46802205454293) true = box12112_27_gram267_right := by decide +kernel

private def box12112_27_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram267_left.bind (run row12112Orientation.signs 19 0x21b7b1a5b563b263b372653271325132b276a194768372839183538293628632813292712130))).map Grid.toRows)
private def box12112_27_gram268_run0 : Option (Grid 12) := box12112_27_gram268_run0Rows.map Grid.ofRows
private theorem box12112_27_gram268_run0_eq : (box12112_27_gram267_left.bind (run row12112Orientation.signs 19 0x21b7b1a5b563b263b372653271325132b276a194768372839183538293628632813292712130)) = box12112_27_gram268_run0 := by decide +kernel

private theorem box12112_27_gram268_run : box12112_27_gram267_left.bind (run row12112Orientation.signs 19 0x21b7b1a5b563b263b372653271325132b276a194768372839183538293628632813292712130) = box12112_27_gram268_run0 :=
  box12112_27_gram268_run0_eq

def box12112_27_gram268 : Tree 12 := .close 19 0x21b7b1a5b563b263b372653271325132b276a194768372839183538293628632813292712130
private theorem box12112_27_gram268_checked : box12112_27_gram268.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram267_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram268_run (by decide +kernel)

private def box12112_27_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram267_right.bind (run row12112Orientation.signs 24 0x916464818690819690868692849192719071819692869086728391838063936286328132713261327032603292712130))).map Grid.toRows)
private def box12112_27_gram269_run0 : Option (Grid 12) := box12112_27_gram269_run0Rows.map Grid.ofRows
private theorem box12112_27_gram269_run0_eq : (box12112_27_gram267_right.bind (run row12112Orientation.signs 24 0x916464818690819690868692849192719071819692869086728391838063936286328132713261327032603292712130)) = box12112_27_gram269_run0 := by decide +kernel

private theorem box12112_27_gram269_run : box12112_27_gram267_right.bind (run row12112Orientation.signs 24 0x916464818690819690868692849192719071819692869086728391838063936286328132713261327032603292712130) = box12112_27_gram269_run0 :=
  box12112_27_gram269_run0_eq

def box12112_27_gram269 : Tree 12 := .close 24 0x916464818690819690868692849192719071819692869086728391838063936286328132713261327032603292712130
private theorem box12112_27_gram269_checked : box12112_27_gram269.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram267_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram269_run (by decide +kernel)

def box12112_27_gram267 : Tree 12 := .split 6 0x917271329286728381638632 2 3 (46802205454293) box12112_27_gram268 box12112_27_gram269
private theorem box12112_27_gram267_checked : box12112_27_gram267.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram266_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram267_run box12112_27_gram267_left_eq box12112_27_gram267_right_eq box12112_27_gram268_checked box12112_27_gram269_checked

private def box12112_27_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram266_right.bind (run row12112Orientation.signs 17 0xb372a285a8b5b873b863b563b263b372b263b37265329286b2767683728353828632))).map Grid.toRows)
private def box12112_27_gram270_run0 : Option (Grid 12) := box12112_27_gram270_run0Rows.map Grid.ofRows
private theorem box12112_27_gram270_run0_eq : (box12112_27_gram266_right.bind (run row12112Orientation.signs 17 0xb372a285a8b5b873b863b563b263b372b263b37265329286b2767683728353828632)) = box12112_27_gram270_run0 := by decide +kernel

private theorem box12112_27_gram270_run : box12112_27_gram266_right.bind (run row12112Orientation.signs 17 0xb372a285a8b5b873b863b563b263b372b263b37265329286b2767683728353828632) = box12112_27_gram270_run0 :=
  box12112_27_gram270_run0_eq

private def box12112_27_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram270_run0 0 0 2 3 (46802205454293) false).map Grid.toRows)
private def box12112_27_gram270_left : Option (Grid 12) := box12112_27_gram270_leftRows.map Grid.ofRows
private theorem box12112_27_gram270_left_eq : splitChild? row12112Orientation.signs box12112_27_gram270_run0 0 0 2 3 (46802205454293) false = box12112_27_gram270_left := by decide +kernel

private def box12112_27_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram270_run0 0 0 2 3 (46802205454293) true).map Grid.toRows)
private def box12112_27_gram270_right : Option (Grid 12) := box12112_27_gram270_rightRows.map Grid.ofRows
private theorem box12112_27_gram270_right_eq : splitChild? row12112Orientation.signs box12112_27_gram270_run0 0 0 2 3 (46802205454293) true = box12112_27_gram270_right := by decide +kernel

private def box12112_27_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram270_left.bind (run row12112Orientation.signs 12 0xb1a5a194b563538291825182a1526532b132813251322130))).map Grid.toRows)
private def box12112_27_gram271_run0 : Option (Grid 12) := box12112_27_gram271_run0Rows.map Grid.ofRows
private theorem box12112_27_gram271_run0_eq : (box12112_27_gram270_left.bind (run row12112Orientation.signs 12 0xb1a5a194b563538291825182a1526532b132813251322130)) = box12112_27_gram271_run0 := by decide +kernel

private theorem box12112_27_gram271_run : box12112_27_gram270_left.bind (run row12112Orientation.signs 12 0xb1a5a194b563538291825182a1526532b132813251322130) = box12112_27_gram271_run0 :=
  box12112_27_gram271_run0_eq

def box12112_27_gram271 : Tree 12 := .close 12 0xb1a5a194b563538291825182a1526532b132813251322130
private theorem box12112_27_gram271_checked : box12112_27_gram271.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram270_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram271_run (by decide +kernel)

private def box12112_27_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram270_right.bind (run row12112Orientation.signs 8 0xb1a5a1949182a152b132813251322130))).map Grid.toRows)
private def box12112_27_gram272_run0 : Option (Grid 12) := box12112_27_gram272_run0Rows.map Grid.ofRows
private theorem box12112_27_gram272_run0_eq : (box12112_27_gram270_right.bind (run row12112Orientation.signs 8 0xb1a5a1949182a152b132813251322130)) = box12112_27_gram272_run0 := by decide +kernel

private theorem box12112_27_gram272_run : box12112_27_gram270_right.bind (run row12112Orientation.signs 8 0xb1a5a1949182a152b132813251322130) = box12112_27_gram272_run0 :=
  box12112_27_gram272_run0_eq

def box12112_27_gram272 : Tree 12 := .close 8 0xb1a5a1949182a152b132813251322130
private theorem box12112_27_gram272_checked : box12112_27_gram272.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram270_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram272_run (by decide +kernel)

def box12112_27_gram270 : Tree 12 := .split 17 0xb372a285a8b5b873b863b563b263b372b263b37265329286b2767683728353828632 2 3 (46802205454293) box12112_27_gram271 box12112_27_gram272
private theorem box12112_27_gram270_checked : box12112_27_gram270.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram266_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram270_run box12112_27_gram270_left_eq box12112_27_gram270_right_eq box12112_27_gram271_checked box12112_27_gram272_checked

def box12112_27_gram266 : Tree 12 := .split 7 0x816386737632b165728372638632 2 8 (-129890654105475) box12112_27_gram267 box12112_27_gram270
private theorem box12112_27_gram266_checked : box12112_27_gram266.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram265_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram266_run box12112_27_gram266_left_eq box12112_27_gram266_right_eq box12112_27_gram267_checked box12112_27_gram270_checked

private def box12112_27_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram265_right.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_27_gram273_run0 : Option (Grid 12) := box12112_27_gram273_run0Rows.map Grid.ofRows
private theorem box12112_27_gram273_run0_eq : (box12112_27_gram265_right.bind (run row12112Orientation.signs 1 0x8652)) = box12112_27_gram273_run0 := by decide +kernel

private theorem box12112_27_gram273_run : box12112_27_gram265_right.bind (run row12112Orientation.signs 1 0x8652) = box12112_27_gram273_run0 :=
  box12112_27_gram273_run0_eq

private def box12112_27_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram273_run0 0 0 2 8 (-129890654105475) false).map Grid.toRows)
private def box12112_27_gram273_left : Option (Grid 12) := box12112_27_gram273_leftRows.map Grid.ofRows
private theorem box12112_27_gram273_left_eq : splitChild? row12112Orientation.signs box12112_27_gram273_run0 0 0 2 8 (-129890654105475) false = box12112_27_gram273_left := by decide +kernel

private def box12112_27_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram273_run0 0 0 2 8 (-129890654105475) true).map Grid.toRows)
private def box12112_27_gram273_right : Option (Grid 12) := box12112_27_gram273_rightRows.map Grid.ofRows
private theorem box12112_27_gram273_right_eq : splitChild? row12112Orientation.signs box12112_27_gram273_run0 0 0 2 8 (-129890654105475) true = box12112_27_gram273_right := by decide +kernel

private def box12112_27_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram273_left.bind (run row12112Orientation.signs 27 0xb263b372b263b372b263b3729183b263b37293628132713292719286b2767683728386327285b1658652815265325132752172835382))).map Grid.toRows)
private def box12112_27_gram274_run0 : Option (Grid 12) := box12112_27_gram274_run0Rows.map Grid.ofRows
private theorem box12112_27_gram274_run0_eq : (box12112_27_gram273_left.bind (run row12112Orientation.signs 27 0xb263b372b263b372b263b3729183b263b37293628132713292719286b2767683728386327285b1658652815265325132752172835382)) = box12112_27_gram274_run0 := by decide +kernel

private theorem box12112_27_gram274_run : box12112_27_gram273_left.bind (run row12112Orientation.signs 27 0xb263b372b263b372b263b3729183b263b37293628132713292719286b2767683728386327285b1658652815265325132752172835382) = box12112_27_gram274_run0 :=
  box12112_27_gram274_run0_eq

private def box12112_27_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram274_run0 0 0 2 3 (46802205454293) false).map Grid.toRows)
private def box12112_27_gram274_left : Option (Grid 12) := box12112_27_gram274_leftRows.map Grid.ofRows
private theorem box12112_27_gram274_left_eq : splitChild? row12112Orientation.signs box12112_27_gram274_run0 0 0 2 3 (46802205454293) false = box12112_27_gram274_left := by decide +kernel

private def box12112_27_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram274_run0 0 0 2 3 (46802205454293) true).map Grid.toRows)
private def box12112_27_gram274_right : Option (Grid 12) := box12112_27_gram274_rightRows.map Grid.ofRows
private theorem box12112_27_gram274_right_eq : splitChild? row12112Orientation.signs box12112_27_gram274_run0 0 0 2 3 (46802205454293) true = box12112_27_gram274_right := by decide +kernel

private def box12112_27_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram274_left.bind (run row12112Orientation.signs 20 0xb172713272b1b1a5a19472839183b563b26353825182b37293626532b13281327132513292712130))).map Grid.toRows)
private def box12112_27_gram275_run0 : Option (Grid 12) := box12112_27_gram275_run0Rows.map Grid.ofRows
private theorem box12112_27_gram275_run0_eq : (box12112_27_gram274_left.bind (run row12112Orientation.signs 20 0xb172713272b1b1a5a19472839183b563b26353825182b37293626532b13281327132513292712130)) = box12112_27_gram275_run0 := by decide +kernel

private theorem box12112_27_gram275_run : box12112_27_gram274_left.bind (run row12112Orientation.signs 20 0xb172713272b1b1a5a19472839183b563b26353825182b37293626532b13281327132513292712130) = box12112_27_gram275_run0 :=
  box12112_27_gram275_run0_eq

def box12112_27_gram275 : Tree 12 := .close 20 0xb172713272b1b1a5a19472839183b563b26353825182b37293626532b13281327132513292712130
private theorem box12112_27_gram275_checked : box12112_27_gram275.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram274_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram275_run (by decide +kernel)

private def box12112_27_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram274_right.bind (run row12112Orientation.signs 16 0x21b7b1a5a19472839183b563b2635382b3729362653281327132513292712130))).map Grid.toRows)
private def box12112_27_gram276_run0 : Option (Grid 12) := box12112_27_gram276_run0Rows.map Grid.ofRows
private theorem box12112_27_gram276_run0_eq : (box12112_27_gram274_right.bind (run row12112Orientation.signs 16 0x21b7b1a5a19472839183b563b2635382b3729362653281327132513292712130)) = box12112_27_gram276_run0 := by decide +kernel

private theorem box12112_27_gram276_run : box12112_27_gram274_right.bind (run row12112Orientation.signs 16 0x21b7b1a5a19472839183b563b2635382b3729362653281327132513292712130) = box12112_27_gram276_run0 :=
  box12112_27_gram276_run0_eq

def box12112_27_gram276 : Tree 12 := .close 16 0x21b7b1a5a19472839183b563b2635382b3729362653281327132513292712130
private theorem box12112_27_gram276_checked : box12112_27_gram276.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram274_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram276_run (by decide +kernel)

def box12112_27_gram274 : Tree 12 := .split 27 0xb263b372b263b372b263b3729183b263b37293628132713292719286b2767683728386327285b1658652815265325132752172835382 2 3 (46802205454293) box12112_27_gram275 box12112_27_gram276
private theorem box12112_27_gram274_checked : box12112_27_gram274.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram273_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram274_run box12112_27_gram274_left_eq box12112_27_gram274_right_eq box12112_27_gram275_checked box12112_27_gram276_checked

private def box12112_27_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram273_right.bind (run row12112Orientation.signs 27 0x325151bab1a5b563a152b132a253b372a3b5a385b263b372a8b5b873b563b263b372b263b37265325132b276b1657683728353828632))).map Grid.toRows)
private def box12112_27_gram277_run0 : Option (Grid 12) := box12112_27_gram277_run0Rows.map Grid.ofRows
private theorem box12112_27_gram277_run0_eq : (box12112_27_gram273_right.bind (run row12112Orientation.signs 27 0x325151bab1a5b563a152b132a253b372a3b5a385b263b372a8b5b873b563b263b372b263b37265325132b276b1657683728353828632)) = box12112_27_gram277_run0 := by decide +kernel

private theorem box12112_27_gram277_run : box12112_27_gram273_right.bind (run row12112Orientation.signs 27 0x325151bab1a5b563a152b132a253b372a3b5a385b263b372a8b5b873b563b263b372b263b37265325132b276b1657683728353828632) = box12112_27_gram277_run0 :=
  box12112_27_gram277_run0_eq

def box12112_27_gram277 : Tree 12 := .close 27 0x325151bab1a5b563a152b132a253b372a3b5a385b263b372a8b5b873b563b263b372b263b37265325132b276b1657683728353828632
private theorem box12112_27_gram277_checked : box12112_27_gram277.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram273_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram277_run (by decide +kernel)

def box12112_27_gram273 : Tree 12 := .split 1 0x8652 2 8 (-129890654105475) box12112_27_gram274 box12112_27_gram277
private theorem box12112_27_gram273_checked : box12112_27_gram273.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram265_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram273_run box12112_27_gram273_left_eq box12112_27_gram273_right_eq box12112_27_gram274_checked box12112_27_gram277_checked

def box12112_27_gram265 : Tree 12 := .split 2 0x51322130 3 6 (-14799633971490) box12112_27_gram266 box12112_27_gram273
private theorem box12112_27_gram265_checked : box12112_27_gram265.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram253_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram265_run box12112_27_gram265_left_eq box12112_27_gram265_right_eq box12112_27_gram266_checked box12112_27_gram273_checked

def box12112_27_gram253 : Tree 12 := .split 0 0x0 2 3 (40611498548930) box12112_27_gram254 box12112_27_gram265
theorem box12112_27_gram253_checked : box12112_27_gram253.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram211_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram253_run box12112_27_gram253_left_eq box12112_27_gram253_right_eq box12112_27_gram254_checked box12112_27_gram265_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
