module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.Bounds

/-! # Gram checks for row 12112 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_28_gram253_run : box12112_28_gram213_right.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram213_right :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram213_right

private def box12112_28_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram213_right 0 0 2 3 (41018641933202) false).map Grid.toRows)
private def box12112_28_gram253_left : Option (Grid 12) := box12112_28_gram253_leftRows.map Grid.ofRows
private theorem box12112_28_gram253_left_eq : splitChild? row12112Orientation.signs box12112_28_gram213_right 0 0 2 3 (41018641933202) false = box12112_28_gram253_left := by decide +kernel

private def box12112_28_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram213_right 0 0 2 3 (41018641933202) true).map Grid.toRows)
private def box12112_28_gram253_right : Option (Grid 12) := box12112_28_gram253_rightRows.map Grid.ofRows
private theorem box12112_28_gram253_right_eq : splitChild? row12112Orientation.signs box12112_28_gram213_right 0 0 2 3 (41018641933202) true = box12112_28_gram253_right := by decide +kernel

private def box12112_28_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram253_left.bind (run row12112Orientation.signs 12 0xb263b372b2767632b1657683728381638652653261322130))).map Grid.toRows)
private def box12112_28_gram254_run0 : Option (Grid 12) := box12112_28_gram254_run0Rows.map Grid.ofRows
private theorem box12112_28_gram254_run0_eq : (box12112_28_gram253_left.bind (run row12112Orientation.signs 12 0xb263b372b2767632b1657683728381638652653261322130)) = box12112_28_gram254_run0 := by decide +kernel

private theorem box12112_28_gram254_run : box12112_28_gram253_left.bind (run row12112Orientation.signs 12 0xb263b372b2767632b1657683728381638652653261322130) = box12112_28_gram254_run0 :=
  box12112_28_gram254_run0_eq

private def box12112_28_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram254_run0 0 0 3 6 (-14329785043531) false).map Grid.toRows)
private def box12112_28_gram254_left : Option (Grid 12) := box12112_28_gram254_leftRows.map Grid.ofRows
private theorem box12112_28_gram254_left_eq : splitChild? row12112Orientation.signs box12112_28_gram254_run0 0 0 3 6 (-14329785043531) false = box12112_28_gram254_left := by decide +kernel

private def box12112_28_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram254_run0 0 0 3 6 (-14329785043531) true).map Grid.toRows)
private def box12112_28_gram254_right : Option (Grid 12) := box12112_28_gram254_rightRows.map Grid.ofRows
private theorem box12112_28_gram254_right_eq : splitChild? row12112Orientation.signs box12112_28_gram254_run0 0 0 3 6 (-14329785043531) true = box12112_28_gram254_right := by decide +kernel

private def box12112_28_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram254_left.bind (run row12112Orientation.signs 9 0xb263b372b263b372b263b372b263b3726132))).map Grid.toRows)
private def box12112_28_gram255_run0 : Option (Grid 12) := box12112_28_gram255_run0Rows.map Grid.ofRows
private theorem box12112_28_gram255_run0_eq : (box12112_28_gram254_left.bind (run row12112Orientation.signs 9 0xb263b372b263b372b263b372b263b3726132)) = box12112_28_gram255_run0 := by decide +kernel

private theorem box12112_28_gram255_run : box12112_28_gram254_left.bind (run row12112Orientation.signs 9 0xb263b372b263b372b263b372b263b3726132) = box12112_28_gram255_run0 :=
  box12112_28_gram255_run0_eq

private def box12112_28_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram255_run0 0 0 2 8 (-130234429369521) false).map Grid.toRows)
private def box12112_28_gram255_left : Option (Grid 12) := box12112_28_gram255_leftRows.map Grid.ofRows
private theorem box12112_28_gram255_left_eq : splitChild? row12112Orientation.signs box12112_28_gram255_run0 0 0 2 8 (-130234429369521) false = box12112_28_gram255_left := by decide +kernel

private def box12112_28_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram255_run0 0 0 2 8 (-130234429369521) true).map Grid.toRows)
private def box12112_28_gram255_right : Option (Grid 12) := box12112_28_gram255_rightRows.map Grid.ofRows
private theorem box12112_28_gram255_right_eq : splitChild? row12112Orientation.signs box12112_28_gram255_run0 0 0 2 8 (-130234429369521) true = box12112_28_gram255_right := by decide +kernel

private def box12112_28_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram255_left.bind (run row12112Orientation.signs 11 0xa253a3b5a385a8b5b873b563b372653272835382b832))).map Grid.toRows)
private def box12112_28_gram256_run0 : Option (Grid 12) := box12112_28_gram256_run0Rows.map Grid.ofRows
private theorem box12112_28_gram256_run0_eq : (box12112_28_gram255_left.bind (run row12112Orientation.signs 11 0xa253a3b5a385a8b5b873b563b372653272835382b832)) = box12112_28_gram256_run0 := by decide +kernel

private theorem box12112_28_gram256_run : box12112_28_gram255_left.bind (run row12112Orientation.signs 11 0xa253a3b5a385a8b5b873b563b372653272835382b832) = box12112_28_gram256_run0 :=
  box12112_28_gram256_run0_eq

private def box12112_28_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram256_run0 0 0 2 3 (34898502095956) false).map Grid.toRows)
private def box12112_28_gram256_left : Option (Grid 12) := box12112_28_gram256_leftRows.map Grid.ofRows
private theorem box12112_28_gram256_left_eq : splitChild? row12112Orientation.signs box12112_28_gram256_run0 0 0 2 3 (34898502095956) false = box12112_28_gram256_left := by decide +kernel

private def box12112_28_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram256_run0 0 0 2 3 (34898502095956) true).map Grid.toRows)
private def box12112_28_gram256_right : Option (Grid 12) := box12112_28_gram256_rightRows.map Grid.ofRows
private theorem box12112_28_gram256_right_eq : splitChild? row12112Orientation.signs box12112_28_gram256_run0 0 0 2 3 (34898502095956) true = box12112_28_gram256_right := by decide +kernel

private def box12112_28_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram256_left.bind (run row12112Orientation.signs 17 0x51baa1b8a8b5b873b563816351635382b372a152b83286326532b132613251322130))).map Grid.toRows)
private def box12112_28_gram257_run0 : Option (Grid 12) := box12112_28_gram257_run0Rows.map Grid.ofRows
private theorem box12112_28_gram257_run0_eq : (box12112_28_gram256_left.bind (run row12112Orientation.signs 17 0x51baa1b8a8b5b873b563816351635382b372a152b83286326532b132613251322130)) = box12112_28_gram257_run0 := by decide +kernel

private theorem box12112_28_gram257_run : box12112_28_gram256_left.bind (run row12112Orientation.signs 17 0x51baa1b8a8b5b873b563816351635382b372a152b83286326532b132613251322130) = box12112_28_gram257_run0 :=
  box12112_28_gram257_run0_eq

def box12112_28_gram257 : Tree 12 := .close 17 0x51baa1b8a8b5b873b563816351635382b372a152b83286326532b132613251322130
private theorem box12112_28_gram257_checked : box12112_28_gram257.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram256_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram257_run (by decide +kernel)

private def box12112_28_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram256_right.bind (run row12112Orientation.signs 6 0x51bab1a5a152b13251322130))).map Grid.toRows)
private def box12112_28_gram258_run0 : Option (Grid 12) := box12112_28_gram258_run0Rows.map Grid.ofRows
private theorem box12112_28_gram258_run0_eq : (box12112_28_gram256_right.bind (run row12112Orientation.signs 6 0x51bab1a5a152b13251322130)) = box12112_28_gram258_run0 := by decide +kernel

private theorem box12112_28_gram258_run : box12112_28_gram256_right.bind (run row12112Orientation.signs 6 0x51bab1a5a152b13251322130) = box12112_28_gram258_run0 :=
  box12112_28_gram258_run0_eq

def box12112_28_gram258 : Tree 12 := .close 6 0x51bab1a5a152b13251322130
private theorem box12112_28_gram258_checked : box12112_28_gram258.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram256_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram258_run (by decide +kernel)

def box12112_28_gram256 : Tree 12 := .split 11 0xa253a3b5a385a8b5b873b563b372653272835382b832 2 3 (34898502095956) box12112_28_gram257 box12112_28_gram258
private theorem box12112_28_gram256_checked : box12112_28_gram256.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram255_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram256_run box12112_28_gram256_left_eq box12112_28_gram256_right_eq box12112_28_gram257_checked box12112_28_gram258_checked

private def box12112_28_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram255_right.bind (run row12112Orientation.signs 32 0x51baa1b8a187a8b5a7b5b1a5b873b56375635163a182b372b83275326532b1325132a2b85386a8b5a26586b376b3b873b563b263b372653272835382b83286328132))).map Grid.toRows)
private def box12112_28_gram259_run0 : Option (Grid 12) := box12112_28_gram259_run0Rows.map Grid.ofRows
private theorem box12112_28_gram259_run0_eq : (box12112_28_gram255_right.bind (run row12112Orientation.signs 32 0x51baa1b8a187a8b5a7b5b1a5b873b56375635163a182b372b83275326532b1325132a2b85386a8b5a26586b376b3b873b563b263b372653272835382b83286328132)) = box12112_28_gram259_run0 := by decide +kernel

private def box12112_28_gram259_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram259_run0.bind (run row12112Orientation.signs 1 0x51ba))).map Grid.toRows)
private def box12112_28_gram259_run32 : Option (Grid 12) := box12112_28_gram259_run32Rows.map Grid.ofRows
private theorem box12112_28_gram259_run32_eq : (box12112_28_gram259_run0.bind (run row12112Orientation.signs 1 0x51ba)) = box12112_28_gram259_run32 := by decide +kernel

private theorem box12112_28_gram259_run : box12112_28_gram255_right.bind (run row12112Orientation.signs 33 0x51baa1b8a187a8b5a7b5b1a5b873b56375635163a182b372b83275326532b1325132a2b85386a8b5a26586b376b3b873b563b263b372653272835382b83286328132) = box12112_28_gram259_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x51baa1b8a187a8b5a7b5b1a5b873b56375635163a182b372b83275326532b1325132a2b85386a8b5a26586b376b3b873b563b263b372653272835382b83286328132 box12112_28_gram259_run0_eq (box12112_28_gram259_run32_eq)

def box12112_28_gram259 : Tree 12 := .close 33 0x51baa1b8a187a8b5a7b5b1a5b873b56375635163a182b372b83275326532b1325132a2b85386a8b5a26586b376b3b873b563b263b372653272835382b83286328132
private theorem box12112_28_gram259_checked : box12112_28_gram259.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram255_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram259_run (by decide +kernel)

def box12112_28_gram255 : Tree 12 := .split 9 0xb263b372b263b372b263b372b263b3726132 2 8 (-130234429369521) box12112_28_gram256 box12112_28_gram259
private theorem box12112_28_gram255_checked : box12112_28_gram255.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram254_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram255_run box12112_28_gram255_left_eq box12112_28_gram255_right_eq box12112_28_gram256_checked box12112_28_gram259_checked

private def box12112_28_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram254_right.bind (run row12112Orientation.signs 4 0xa3b6b372b263b372))).map Grid.toRows)
private def box12112_28_gram260_run0 : Option (Grid 12) := box12112_28_gram260_run0Rows.map Grid.ofRows
private theorem box12112_28_gram260_run0_eq : (box12112_28_gram254_right.bind (run row12112Orientation.signs 4 0xa3b6b372b263b372)) = box12112_28_gram260_run0 := by decide +kernel

private theorem box12112_28_gram260_run : box12112_28_gram254_right.bind (run row12112Orientation.signs 4 0xa3b6b372b263b372) = box12112_28_gram260_run0 :=
  box12112_28_gram260_run0_eq

private def box12112_28_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram260_run0 0 0 2 8 (-130234429369521) false).map Grid.toRows)
private def box12112_28_gram260_left : Option (Grid 12) := box12112_28_gram260_leftRows.map Grid.ofRows
private theorem box12112_28_gram260_left_eq : splitChild? row12112Orientation.signs box12112_28_gram260_run0 0 0 2 8 (-130234429369521) false = box12112_28_gram260_left := by decide +kernel

private def box12112_28_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram260_run0 0 0 2 8 (-130234429369521) true).map Grid.toRows)
private def box12112_28_gram260_right : Option (Grid 12) := box12112_28_gram260_rightRows.map Grid.ofRows
private theorem box12112_28_gram260_right_eq : splitChild? row12112Orientation.signs box12112_28_gram260_run0 0 0 2 8 (-130234429369521) true = box12112_28_gram260_right := by decide +kernel

private def box12112_28_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram260_left.bind (run row12112Orientation.signs 9 0xa253a3b5b563b3726532b263b37272835382))).map Grid.toRows)
private def box12112_28_gram261_run0 : Option (Grid 12) := box12112_28_gram261_run0Rows.map Grid.ofRows
private theorem box12112_28_gram261_run0_eq : (box12112_28_gram260_left.bind (run row12112Orientation.signs 9 0xa253a3b5b563b3726532b263b37272835382)) = box12112_28_gram261_run0 := by decide +kernel

private theorem box12112_28_gram261_run : box12112_28_gram260_left.bind (run row12112Orientation.signs 9 0xa253a3b5b563b3726532b263b37272835382) = box12112_28_gram261_run0 :=
  box12112_28_gram261_run0_eq

private def box12112_28_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram261_run0 0 0 2 3 (34898502095956) false).map Grid.toRows)
private def box12112_28_gram261_left : Option (Grid 12) := box12112_28_gram261_leftRows.map Grid.ofRows
private theorem box12112_28_gram261_left_eq : splitChild? row12112Orientation.signs box12112_28_gram261_run0 0 0 2 3 (34898502095956) false = box12112_28_gram261_left := by decide +kernel

private def box12112_28_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram261_run0 0 0 2 3 (34898502095956) true).map Grid.toRows)
private def box12112_28_gram261_right : Option (Grid 12) := box12112_28_gram261_rightRows.map Grid.ofRows
private theorem box12112_28_gram261_right_eq : splitChild? row12112Orientation.signs box12112_28_gram261_run0 0 0 2 3 (34898502095956) true = box12112_28_gram261_right := by decide +kernel

private def box12112_28_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram261_left.bind (run row12112Orientation.signs 14 0x51baa1b8a8b5b1a5b873b5638163a152b83286326532b13251322130))).map Grid.toRows)
private def box12112_28_gram262_run0 : Option (Grid 12) := box12112_28_gram262_run0Rows.map Grid.ofRows
private theorem box12112_28_gram262_run0_eq : (box12112_28_gram261_left.bind (run row12112Orientation.signs 14 0x51baa1b8a8b5b1a5b873b5638163a152b83286326532b13251322130)) = box12112_28_gram262_run0 := by decide +kernel

private theorem box12112_28_gram262_run : box12112_28_gram261_left.bind (run row12112Orientation.signs 14 0x51baa1b8a8b5b1a5b873b5638163a152b83286326532b13251322130) = box12112_28_gram262_run0 :=
  box12112_28_gram262_run0_eq

def box12112_28_gram262 : Tree 12 := .close 14 0x51baa1b8a8b5b1a5b873b5638163a152b83286326532b13251322130
private theorem box12112_28_gram262_checked : box12112_28_gram262.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram261_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram262_run (by decide +kernel)

private def box12112_28_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram261_right.bind (run row12112Orientation.signs 5 0xb1a5a152b13251322130))).map Grid.toRows)
private def box12112_28_gram263_run0 : Option (Grid 12) := box12112_28_gram263_run0Rows.map Grid.ofRows
private theorem box12112_28_gram263_run0_eq : (box12112_28_gram261_right.bind (run row12112Orientation.signs 5 0xb1a5a152b13251322130)) = box12112_28_gram263_run0 := by decide +kernel

private theorem box12112_28_gram263_run : box12112_28_gram261_right.bind (run row12112Orientation.signs 5 0xb1a5a152b13251322130) = box12112_28_gram263_run0 :=
  box12112_28_gram263_run0_eq

def box12112_28_gram263 : Tree 12 := .close 5 0xb1a5a152b13251322130
private theorem box12112_28_gram263_checked : box12112_28_gram263.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram261_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram263_run (by decide +kernel)

def box12112_28_gram261 : Tree 12 := .split 9 0xa253a3b5b563b3726532b263b37272835382 2 3 (34898502095956) box12112_28_gram262 box12112_28_gram263
private theorem box12112_28_gram261_checked : box12112_28_gram261.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram260_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram261_run box12112_28_gram261_left_eq box12112_28_gram261_right_eq box12112_28_gram262_checked box12112_28_gram263_checked

private def box12112_28_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram260_right.bind (run row12112Orientation.signs 19 0x51baa1b8a187a8b5a7b5b873b563b372b83275326532b132513253867283b263863265328132))).map Grid.toRows)
private def box12112_28_gram264_run0 : Option (Grid 12) := box12112_28_gram264_run0Rows.map Grid.ofRows
private theorem box12112_28_gram264_run0_eq : (box12112_28_gram260_right.bind (run row12112Orientation.signs 19 0x51baa1b8a187a8b5a7b5b873b563b372b83275326532b132513253867283b263863265328132)) = box12112_28_gram264_run0 := by decide +kernel

private theorem box12112_28_gram264_run : box12112_28_gram260_right.bind (run row12112Orientation.signs 19 0x51baa1b8a187a8b5a7b5b873b563b372b83275326532b132513253867283b263863265328132) = box12112_28_gram264_run0 :=
  box12112_28_gram264_run0_eq

def box12112_28_gram264 : Tree 12 := .close 19 0x51baa1b8a187a8b5a7b5b873b563b372b83275326532b132513253867283b263863265328132
private theorem box12112_28_gram264_checked : box12112_28_gram264.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram260_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram264_run (by decide +kernel)

def box12112_28_gram260 : Tree 12 := .split 4 0xa3b6b372b263b372 2 8 (-130234429369521) box12112_28_gram261 box12112_28_gram264
private theorem box12112_28_gram260_checked : box12112_28_gram260.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram254_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram260_run box12112_28_gram260_left_eq box12112_28_gram260_right_eq box12112_28_gram261_checked box12112_28_gram264_checked

def box12112_28_gram254 : Tree 12 := .split 12 0xb263b372b2767632b1657683728381638652653261322130 3 6 (-14329785043531) box12112_28_gram255 box12112_28_gram260
private theorem box12112_28_gram254_checked : box12112_28_gram254.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram253_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram254_run box12112_28_gram254_left_eq box12112_28_gram254_right_eq box12112_28_gram255_checked box12112_28_gram260_checked

private def box12112_28_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram253_right.bind (run row12112Orientation.signs 3 0x865251322130))).map Grid.toRows)
private def box12112_28_gram265_run0 : Option (Grid 12) := box12112_28_gram265_run0Rows.map Grid.ofRows
private theorem box12112_28_gram265_run0_eq : (box12112_28_gram253_right.bind (run row12112Orientation.signs 3 0x865251322130)) = box12112_28_gram265_run0 := by decide +kernel

private theorem box12112_28_gram265_run : box12112_28_gram253_right.bind (run row12112Orientation.signs 3 0x865251322130) = box12112_28_gram265_run0 :=
  box12112_28_gram265_run0_eq

private def box12112_28_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram265_run0 0 0 3 6 (-14329785043531) false).map Grid.toRows)
private def box12112_28_gram265_left : Option (Grid 12) := box12112_28_gram265_leftRows.map Grid.ofRows
private theorem box12112_28_gram265_left_eq : splitChild? row12112Orientation.signs box12112_28_gram265_run0 0 0 3 6 (-14329785043531) false = box12112_28_gram265_left := by decide +kernel

private def box12112_28_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram265_run0 0 0 3 6 (-14329785043531) true).map Grid.toRows)
private def box12112_28_gram265_right : Option (Grid 12) := box12112_28_gram265_rightRows.map Grid.ofRows
private theorem box12112_28_gram265_right_eq : splitChild? row12112Orientation.signs box12112_28_gram265_run0 0 0 3 6 (-14329785043531) true = box12112_28_gram265_right := by decide +kernel

private def box12112_28_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram265_left.bind (run row12112Orientation.signs 4 0x7263816386326132))).map Grid.toRows)
private def box12112_28_gram266_run0 : Option (Grid 12) := box12112_28_gram266_run0Rows.map Grid.ofRows
private theorem box12112_28_gram266_run0_eq : (box12112_28_gram265_left.bind (run row12112Orientation.signs 4 0x7263816386326132)) = box12112_28_gram266_run0 := by decide +kernel

private theorem box12112_28_gram266_run : box12112_28_gram265_left.bind (run row12112Orientation.signs 4 0x7263816386326132) = box12112_28_gram266_run0 :=
  box12112_28_gram266_run0_eq

private def box12112_28_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram266_run0 0 0 2 8 (-130234429369521) false).map Grid.toRows)
private def box12112_28_gram266_left : Option (Grid 12) := box12112_28_gram266_leftRows.map Grid.ofRows
private theorem box12112_28_gram266_left_eq : splitChild? row12112Orientation.signs box12112_28_gram266_run0 0 0 2 8 (-130234429369521) false = box12112_28_gram266_left := by decide +kernel

private def box12112_28_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram266_run0 0 0 2 8 (-130234429369521) true).map Grid.toRows)
private def box12112_28_gram266_right : Option (Grid 12) := box12112_28_gram266_rightRows.map Grid.ofRows
private theorem box12112_28_gram266_right_eq : splitChild? row12112Orientation.signs box12112_28_gram266_run0 0 0 2 8 (-130234429369521) true = box12112_28_gram266_right := by decide +kernel

private def box12112_28_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram266_left.bind (run row12112Orientation.signs 11 0x928691838163936286329271b1658673763271327283))).map Grid.toRows)
private def box12112_28_gram267_run0 : Option (Grid 12) := box12112_28_gram267_run0Rows.map Grid.ofRows
private theorem box12112_28_gram267_run0_eq : (box12112_28_gram266_left.bind (run row12112Orientation.signs 11 0x928691838163936286329271b1658673763271327283)) = box12112_28_gram267_run0 := by decide +kernel

private theorem box12112_28_gram267_run : box12112_28_gram266_left.bind (run row12112Orientation.signs 11 0x928691838163936286329271b1658673763271327283) = box12112_28_gram267_run0 :=
  box12112_28_gram267_run0_eq

private def box12112_28_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram267_run0 0 0 2 3 (47138781770448) false).map Grid.toRows)
private def box12112_28_gram267_left : Option (Grid 12) := box12112_28_gram267_leftRows.map Grid.ofRows
private theorem box12112_28_gram267_left_eq : splitChild? row12112Orientation.signs box12112_28_gram267_run0 0 0 2 3 (47138781770448) false = box12112_28_gram267_left := by decide +kernel

private def box12112_28_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram267_run0 0 0 2 3 (47138781770448) true).map Grid.toRows)
private def box12112_28_gram267_right : Option (Grid 12) := box12112_28_gram267_rightRows.map Grid.ofRows
private theorem box12112_28_gram267_right_eq : splitChild? row12112Orientation.signs box12112_28_gram267_run0 0 0 2 3 (47138781770448) true = box12112_28_gram267_right := by decide +kernel

private def box12112_28_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram267_left.bind (run row12112Orientation.signs 20 0x61b7b1a5b563b372b1727632653271325132b276a194768372839183538293628632813292712130))).map Grid.toRows)
private def box12112_28_gram268_run0 : Option (Grid 12) := box12112_28_gram268_run0Rows.map Grid.ofRows
private theorem box12112_28_gram268_run0_eq : (box12112_28_gram267_left.bind (run row12112Orientation.signs 20 0x61b7b1a5b563b372b1727632653271325132b276a194768372839183538293628632813292712130)) = box12112_28_gram268_run0 := by decide +kernel

private theorem box12112_28_gram268_run : box12112_28_gram267_left.bind (run row12112Orientation.signs 20 0x61b7b1a5b563b372b1727632653271325132b276a194768372839183538293628632813292712130) = box12112_28_gram268_run0 :=
  box12112_28_gram268_run0_eq

def box12112_28_gram268 : Tree 12 := .close 20 0x61b7b1a5b563b372b1727632653271325132b276a194768372839183538293628632813292712130
private theorem box12112_28_gram268_checked : box12112_28_gram268.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram267_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram268_run (by decide +kernel)

private def box12112_28_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram267_right.bind (run row12112Orientation.signs 18 0x619464818690849190718031819691839362906286328132713261327032603292712130))).map Grid.toRows)
private def box12112_28_gram269_run0 : Option (Grid 12) := box12112_28_gram269_run0Rows.map Grid.ofRows
private theorem box12112_28_gram269_run0_eq : (box12112_28_gram267_right.bind (run row12112Orientation.signs 18 0x619464818690849190718031819691839362906286328132713261327032603292712130)) = box12112_28_gram269_run0 := by decide +kernel

private theorem box12112_28_gram269_run : box12112_28_gram267_right.bind (run row12112Orientation.signs 18 0x619464818690849190718031819691839362906286328132713261327032603292712130) = box12112_28_gram269_run0 :=
  box12112_28_gram269_run0_eq

def box12112_28_gram269 : Tree 12 := .close 18 0x619464818690849190718031819691839362906286328132713261327032603292712130
private theorem box12112_28_gram269_checked : box12112_28_gram269.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram267_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram269_run (by decide +kernel)

def box12112_28_gram267 : Tree 12 := .split 11 0x928691838163936286329271b1658673763271327283 2 3 (47138781770448) box12112_28_gram268 box12112_28_gram269
private theorem box12112_28_gram267_checked : box12112_28_gram267.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram266_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram267_run box12112_28_gram267_left_eq box12112_28_gram267_right_eq box12112_28_gram268_checked box12112_28_gram269_checked

private def box12112_28_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram266_right.bind (run row12112Orientation.signs 19 0xa285b372a8b5b873b563b263b372b263b372b263b37265329286b276b1657683728353828632))).map Grid.toRows)
private def box12112_28_gram270_run0 : Option (Grid 12) := box12112_28_gram270_run0Rows.map Grid.ofRows
private theorem box12112_28_gram270_run0_eq : (box12112_28_gram266_right.bind (run row12112Orientation.signs 19 0xa285b372a8b5b873b563b263b372b263b372b263b37265329286b276b1657683728353828632)) = box12112_28_gram270_run0 := by decide +kernel

private theorem box12112_28_gram270_run : box12112_28_gram266_right.bind (run row12112Orientation.signs 19 0xa285b372a8b5b873b563b263b372b263b372b263b37265329286b276b1657683728353828632) = box12112_28_gram270_run0 :=
  box12112_28_gram270_run0_eq

private def box12112_28_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram270_run0 0 0 2 3 (47138781770448) false).map Grid.toRows)
private def box12112_28_gram270_left : Option (Grid 12) := box12112_28_gram270_leftRows.map Grid.ofRows
private theorem box12112_28_gram270_left_eq : splitChild? row12112Orientation.signs box12112_28_gram270_run0 0 0 2 3 (47138781770448) false = box12112_28_gram270_left := by decide +kernel

private def box12112_28_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram270_run0 0 0 2 3 (47138781770448) true).map Grid.toRows)
private def box12112_28_gram270_right : Option (Grid 12) := box12112_28_gram270_rightRows.map Grid.ofRows
private theorem box12112_28_gram270_right_eq : splitChild? row12112Orientation.signs box12112_28_gram270_run0 0 0 2 3 (47138781770448) true = box12112_28_gram270_right := by decide +kernel

private def box12112_28_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram270_left.bind (run row12112Orientation.signs 13 0xb1a5a194b563538291825182b372a1526532b132813251322130))).map Grid.toRows)
private def box12112_28_gram271_run0 : Option (Grid 12) := box12112_28_gram271_run0Rows.map Grid.ofRows
private theorem box12112_28_gram271_run0_eq : (box12112_28_gram270_left.bind (run row12112Orientation.signs 13 0xb1a5a194b563538291825182b372a1526532b132813251322130)) = box12112_28_gram271_run0 := by decide +kernel

private theorem box12112_28_gram271_run : box12112_28_gram270_left.bind (run row12112Orientation.signs 13 0xb1a5a194b563538291825182b372a1526532b132813251322130) = box12112_28_gram271_run0 :=
  box12112_28_gram271_run0_eq

def box12112_28_gram271 : Tree 12 := .close 13 0xb1a5a194b563538291825182b372a1526532b132813251322130
private theorem box12112_28_gram271_checked : box12112_28_gram271.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram270_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram271_run (by decide +kernel)

private def box12112_28_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram270_right.bind (run row12112Orientation.signs 8 0xb1a5a1949182a152b132813251322130))).map Grid.toRows)
private def box12112_28_gram272_run0 : Option (Grid 12) := box12112_28_gram272_run0Rows.map Grid.ofRows
private theorem box12112_28_gram272_run0_eq : (box12112_28_gram270_right.bind (run row12112Orientation.signs 8 0xb1a5a1949182a152b132813251322130)) = box12112_28_gram272_run0 := by decide +kernel

private theorem box12112_28_gram272_run : box12112_28_gram270_right.bind (run row12112Orientation.signs 8 0xb1a5a1949182a152b132813251322130) = box12112_28_gram272_run0 :=
  box12112_28_gram272_run0_eq

def box12112_28_gram272 : Tree 12 := .close 8 0xb1a5a1949182a152b132813251322130
private theorem box12112_28_gram272_checked : box12112_28_gram272.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram270_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram272_run (by decide +kernel)

def box12112_28_gram270 : Tree 12 := .split 19 0xa285b372a8b5b873b563b263b372b263b372b263b37265329286b276b1657683728353828632 2 3 (47138781770448) box12112_28_gram271 box12112_28_gram272
private theorem box12112_28_gram270_checked : box12112_28_gram270.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram266_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram270_run box12112_28_gram270_left_eq box12112_28_gram270_right_eq box12112_28_gram271_checked box12112_28_gram272_checked

def box12112_28_gram266 : Tree 12 := .split 4 0x7263816386326132 2 8 (-130234429369521) box12112_28_gram267 box12112_28_gram270
private theorem box12112_28_gram266_checked : box12112_28_gram266.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram265_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram266_run box12112_28_gram266_left_eq box12112_28_gram266_right_eq box12112_28_gram267_checked box12112_28_gram270_checked

private def box12112_28_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram265_right.bind (run row12112Orientation.signs 5 0x72638163865265326132))).map Grid.toRows)
private def box12112_28_gram273_run0 : Option (Grid 12) := box12112_28_gram273_run0Rows.map Grid.ofRows
private theorem box12112_28_gram273_run0_eq : (box12112_28_gram265_right.bind (run row12112Orientation.signs 5 0x72638163865265326132)) = box12112_28_gram273_run0 := by decide +kernel

private theorem box12112_28_gram273_run : box12112_28_gram265_right.bind (run row12112Orientation.signs 5 0x72638163865265326132) = box12112_28_gram273_run0 :=
  box12112_28_gram273_run0_eq

private def box12112_28_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram273_run0 0 0 2 8 (-130234429369521) false).map Grid.toRows)
private def box12112_28_gram273_left : Option (Grid 12) := box12112_28_gram273_leftRows.map Grid.ofRows
private theorem box12112_28_gram273_left_eq : splitChild? row12112Orientation.signs box12112_28_gram273_run0 0 0 2 8 (-130234429369521) false = box12112_28_gram273_left := by decide +kernel

private def box12112_28_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram273_run0 0 0 2 8 (-130234429369521) true).map Grid.toRows)
private def box12112_28_gram273_right : Option (Grid 12) := box12112_28_gram273_rightRows.map Grid.ofRows
private theorem box12112_28_gram273_right_eq : splitChild? row12112Orientation.signs box12112_28_gram273_run0 0 0 2 8 (-130234429369521) true = box12112_28_gram273_right := by decide +kernel

private def box12112_28_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram273_left.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b276763272837285b165752172835382))).map Grid.toRows)
private def box12112_28_gram274_run0 : Option (Grid 12) := box12112_28_gram274_run0Rows.map Grid.ofRows
private theorem box12112_28_gram274_run0_eq : (box12112_28_gram273_left.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b276763272837285b165752172835382)) = box12112_28_gram274_run0 := by decide +kernel

private theorem box12112_28_gram274_run : box12112_28_gram273_left.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b276763272837285b165752172835382) = box12112_28_gram274_run0 :=
  box12112_28_gram274_run0_eq

private def box12112_28_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram274_run0 0 0 2 3 (47138781770448) false).map Grid.toRows)
private def box12112_28_gram274_left : Option (Grid 12) := box12112_28_gram274_leftRows.map Grid.ofRows
private theorem box12112_28_gram274_left_eq : splitChild? row12112Orientation.signs box12112_28_gram274_run0 0 0 2 3 (47138781770448) false = box12112_28_gram274_left := by decide +kernel

private def box12112_28_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram274_run0 0 0 2 3 (47138781770448) true).map Grid.toRows)
private def box12112_28_gram274_right : Option (Grid 12) := box12112_28_gram274_rightRows.map Grid.ofRows
private theorem box12112_28_gram274_right_eq : splitChild? row12112Orientation.signs box12112_28_gram274_run0 0 0 2 3 (47138781770448) true = box12112_28_gram274_right := by decide +kernel

private def box12112_28_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram274_left.bind (run row12112Orientation.signs 20 0xb1a5a1949183b563b372b17293626532927192867283918353829362863281327132513292712130))).map Grid.toRows)
private def box12112_28_gram275_run0 : Option (Grid 12) := box12112_28_gram275_run0Rows.map Grid.ofRows
private theorem box12112_28_gram275_run0_eq : (box12112_28_gram274_left.bind (run row12112Orientation.signs 20 0xb1a5a1949183b563b372b17293626532927192867283918353829362863281327132513292712130)) = box12112_28_gram275_run0 := by decide +kernel

private theorem box12112_28_gram275_run : box12112_28_gram274_left.bind (run row12112Orientation.signs 20 0xb1a5a1949183b563b372b17293626532927192867283918353829362863281327132513292712130) = box12112_28_gram275_run0 :=
  box12112_28_gram275_run0_eq

def box12112_28_gram275 : Tree 12 := .close 20 0xb1a5a1949183b563b372b17293626532927192867283918353829362863281327132513292712130
private theorem box12112_28_gram275_checked : box12112_28_gram275.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram274_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram275_run (by decide +kernel)

private def box12112_28_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram274_right.bind (run row12112Orientation.signs 19 0xb1a2a152a2b1a25151bab1a5a1949183b563b2635382b37293626532b1328132513292712130))).map Grid.toRows)
private def box12112_28_gram276_run0 : Option (Grid 12) := box12112_28_gram276_run0Rows.map Grid.ofRows
private theorem box12112_28_gram276_run0_eq : (box12112_28_gram274_right.bind (run row12112Orientation.signs 19 0xb1a2a152a2b1a25151bab1a5a1949183b563b2635382b37293626532b1328132513292712130)) = box12112_28_gram276_run0 := by decide +kernel

private theorem box12112_28_gram276_run : box12112_28_gram274_right.bind (run row12112Orientation.signs 19 0xb1a2a152a2b1a25151bab1a5a1949183b563b2635382b37293626532b1328132513292712130) = box12112_28_gram276_run0 :=
  box12112_28_gram276_run0_eq

def box12112_28_gram276 : Tree 12 := .close 19 0xb1a2a152a2b1a25151bab1a5a1949183b563b2635382b37293626532b1328132513292712130
private theorem box12112_28_gram276_checked : box12112_28_gram276.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram274_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram276_run (by decide +kernel)

def box12112_28_gram274 : Tree 12 := .split 16 0xb263b372b263b372b263b372b263b372b276763272837285b165752172835382 2 3 (47138781770448) box12112_28_gram275 box12112_28_gram276
private theorem box12112_28_gram274_checked : box12112_28_gram274.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram273_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram274_run box12112_28_gram274_left_eq box12112_28_gram274_right_eq box12112_28_gram275_checked box12112_28_gram276_checked

private def box12112_28_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram273_right.bind (run row12112Orientation.signs 29 0x825151bab1a5b563a152b132a265b263a253b372a3b5a385a8b5b873b863b563b263b372b263b37265325132b276b16576837283538286328132))).map Grid.toRows)
private def box12112_28_gram277_run0 : Option (Grid 12) := box12112_28_gram277_run0Rows.map Grid.ofRows
private theorem box12112_28_gram277_run0_eq : (box12112_28_gram273_right.bind (run row12112Orientation.signs 29 0x825151bab1a5b563a152b132a265b263a253b372a3b5a385a8b5b873b863b563b263b372b263b37265325132b276b16576837283538286328132)) = box12112_28_gram277_run0 := by decide +kernel

private theorem box12112_28_gram277_run : box12112_28_gram273_right.bind (run row12112Orientation.signs 29 0x825151bab1a5b563a152b132a265b263a253b372a3b5a385a8b5b873b863b563b263b372b263b37265325132b276b16576837283538286328132) = box12112_28_gram277_run0 :=
  box12112_28_gram277_run0_eq

def box12112_28_gram277 : Tree 12 := .close 29 0x825151bab1a5b563a152b132a265b263a253b372a3b5a385a8b5b873b863b563b263b372b263b37265325132b276b16576837283538286328132
private theorem box12112_28_gram277_checked : box12112_28_gram277.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram273_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram277_run (by decide +kernel)

def box12112_28_gram273 : Tree 12 := .split 5 0x72638163865265326132 2 8 (-130234429369521) box12112_28_gram274 box12112_28_gram277
private theorem box12112_28_gram273_checked : box12112_28_gram273.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram265_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram273_run box12112_28_gram273_left_eq box12112_28_gram273_right_eq box12112_28_gram274_checked box12112_28_gram277_checked

def box12112_28_gram265 : Tree 12 := .split 3 0x865251322130 3 6 (-14329785043531) box12112_28_gram266 box12112_28_gram273
private theorem box12112_28_gram265_checked : box12112_28_gram265.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram253_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram265_run box12112_28_gram265_left_eq box12112_28_gram265_right_eq box12112_28_gram266_checked box12112_28_gram273_checked

def box12112_28_gram253 : Tree 12 := .split 0 0x0 2 3 (41018641933202) box12112_28_gram254 box12112_28_gram265
theorem box12112_28_gram253_checked : box12112_28_gram253.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram213_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram253_run box12112_28_gram253_left_eq box12112_28_gram253_right_eq box12112_28_gram254_checked box12112_28_gram265_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
