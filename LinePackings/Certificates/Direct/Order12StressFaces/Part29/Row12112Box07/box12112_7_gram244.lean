module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box07.Bounds

/-! # Gram checks for row 12112 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_7_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram196_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
private def box12112_7_gram244_run0 : Option (Grid 12) := box12112_7_gram244_run0Rows.map Grid.ofRows
private theorem box12112_7_gram244_run0_eq : (box12112_7_gram196_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_7_gram244_run0 := by decide +kernel

private theorem box12112_7_gram244_run : box12112_7_gram196_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_7_gram244_run0 :=
  box12112_7_gram244_run0_eq

private def box12112_7_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram244_run0 0 0 2 8 (-64341176766532) false).map Grid.toRows)
private def box12112_7_gram244_left : Option (Grid 12) := box12112_7_gram244_leftRows.map Grid.ofRows
private theorem box12112_7_gram244_left_eq : splitChild? row12112Orientation.signs box12112_7_gram244_run0 0 0 2 8 (-64341176766532) false = box12112_7_gram244_left := by decide +kernel

private def box12112_7_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram244_run0 0 0 2 8 (-64341176766532) true).map Grid.toRows)
private def box12112_7_gram244_right : Option (Grid 12) := box12112_7_gram244_rightRows.map Grid.ofRows
private theorem box12112_7_gram244_right_eq : splitChild? row12112Orientation.signs box12112_7_gram244_run0 0 0 2 8 (-64341176766532) true = box12112_7_gram244_right := by decide +kernel

private theorem box12112_7_gram245_run : box12112_7_gram244_left.bind (run row12112Orientation.signs 0 0x0) = box12112_7_gram244_left :=
  run_from_zero row12112Orientation.signs 0 box12112_7_gram244_left

private def box12112_7_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram244_left 0 0 2 3 (50413566100351) false).map Grid.toRows)
private def box12112_7_gram245_left : Option (Grid 12) := box12112_7_gram245_leftRows.map Grid.ofRows
private theorem box12112_7_gram245_left_eq : splitChild? row12112Orientation.signs box12112_7_gram244_left 0 0 2 3 (50413566100351) false = box12112_7_gram245_left := by decide +kernel

private def box12112_7_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram244_left 0 0 2 3 (50413566100351) true).map Grid.toRows)
private def box12112_7_gram245_right : Option (Grid 12) := box12112_7_gram245_rightRows.map Grid.ofRows
private theorem box12112_7_gram245_right_eq : splitChild? row12112Orientation.signs box12112_7_gram244_left 0 0 2 3 (50413566100351) true = box12112_7_gram245_right := by decide +kernel

private def box12112_7_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram245_left.bind (run row12112Orientation.signs 5 0x72638632768386526532))).map Grid.toRows)
private def box12112_7_gram246_run0 : Option (Grid 12) := box12112_7_gram246_run0Rows.map Grid.ofRows
private theorem box12112_7_gram246_run0_eq : (box12112_7_gram245_left.bind (run row12112Orientation.signs 5 0x72638632768386526532)) = box12112_7_gram246_run0 := by decide +kernel

private theorem box12112_7_gram246_run : box12112_7_gram245_left.bind (run row12112Orientation.signs 5 0x72638632768386526532) = box12112_7_gram246_run0 :=
  box12112_7_gram246_run0_eq

private def box12112_7_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram246_run0 0 0 3 6 (-11866337580396) false).map Grid.toRows)
private def box12112_7_gram246_left : Option (Grid 12) := box12112_7_gram246_leftRows.map Grid.ofRows
private theorem box12112_7_gram246_left_eq : splitChild? row12112Orientation.signs box12112_7_gram246_run0 0 0 3 6 (-11866337580396) false = box12112_7_gram246_left := by decide +kernel

private def box12112_7_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram246_run0 0 0 3 6 (-11866337580396) true).map Grid.toRows)
private def box12112_7_gram246_right : Option (Grid 12) := box12112_7_gram246_rightRows.map Grid.ofRows
private theorem box12112_7_gram246_right_eq : splitChild? row12112Orientation.signs box12112_7_gram246_run0 0 0 3 6 (-11866337580396) true = box12112_7_gram246_right := by decide +kernel

private def box12112_7_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram246_left.bind (run row12112Orientation.signs 1 0x7683))).map Grid.toRows)
private def box12112_7_gram247_run0 : Option (Grid 12) := box12112_7_gram247_run0Rows.map Grid.ofRows
private theorem box12112_7_gram247_run0_eq : (box12112_7_gram246_left.bind (run row12112Orientation.signs 1 0x7683)) = box12112_7_gram247_run0 := by decide +kernel

private theorem box12112_7_gram247_run : box12112_7_gram246_left.bind (run row12112Orientation.signs 1 0x7683) = box12112_7_gram247_run0 :=
  box12112_7_gram247_run0_eq

private def box12112_7_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram247_run0 0 0 2 8 (-90673233035280) false).map Grid.toRows)
private def box12112_7_gram247_left : Option (Grid 12) := box12112_7_gram247_leftRows.map Grid.ofRows
private theorem box12112_7_gram247_left_eq : splitChild? row12112Orientation.signs box12112_7_gram247_run0 0 0 2 8 (-90673233035280) false = box12112_7_gram247_left := by decide +kernel

private def box12112_7_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram247_run0 0 0 2 8 (-90673233035280) true).map Grid.toRows)
private def box12112_7_gram247_right : Option (Grid 12) := box12112_7_gram247_rightRows.map Grid.ofRows
private theorem box12112_7_gram247_right_eq : splitChild? row12112Orientation.signs box12112_7_gram247_run0 0 0 2 8 (-90673233035280) true = box12112_7_gram247_right := by decide +kernel

private def box12112_7_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram247_left.bind (run row12112Orientation.signs 17 0x82b682b3b283b873b387b873b863b263b387b873b863b387b873b863b372b2767283))).map Grid.toRows)
private def box12112_7_gram248_run0 : Option (Grid 12) := box12112_7_gram248_run0Rows.map Grid.ofRows
private theorem box12112_7_gram248_run0_eq : (box12112_7_gram247_left.bind (run row12112Orientation.signs 17 0x82b682b3b283b873b387b873b863b263b387b873b863b387b873b863b372b2767283)) = box12112_7_gram248_run0 := by decide +kernel

private theorem box12112_7_gram248_run : box12112_7_gram247_left.bind (run row12112Orientation.signs 17 0x82b682b3b283b873b387b873b863b263b387b873b863b387b873b863b372b2767283) = box12112_7_gram248_run0 :=
  box12112_7_gram248_run0_eq

def box12112_7_gram248 : Tree 12 := .close 17 0x82b682b3b283b873b387b873b863b263b387b873b863b387b873b863b372b2767283
private theorem box12112_7_gram248_checked : box12112_7_gram248.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram247_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram248_run (by decide +kernel)

private def box12112_7_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram247_right.bind (run row12112Orientation.signs 3 0x63b776838632))).map Grid.toRows)
private def box12112_7_gram249_run0 : Option (Grid 12) := box12112_7_gram249_run0Rows.map Grid.ofRows
private theorem box12112_7_gram249_run0_eq : (box12112_7_gram247_right.bind (run row12112Orientation.signs 3 0x63b776838632)) = box12112_7_gram249_run0 := by decide +kernel

private theorem box12112_7_gram249_run : box12112_7_gram247_right.bind (run row12112Orientation.signs 3 0x63b776838632) = box12112_7_gram249_run0 :=
  box12112_7_gram249_run0_eq

def box12112_7_gram249 : Tree 12 := .close 3 0x63b776838632
private theorem box12112_7_gram249_checked : box12112_7_gram249.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram247_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram249_run (by decide +kernel)

def box12112_7_gram247 : Tree 12 := .split 1 0x7683 2 8 (-90673233035280) box12112_7_gram248 box12112_7_gram249
private theorem box12112_7_gram247_checked : box12112_7_gram247.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram246_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram247_run box12112_7_gram247_left_eq box12112_7_gram247_right_eq box12112_7_gram248_checked box12112_7_gram249_checked

private def box12112_7_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram246_right.bind (run row12112Orientation.signs 13 0x76b37683863263b7b3877683b873b863863263b7b37676838632))).map Grid.toRows)
private def box12112_7_gram250_run0 : Option (Grid 12) := box12112_7_gram250_run0Rows.map Grid.ofRows
private theorem box12112_7_gram250_run0_eq : (box12112_7_gram246_right.bind (run row12112Orientation.signs 13 0x76b37683863263b7b3877683b873b863863263b7b37676838632)) = box12112_7_gram250_run0 := by decide +kernel

private theorem box12112_7_gram250_run : box12112_7_gram246_right.bind (run row12112Orientation.signs 13 0x76b37683863263b7b3877683b873b863863263b7b37676838632) = box12112_7_gram250_run0 :=
  box12112_7_gram250_run0_eq

def box12112_7_gram250 : Tree 12 := .close 13 0x76b37683863263b7b3877683b873b863863263b7b37676838632
private theorem box12112_7_gram250_checked : box12112_7_gram250.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram246_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram250_run (by decide +kernel)

def box12112_7_gram246 : Tree 12 := .split 5 0x72638632768386526532 3 6 (-11866337580396) box12112_7_gram247 box12112_7_gram250
private theorem box12112_7_gram246_checked : box12112_7_gram246.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram245_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram246_run box12112_7_gram246_left_eq box12112_7_gram246_right_eq box12112_7_gram247_checked box12112_7_gram250_checked

private def box12112_7_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram245_right.bind (run row12112Orientation.signs 5 0x51205063653260322130))).map Grid.toRows)
private def box12112_7_gram251_run0 : Option (Grid 12) := box12112_7_gram251_run0Rows.map Grid.ofRows
private theorem box12112_7_gram251_run0_eq : (box12112_7_gram245_right.bind (run row12112Orientation.signs 5 0x51205063653260322130)) = box12112_7_gram251_run0 := by decide +kernel

private theorem box12112_7_gram251_run : box12112_7_gram245_right.bind (run row12112Orientation.signs 5 0x51205063653260322130) = box12112_7_gram251_run0 :=
  box12112_7_gram251_run0_eq

private def box12112_7_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram251_run0 0 0 3 6 (-11866337580396) false).map Grid.toRows)
private def box12112_7_gram251_left : Option (Grid 12) := box12112_7_gram251_leftRows.map Grid.ofRows
private theorem box12112_7_gram251_left_eq : splitChild? row12112Orientation.signs box12112_7_gram251_run0 0 0 3 6 (-11866337580396) false = box12112_7_gram251_left := by decide +kernel

private def box12112_7_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram251_run0 0 0 3 6 (-11866337580396) true).map Grid.toRows)
private def box12112_7_gram251_right : Option (Grid 12) := box12112_7_gram251_rightRows.map Grid.ofRows
private theorem box12112_7_gram251_right_eq : splitChild? row12112Orientation.signs box12112_7_gram251_run0 0 0 3 6 (-11866337580396) true = box12112_7_gram251_right := by decide +kernel

private def box12112_7_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram251_left.bind (run row12112Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12112_7_gram252_run0 : Option (Grid 12) := box12112_7_gram252_run0Rows.map Grid.ofRows
private theorem box12112_7_gram252_run0_eq : (box12112_7_gram251_left.bind (run row12112Orientation.signs 1 0x7263)) = box12112_7_gram252_run0 := by decide +kernel

private theorem box12112_7_gram252_run : box12112_7_gram251_left.bind (run row12112Orientation.signs 1 0x7263) = box12112_7_gram252_run0 :=
  box12112_7_gram252_run0_eq

private def box12112_7_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram252_run0 0 0 2 8 (-87828585099818) false).map Grid.toRows)
private def box12112_7_gram252_left : Option (Grid 12) := box12112_7_gram252_leftRows.map Grid.ofRows
private theorem box12112_7_gram252_left_eq : splitChild? row12112Orientation.signs box12112_7_gram252_run0 0 0 2 8 (-87828585099818) false = box12112_7_gram252_left := by decide +kernel

private def box12112_7_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram252_run0 0 0 2 8 (-87828585099818) true).map Grid.toRows)
private def box12112_7_gram252_right : Option (Grid 12) := box12112_7_gram252_rightRows.map Grid.ofRows
private theorem box12112_7_gram252_right_eq : splitChild? row12112Orientation.signs box12112_7_gram252_run0 0 0 2 8 (-87828585099818) true = box12112_7_gram252_right := by decide +kernel

private def box12112_7_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram252_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_7_gram253_run0 : Option (Grid 12) := box12112_7_gram253_run0Rows.map Grid.ofRows
private theorem box12112_7_gram253_run0_eq : (box12112_7_gram252_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_7_gram253_run0 := by decide +kernel

private theorem box12112_7_gram253_run : box12112_7_gram252_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_7_gram253_run0 :=
  box12112_7_gram253_run0_eq

private def box12112_7_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram253_run0 0 0 2 3 (66937169100546) false).map Grid.toRows)
private def box12112_7_gram253_left : Option (Grid 12) := box12112_7_gram253_leftRows.map Grid.ofRows
private theorem box12112_7_gram253_left_eq : splitChild? row12112Orientation.signs box12112_7_gram253_run0 0 0 2 3 (66937169100546) false = box12112_7_gram253_left := by decide +kernel

private def box12112_7_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram253_run0 0 0 2 3 (66937169100546) true).map Grid.toRows)
private def box12112_7_gram253_right : Option (Grid 12) := box12112_7_gram253_rightRows.map Grid.ofRows
private theorem box12112_7_gram253_right_eq : splitChild? row12112Orientation.signs box12112_7_gram253_run0 0 0 2 3 (66937169100546) true = box12112_7_gram253_right := by decide +kernel

private def box12112_7_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram253_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5a1949182a152b532b132a2b89286a8b586b3b873b563b263b387b873b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b372b832b387b873b863b263b372b263b372b276b16576838632728353825182865265328132613251322130))).map Grid.toRows)
private def box12112_7_gram254_run0 : Option (Grid 12) := box12112_7_gram254_run0Rows.map Grid.ofRows
private theorem box12112_7_gram254_run0_eq : (box12112_7_gram253_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5a1949182a152b532b132a2b89286a8b586b3b873b563b263b387b873b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b372b832b387b873b863b263b372b263b372b276b16576838632728353825182865265328132613251322130)) = box12112_7_gram254_run0 := by decide +kernel

private def box12112_7_gram254_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram254_run0.bind (run row12112Orientation.signs 28 0x51baa1b8a8b5b1a5a1949182a152b532b132a2b89286a8b586b3b873b563b263b387b873b832b387b873b263b832b387b873b263b832b387))).map Grid.toRows)
private def box12112_7_gram254_run32 : Option (Grid 12) := box12112_7_gram254_run32Rows.map Grid.ofRows
private theorem box12112_7_gram254_run32_eq : (box12112_7_gram254_run0.bind (run row12112Orientation.signs 28 0x51baa1b8a8b5b1a5a1949182a152b532b132a2b89286a8b586b3b873b563b263b387b873b832b387b873b263b832b387b873b263b832b387)) = box12112_7_gram254_run32 := by decide +kernel

private theorem box12112_7_gram254_run : box12112_7_gram253_left.bind (run row12112Orientation.signs 60 0x51baa1b8a8b5b1a5a1949182a152b532b132a2b89286a8b586b3b873b563b263b387b873b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b372b832b387b873b863b263b372b263b372b276b16576838632728353825182865265328132613251322130) = box12112_7_gram254_run32 :=
  run_from_eq row12112Orientation.signs 32 28 0x51baa1b8a8b5b1a5a1949182a152b532b132a2b89286a8b586b3b873b563b263b387b873b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b372b832b387b873b863b263b372b263b372b276b16576838632728353825182865265328132613251322130 box12112_7_gram254_run0_eq (box12112_7_gram254_run32_eq)

def box12112_7_gram254 : Tree 12 := .close 60 0x51baa1b8a8b5b1a5a1949182a152b532b132a2b89286a8b586b3b873b563b263b387b873b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b372b832b387b873b863b263b372b263b372b276b16576838632728353825182865265328132613251322130
private theorem box12112_7_gram254_checked : box12112_7_gram254.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram253_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram254_run (by decide +kernel)

private def box12112_7_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram253_right.bind (run row12112Orientation.signs 19 0x8690907190218673907391827632813271327032728372639362815251328032603292712130))).map Grid.toRows)
private def box12112_7_gram255_run0 : Option (Grid 12) := box12112_7_gram255_run0Rows.map Grid.ofRows
private theorem box12112_7_gram255_run0_eq : (box12112_7_gram253_right.bind (run row12112Orientation.signs 19 0x8690907190218673907391827632813271327032728372639362815251328032603292712130)) = box12112_7_gram255_run0 := by decide +kernel

private theorem box12112_7_gram255_run : box12112_7_gram253_right.bind (run row12112Orientation.signs 19 0x8690907190218673907391827632813271327032728372639362815251328032603292712130) = box12112_7_gram255_run0 :=
  box12112_7_gram255_run0_eq

private def box12112_7_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram255_run0 0 0 3 6 (-23929224488543) false).map Grid.toRows)
private def box12112_7_gram255_left : Option (Grid 12) := box12112_7_gram255_leftRows.map Grid.ofRows
private theorem box12112_7_gram255_left_eq : splitChild? row12112Orientation.signs box12112_7_gram255_run0 0 0 3 6 (-23929224488543) false = box12112_7_gram255_left := by decide +kernel

private def box12112_7_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram255_run0 0 0 3 6 (-23929224488543) true).map Grid.toRows)
private def box12112_7_gram255_right : Option (Grid 12) := box12112_7_gram255_rightRows.map Grid.ofRows
private theorem box12112_7_gram255_right_eq : splitChild? row12112Orientation.signs box12112_7_gram255_run0 0 0 3 6 (-23929224488543) true = box12112_7_gram255_right := by decide +kernel

private def box12112_7_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram255_left.bind (run row12112Orientation.signs 32 0x81646483849143914381846186906480619481639182908290528491927186906480928661947183816390638063958291825082936292718690648092866194906380639362907186906480928690638063918293628690928690639362927186909286906380639362869092868063869080638690906380639362863261326032))).map Grid.toRows)
private def box12112_7_gram256_run0 : Option (Grid 12) := box12112_7_gram256_run0Rows.map Grid.ofRows
private theorem box12112_7_gram256_run0_eq : (box12112_7_gram255_left.bind (run row12112Orientation.signs 32 0x81646483849143914381846186906480619481639182908290528491927186906480928661947183816390638063958291825082936292718690648092866194906380639362907186906480928690638063918293628690928690639362927186909286906380639362869092868063869080638690906380639362863261326032)) = box12112_7_gram256_run0 := by decide +kernel

private def box12112_7_gram256_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram256_run0.bind (run row12112Orientation.signs 32 0x816464838491439143818461869064806194816391829082905284919271869064809286619471838163906380639582918250829362927186906480928661949063))).map Grid.toRows)
private def box12112_7_gram256_run32 : Option (Grid 12) := box12112_7_gram256_run32Rows.map Grid.ofRows
private theorem box12112_7_gram256_run32_eq : (box12112_7_gram256_run0.bind (run row12112Orientation.signs 32 0x816464838491439143818461869064806194816391829082905284919271869064809286619471838163906380639582918250829362927186906480928661949063)) = box12112_7_gram256_run32 := by decide +kernel

private def box12112_7_gram256_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram256_run32.bind (run row12112Orientation.signs 1 0x8164))).map Grid.toRows)
private def box12112_7_gram256_run64 : Option (Grid 12) := box12112_7_gram256_run64Rows.map Grid.ofRows
private theorem box12112_7_gram256_run64_eq : (box12112_7_gram256_run32.bind (run row12112Orientation.signs 1 0x8164)) = box12112_7_gram256_run64 := by decide +kernel

private theorem box12112_7_gram256_run : box12112_7_gram255_left.bind (run row12112Orientation.signs 65 0x81646483849143914381846186906480619481639182908290528491927186906480928661947183816390638063958291825082936292718690648092866194906380639362907186906480928690638063918293628690928690639362927186909286906380639362869092868063869080638690906380639362863261326032) = box12112_7_gram256_run64 :=
  run_from_eq row12112Orientation.signs 32 33 0x81646483849143914381846186906480619481639182908290528491927186906480928661947183816390638063958291825082936292718690648092866194906380639362907186906480928690638063918293628690928690639362927186909286906380639362869092868063869080638690906380639362863261326032 box12112_7_gram256_run0_eq (run_from_eq row12112Orientation.signs 32 1 0x816464838491439143818461869064806194816391829082905284919271869064809286619471838163906380639582918250829362927186906480928661949063 box12112_7_gram256_run32_eq (box12112_7_gram256_run64_eq))

def box12112_7_gram256 : Tree 12 := .close 65 0x81646483849143914381846186906480619481639182908290528491927186906480928661947183816390638063958291825082936292718690648092866194906380639362907186906480928690638063918293628690928690639362927186909286906380639362869092868063869080638690906380639362863261326032
private theorem box12112_7_gram256_checked : box12112_7_gram256.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram255_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram256_run (by decide +kernel)

private def box12112_7_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram255_right.bind (run row12112Orientation.signs 19 0xb2638063b372b263b372b263b372b263b372b263b376b1657683906393628632653261326032))).map Grid.toRows)
private def box12112_7_gram257_run0 : Option (Grid 12) := box12112_7_gram257_run0Rows.map Grid.ofRows
private theorem box12112_7_gram257_run0_eq : (box12112_7_gram255_right.bind (run row12112Orientation.signs 19 0xb2638063b372b263b372b263b372b263b372b263b376b1657683906393628632653261326032)) = box12112_7_gram257_run0 := by decide +kernel

private theorem box12112_7_gram257_run : box12112_7_gram255_right.bind (run row12112Orientation.signs 19 0xb2638063b372b263b372b263b372b263b372b263b376b1657683906393628632653261326032) = box12112_7_gram257_run0 :=
  box12112_7_gram257_run0_eq

private def box12112_7_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram257_run0 0 0 2 8 (-99572289266461) false).map Grid.toRows)
private def box12112_7_gram257_left : Option (Grid 12) := box12112_7_gram257_leftRows.map Grid.ofRows
private theorem box12112_7_gram257_left_eq : splitChild? row12112Orientation.signs box12112_7_gram257_run0 0 0 2 8 (-99572289266461) false = box12112_7_gram257_left := by decide +kernel

private def box12112_7_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram257_run0 0 0 2 8 (-99572289266461) true).map Grid.toRows)
private def box12112_7_gram257_right : Option (Grid 12) := box12112_7_gram257_rightRows.map Grid.ofRows
private theorem box12112_7_gram257_right_eq : splitChild? row12112Orientation.signs box12112_7_gram257_run0 0 0 2 8 (-99572289266461) true = box12112_7_gram257_right := by decide +kernel

private def box12112_7_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram257_left.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472837183b563b2636582538291825182b372863281328690))).map Grid.toRows)
private def box12112_7_gram258_run0 : Option (Grid 12) := box12112_7_gram258_run0Rows.map Grid.ofRows
private theorem box12112_7_gram258_run0_eq : (box12112_7_gram257_left.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472837183b563b2636582538291825182b372863281328690)) = box12112_7_gram258_run0 := by decide +kernel

private theorem box12112_7_gram258_run : box12112_7_gram257_left.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472837183b563b2636582538291825182b372863281328690) = box12112_7_gram258_run0 :=
  box12112_7_gram258_run0_eq

def box12112_7_gram258 : Tree 12 := .close 15 0x21b7b1a5a19472837183b563b2636582538291825182b372863281328690
private theorem box12112_7_gram258_checked : box12112_7_gram258.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram257_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram258_run (by decide +kernel)

private def box12112_7_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram257_right.bind (run row12112Orientation.signs 10 0x21b7b1a5a194b563658253829182518286328132))).map Grid.toRows)
private def box12112_7_gram259_run0 : Option (Grid 12) := box12112_7_gram259_run0Rows.map Grid.ofRows
private theorem box12112_7_gram259_run0_eq : (box12112_7_gram257_right.bind (run row12112Orientation.signs 10 0x21b7b1a5a194b563658253829182518286328132)) = box12112_7_gram259_run0 := by decide +kernel

private theorem box12112_7_gram259_run : box12112_7_gram257_right.bind (run row12112Orientation.signs 10 0x21b7b1a5a194b563658253829182518286328132) = box12112_7_gram259_run0 :=
  box12112_7_gram259_run0_eq

def box12112_7_gram259 : Tree 12 := .close 10 0x21b7b1a5a194b563658253829182518286328132
private theorem box12112_7_gram259_checked : box12112_7_gram259.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram257_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram259_run (by decide +kernel)

def box12112_7_gram257 : Tree 12 := .split 19 0xb2638063b372b263b372b263b372b263b372b263b376b1657683906393628632653261326032 2 8 (-99572289266461) box12112_7_gram258 box12112_7_gram259
private theorem box12112_7_gram257_checked : box12112_7_gram257.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram255_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram257_run box12112_7_gram257_left_eq box12112_7_gram257_right_eq box12112_7_gram258_checked box12112_7_gram259_checked

def box12112_7_gram255 : Tree 12 := .split 19 0x8690907190218673907391827632813271327032728372639362815251328032603292712130 3 6 (-23929224488543) box12112_7_gram256 box12112_7_gram257
private theorem box12112_7_gram255_checked : box12112_7_gram255.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram253_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram255_run box12112_7_gram255_left_eq box12112_7_gram255_right_eq box12112_7_gram256_checked box12112_7_gram257_checked

def box12112_7_gram253 : Tree 12 := .split 1 0x7283 2 3 (66937169100546) box12112_7_gram254 box12112_7_gram255
private theorem box12112_7_gram253_checked : box12112_7_gram253.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram252_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram253_run box12112_7_gram253_left_eq box12112_7_gram253_right_eq box12112_7_gram254_checked box12112_7_gram255_checked

private def box12112_7_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram252_right.bind (run row12112Orientation.signs 2 0x86328652))).map Grid.toRows)
private def box12112_7_gram260_run0 : Option (Grid 12) := box12112_7_gram260_run0Rows.map Grid.ofRows
private theorem box12112_7_gram260_run0_eq : (box12112_7_gram252_right.bind (run row12112Orientation.signs 2 0x86328652)) = box12112_7_gram260_run0 := by decide +kernel

private theorem box12112_7_gram260_run : box12112_7_gram252_right.bind (run row12112Orientation.signs 2 0x86328652) = box12112_7_gram260_run0 :=
  box12112_7_gram260_run0_eq

private def box12112_7_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram260_run0 0 0 2 3 (66937169100546) false).map Grid.toRows)
private def box12112_7_gram260_left : Option (Grid 12) := box12112_7_gram260_leftRows.map Grid.ofRows
private theorem box12112_7_gram260_left_eq : splitChild? row12112Orientation.signs box12112_7_gram260_run0 0 0 2 3 (66937169100546) false = box12112_7_gram260_left := by decide +kernel

private def box12112_7_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram260_run0 0 0 2 3 (66937169100546) true).map Grid.toRows)
private def box12112_7_gram260_right : Option (Grid 12) := box12112_7_gram260_rightRows.map Grid.ofRows
private theorem box12112_7_gram260_right_eq : splitChild? row12112Orientation.signs box12112_7_gram260_run0 0 0 2 3 (66937169100546) true = box12112_7_gram260_right := by decide +kernel

private def box12112_7_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram260_left.bind (run row12112Orientation.signs 11 0x81949182846164809286806386328132613260322130))).map Grid.toRows)
private def box12112_7_gram261_run0 : Option (Grid 12) := box12112_7_gram261_run0Rows.map Grid.ofRows
private theorem box12112_7_gram261_run0_eq : (box12112_7_gram260_left.bind (run row12112Orientation.signs 11 0x81949182846164809286806386328132613260322130)) = box12112_7_gram261_run0 := by decide +kernel

private theorem box12112_7_gram261_run : box12112_7_gram260_left.bind (run row12112Orientation.signs 11 0x81949182846164809286806386328132613260322130) = box12112_7_gram261_run0 :=
  box12112_7_gram261_run0_eq

def box12112_7_gram261 : Tree 12 := .close 11 0x81949182846164809286806386328132613260322130
private theorem box12112_7_gram261_checked : box12112_7_gram261.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram260_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram261_run (by decide +kernel)

private def box12112_7_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram260_right.bind (run row12112Orientation.signs 10 0x8194846161946480806391828132613260322130))).map Grid.toRows)
private def box12112_7_gram262_run0 : Option (Grid 12) := box12112_7_gram262_run0Rows.map Grid.ofRows
private theorem box12112_7_gram262_run0_eq : (box12112_7_gram260_right.bind (run row12112Orientation.signs 10 0x8194846161946480806391828132613260322130)) = box12112_7_gram262_run0 := by decide +kernel

private theorem box12112_7_gram262_run : box12112_7_gram260_right.bind (run row12112Orientation.signs 10 0x8194846161946480806391828132613260322130) = box12112_7_gram262_run0 :=
  box12112_7_gram262_run0_eq

def box12112_7_gram262 : Tree 12 := .close 10 0x8194846161946480806391828132613260322130
private theorem box12112_7_gram262_checked : box12112_7_gram262.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram260_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram262_run (by decide +kernel)

def box12112_7_gram260 : Tree 12 := .split 2 0x86328652 2 3 (66937169100546) box12112_7_gram261 box12112_7_gram262
private theorem box12112_7_gram260_checked : box12112_7_gram260.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram252_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram260_run box12112_7_gram260_left_eq box12112_7_gram260_right_eq box12112_7_gram261_checked box12112_7_gram262_checked

def box12112_7_gram252 : Tree 12 := .split 1 0x7263 2 8 (-87828585099818) box12112_7_gram253 box12112_7_gram260
private theorem box12112_7_gram252_checked : box12112_7_gram252.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram251_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram252_run box12112_7_gram252_left_eq box12112_7_gram252_right_eq box12112_7_gram253_checked box12112_7_gram260_checked

private def box12112_7_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram251_right.bind (run row12112Orientation.signs 1 0x6532))).map Grid.toRows)
private def box12112_7_gram263_run0 : Option (Grid 12) := box12112_7_gram263_run0Rows.map Grid.ofRows
private theorem box12112_7_gram263_run0_eq : (box12112_7_gram251_right.bind (run row12112Orientation.signs 1 0x6532)) = box12112_7_gram263_run0 := by decide +kernel

private theorem box12112_7_gram263_run : box12112_7_gram251_right.bind (run row12112Orientation.signs 1 0x6532) = box12112_7_gram263_run0 :=
  box12112_7_gram263_run0_eq

private def box12112_7_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram263_run0 0 0 2 8 (-87828585099818) false).map Grid.toRows)
private def box12112_7_gram263_left : Option (Grid 12) := box12112_7_gram263_leftRows.map Grid.ofRows
private theorem box12112_7_gram263_left_eq : splitChild? row12112Orientation.signs box12112_7_gram263_run0 0 0 2 8 (-87828585099818) false = box12112_7_gram263_left := by decide +kernel

private def box12112_7_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram263_run0 0 0 2 8 (-87828585099818) true).map Grid.toRows)
private def box12112_7_gram263_right : Option (Grid 12) := box12112_7_gram263_rightRows.map Grid.ofRows
private theorem box12112_7_gram263_right_eq : splitChild? row12112Orientation.signs box12112_7_gram263_run0 0 0 2 8 (-87828585099818) true = box12112_7_gram263_right := by decide +kernel

private theorem box12112_7_gram264_run : box12112_7_gram263_left.bind (run row12112Orientation.signs 0 0x0) = box12112_7_gram263_left :=
  run_from_zero row12112Orientation.signs 0 box12112_7_gram263_left

private def box12112_7_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram263_left 0 0 2 3 (66937169100546) false).map Grid.toRows)
private def box12112_7_gram264_left : Option (Grid 12) := box12112_7_gram264_leftRows.map Grid.ofRows
private theorem box12112_7_gram264_left_eq : splitChild? row12112Orientation.signs box12112_7_gram263_left 0 0 2 3 (66937169100546) false = box12112_7_gram264_left := by decide +kernel

private def box12112_7_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram263_left 0 0 2 3 (66937169100546) true).map Grid.toRows)
private def box12112_7_gram264_right : Option (Grid 12) := box12112_7_gram264_rightRows.map Grid.ofRows
private theorem box12112_7_gram264_right_eq : splitChild? row12112Orientation.signs box12112_7_gram263_left 0 0 2 3 (66937169100546) true = box12112_7_gram264_right := by decide +kernel

private def box12112_7_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram264_left.bind (run row12112Orientation.signs 25 0xb273b263b321b387b1a5b873b863b563b263b3726532b13251325386b263b372b16286327283b26372638652653261322130))).map Grid.toRows)
private def box12112_7_gram265_run0 : Option (Grid 12) := box12112_7_gram265_run0Rows.map Grid.ofRows
private theorem box12112_7_gram265_run0_eq : (box12112_7_gram264_left.bind (run row12112Orientation.signs 25 0xb273b263b321b387b1a5b873b863b563b263b3726532b13251325386b263b372b16286327283b26372638652653261322130)) = box12112_7_gram265_run0 := by decide +kernel

private theorem box12112_7_gram265_run : box12112_7_gram264_left.bind (run row12112Orientation.signs 25 0xb273b263b321b387b1a5b873b863b563b263b3726532b13251325386b263b372b16286327283b26372638652653261322130) = box12112_7_gram265_run0 :=
  box12112_7_gram265_run0_eq

def box12112_7_gram265 : Tree 12 := .close 25 0xb273b263b321b387b1a5b873b863b563b263b3726532b13251325386b263b372b16286327283b26372638652653261322130
private theorem box12112_7_gram265_checked : box12112_7_gram265.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram264_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram265_run (by decide +kernel)

private def box12112_7_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram264_right.bind (run row12112Orientation.signs 11 0x92717283728186528132b16281526132513272302130))).map Grid.toRows)
private def box12112_7_gram266_run0 : Option (Grid 12) := box12112_7_gram266_run0Rows.map Grid.ofRows
private theorem box12112_7_gram266_run0_eq : (box12112_7_gram264_right.bind (run row12112Orientation.signs 11 0x92717283728186528132b16281526132513272302130)) = box12112_7_gram266_run0 := by decide +kernel

private theorem box12112_7_gram266_run : box12112_7_gram264_right.bind (run row12112Orientation.signs 11 0x92717283728186528132b16281526132513272302130) = box12112_7_gram266_run0 :=
  box12112_7_gram266_run0_eq

private def box12112_7_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram266_run0 0 0 3 6 (196549327751) false).map Grid.toRows)
private def box12112_7_gram266_left : Option (Grid 12) := box12112_7_gram266_leftRows.map Grid.ofRows
private theorem box12112_7_gram266_left_eq : splitChild? row12112Orientation.signs box12112_7_gram266_run0 0 0 3 6 (196549327751) false = box12112_7_gram266_left := by decide +kernel

private def box12112_7_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram266_run0 0 0 3 6 (196549327751) true).map Grid.toRows)
private def box12112_7_gram266_right : Option (Grid 12) := box12112_7_gram266_rightRows.map Grid.ofRows
private theorem box12112_7_gram266_right_eq : splitChild? row12112Orientation.signs box12112_7_gram266_run0 0 0 3 6 (196549327751) true = box12112_7_gram266_right := by decide +kernel

private def box12112_7_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram266_left.bind (run row12112Orientation.signs 14 0xb1328673b26376b3b372b263b372b263b372b263b372b263b372b263))).map Grid.toRows)
private def box12112_7_gram267_run0 : Option (Grid 12) := box12112_7_gram267_run0Rows.map Grid.ofRows
private theorem box12112_7_gram267_run0_eq : (box12112_7_gram266_left.bind (run row12112Orientation.signs 14 0xb1328673b26376b3b372b263b372b263b372b263b372b263b372b263)) = box12112_7_gram267_run0 := by decide +kernel

private theorem box12112_7_gram267_run : box12112_7_gram266_left.bind (run row12112Orientation.signs 14 0xb1328673b26376b3b372b263b372b263b372b263b372b263b372b263) = box12112_7_gram267_run0 :=
  box12112_7_gram267_run0_eq

private def box12112_7_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram267_run0 0 0 2 8 (-99572289266461) false).map Grid.toRows)
private def box12112_7_gram267_left : Option (Grid 12) := box12112_7_gram267_leftRows.map Grid.ofRows
private theorem box12112_7_gram267_left_eq : splitChild? row12112Orientation.signs box12112_7_gram267_run0 0 0 2 8 (-99572289266461) false = box12112_7_gram267_left := by decide +kernel

private def box12112_7_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram267_run0 0 0 2 8 (-99572289266461) true).map Grid.toRows)
private def box12112_7_gram267_right : Option (Grid 12) := box12112_7_gram267_rightRows.map Grid.ofRows
private theorem box12112_7_gram267_right_eq : splitChild? row12112Orientation.signs box12112_7_gram267_run0 0 0 2 8 (-99572289266461) true = box12112_7_gram267_right := by decide +kernel

private def box12112_7_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram267_left.bind (run row12112Orientation.signs 10 0x21b7b1a5a1947183b56365825382918251828632))).map Grid.toRows)
private def box12112_7_gram268_run0 : Option (Grid 12) := box12112_7_gram268_run0Rows.map Grid.ofRows
private theorem box12112_7_gram268_run0_eq : (box12112_7_gram267_left.bind (run row12112Orientation.signs 10 0x21b7b1a5a1947183b56365825382918251828632)) = box12112_7_gram268_run0 := by decide +kernel

private theorem box12112_7_gram268_run : box12112_7_gram267_left.bind (run row12112Orientation.signs 10 0x21b7b1a5a1947183b56365825382918251828632) = box12112_7_gram268_run0 :=
  box12112_7_gram268_run0_eq

def box12112_7_gram268 : Tree 12 := .close 10 0x21b7b1a5a1947183b56365825382918251828632
private theorem box12112_7_gram268_checked : box12112_7_gram268.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram267_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram268_run (by decide +kernel)

private def box12112_7_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram267_right.bind (run row12112Orientation.signs 10 0xb1a5a194b5636582538291825182b37286328132))).map Grid.toRows)
private def box12112_7_gram269_run0 : Option (Grid 12) := box12112_7_gram269_run0Rows.map Grid.ofRows
private theorem box12112_7_gram269_run0_eq : (box12112_7_gram267_right.bind (run row12112Orientation.signs 10 0xb1a5a194b5636582538291825182b37286328132)) = box12112_7_gram269_run0 := by decide +kernel

private theorem box12112_7_gram269_run : box12112_7_gram267_right.bind (run row12112Orientation.signs 10 0xb1a5a194b5636582538291825182b37286328132) = box12112_7_gram269_run0 :=
  box12112_7_gram269_run0_eq

def box12112_7_gram269 : Tree 12 := .close 10 0xb1a5a194b5636582538291825182b37286328132
private theorem box12112_7_gram269_checked : box12112_7_gram269.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram267_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram269_run (by decide +kernel)

def box12112_7_gram267 : Tree 12 := .split 14 0xb1328673b26376b3b372b263b372b263b372b263b372b263b372b263 2 8 (-99572289266461) box12112_7_gram268 box12112_7_gram269
private theorem box12112_7_gram267_checked : box12112_7_gram267.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram266_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram267_run box12112_7_gram267_left_eq box12112_7_gram267_right_eq box12112_7_gram268_checked box12112_7_gram269_checked

private def box12112_7_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram266_right.bind (run row12112Orientation.signs 13 0x7263b37276b3b263b372b263b372b263b37286328673b2637632))).map Grid.toRows)
private def box12112_7_gram270_run0 : Option (Grid 12) := box12112_7_gram270_run0Rows.map Grid.ofRows
private theorem box12112_7_gram270_run0_eq : (box12112_7_gram266_right.bind (run row12112Orientation.signs 13 0x7263b37276b3b263b372b263b372b263b37286328673b2637632)) = box12112_7_gram270_run0 := by decide +kernel

private theorem box12112_7_gram270_run : box12112_7_gram266_right.bind (run row12112Orientation.signs 13 0x7263b37276b3b263b372b263b372b263b37286328673b2637632) = box12112_7_gram270_run0 :=
  box12112_7_gram270_run0_eq

private def box12112_7_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram270_run0 0 0 2 8 (-99572289266461) false).map Grid.toRows)
private def box12112_7_gram270_left : Option (Grid 12) := box12112_7_gram270_leftRows.map Grid.ofRows
private theorem box12112_7_gram270_left_eq : splitChild? row12112Orientation.signs box12112_7_gram270_run0 0 0 2 8 (-99572289266461) false = box12112_7_gram270_left := by decide +kernel

private def box12112_7_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram270_run0 0 0 2 8 (-99572289266461) true).map Grid.toRows)
private def box12112_7_gram270_right : Option (Grid 12) := box12112_7_gram270_rightRows.map Grid.ofRows
private theorem box12112_7_gram270_right_eq : splitChild? row12112Orientation.signs box12112_7_gram270_run0 0 0 2 8 (-99572289266461) true = box12112_7_gram270_right := by decide +kernel

private def box12112_7_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram270_left.bind (run row12112Orientation.signs 11 0xb1a5a194b5636582538291825182b3726532b1328132))).map Grid.toRows)
private def box12112_7_gram271_run0 : Option (Grid 12) := box12112_7_gram271_run0Rows.map Grid.ofRows
private theorem box12112_7_gram271_run0_eq : (box12112_7_gram270_left.bind (run row12112Orientation.signs 11 0xb1a5a194b5636582538291825182b3726532b1328132)) = box12112_7_gram271_run0 := by decide +kernel

private theorem box12112_7_gram271_run : box12112_7_gram270_left.bind (run row12112Orientation.signs 11 0xb1a5a194b5636582538291825182b3726532b1328132) = box12112_7_gram271_run0 :=
  box12112_7_gram271_run0_eq

def box12112_7_gram271 : Tree 12 := .close 11 0xb1a5a194b5636582538291825182b3726532b1328132
private theorem box12112_7_gram271_checked : box12112_7_gram271.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram270_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram271_run (by decide +kernel)

private def box12112_7_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram270_right.bind (run row12112Orientation.signs 9 0xb1a5a194b5636582918251828632b1328132))).map Grid.toRows)
private def box12112_7_gram272_run0 : Option (Grid 12) := box12112_7_gram272_run0Rows.map Grid.ofRows
private theorem box12112_7_gram272_run0_eq : (box12112_7_gram270_right.bind (run row12112Orientation.signs 9 0xb1a5a194b5636582918251828632b1328132)) = box12112_7_gram272_run0 := by decide +kernel

private theorem box12112_7_gram272_run : box12112_7_gram270_right.bind (run row12112Orientation.signs 9 0xb1a5a194b5636582918251828632b1328132) = box12112_7_gram272_run0 :=
  box12112_7_gram272_run0_eq

def box12112_7_gram272 : Tree 12 := .close 9 0xb1a5a194b5636582918251828632b1328132
private theorem box12112_7_gram272_checked : box12112_7_gram272.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram270_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram272_run (by decide +kernel)

def box12112_7_gram270 : Tree 12 := .split 13 0x7263b37276b3b263b372b263b372b263b37286328673b2637632 2 8 (-99572289266461) box12112_7_gram271 box12112_7_gram272
private theorem box12112_7_gram270_checked : box12112_7_gram270.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram266_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram270_run box12112_7_gram270_left_eq box12112_7_gram270_right_eq box12112_7_gram271_checked box12112_7_gram272_checked

def box12112_7_gram266 : Tree 12 := .split 11 0x92717283728186528132b16281526132513272302130 3 6 (196549327751) box12112_7_gram267 box12112_7_gram270
private theorem box12112_7_gram266_checked : box12112_7_gram266.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram264_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram266_run box12112_7_gram266_left_eq box12112_7_gram266_right_eq box12112_7_gram267_checked box12112_7_gram270_checked

def box12112_7_gram264 : Tree 12 := .split 0 0x0 2 3 (66937169100546) box12112_7_gram265 box12112_7_gram266
private theorem box12112_7_gram264_checked : box12112_7_gram264.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram263_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram264_run box12112_7_gram264_left_eq box12112_7_gram264_right_eq box12112_7_gram265_checked box12112_7_gram266_checked

private def box12112_7_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram263_right.bind (run row12112Orientation.signs 32 0x10a3a3b2a321a280a180a2b832b8a0b8b387a8b5a3b582b3b283b873b563b263b06380636082a152b832a380a2b8a0b8b3875386a086a8b5b873b073b863b563b263b0638063a6536082a052653251327081b3875386b873b86380636532b3875386b873b863b37676836582863286528132))).map Grid.toRows)
private def box12112_7_gram273_run0 : Option (Grid 12) := box12112_7_gram273_run0Rows.map Grid.ofRows
private theorem box12112_7_gram273_run0_eq : (box12112_7_gram263_right.bind (run row12112Orientation.signs 32 0x10a3a3b2a321a280a180a2b832b8a0b8b387a8b5a3b582b3b283b873b563b263b06380636082a152b832a380a2b8a0b8b3875386a086a8b5b873b073b863b563b263b0638063a6536082a052653251327081b3875386b873b86380636532b3875386b873b863b37676836582863286528132)) = box12112_7_gram273_run0 := by decide +kernel

private def box12112_7_gram273_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram273_run0.bind (run row12112Orientation.signs 25 0x10a3a3b2a321a280a180a2b832b8a0b8b387a8b5a3b582b3b283b873b563b263b06380636082a152b832a380a2b8a0b8b387))).map Grid.toRows)
private def box12112_7_gram273_run32 : Option (Grid 12) := box12112_7_gram273_run32Rows.map Grid.ofRows
private theorem box12112_7_gram273_run32_eq : (box12112_7_gram273_run0.bind (run row12112Orientation.signs 25 0x10a3a3b2a321a280a180a2b832b8a0b8b387a8b5a3b582b3b283b873b563b263b06380636082a152b832a380a2b8a0b8b387)) = box12112_7_gram273_run32 := by decide +kernel

private theorem box12112_7_gram273_run : box12112_7_gram263_right.bind (run row12112Orientation.signs 57 0x10a3a3b2a321a280a180a2b832b8a0b8b387a8b5a3b582b3b283b873b563b263b06380636082a152b832a380a2b8a0b8b3875386a086a8b5b873b073b863b563b263b0638063a6536082a052653251327081b3875386b873b86380636532b3875386b873b863b37676836582863286528132) = box12112_7_gram273_run32 :=
  run_from_eq row12112Orientation.signs 32 25 0x10a3a3b2a321a280a180a2b832b8a0b8b387a8b5a3b582b3b283b873b563b263b06380636082a152b832a380a2b8a0b8b3875386a086a8b5b873b073b863b563b263b0638063a6536082a052653251327081b3875386b873b86380636532b3875386b873b863b37676836582863286528132 box12112_7_gram273_run0_eq (box12112_7_gram273_run32_eq)

def box12112_7_gram273 : Tree 12 := .close 57 0x10a3a3b2a321a280a180a2b832b8a0b8b387a8b5a3b582b3b283b873b563b263b06380636082a152b832a380a2b8a0b8b3875386a086a8b5b873b073b863b563b263b0638063a6536082a052653251327081b3875386b873b86380636532b3875386b873b863b37676836582863286528132
private theorem box12112_7_gram273_checked : box12112_7_gram273.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram263_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram273_run (by decide +kernel)

def box12112_7_gram263 : Tree 12 := .split 1 0x6532 2 8 (-87828585099818) box12112_7_gram264 box12112_7_gram273
private theorem box12112_7_gram263_checked : box12112_7_gram263.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram251_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram263_run box12112_7_gram263_left_eq box12112_7_gram263_right_eq box12112_7_gram264_checked box12112_7_gram273_checked

def box12112_7_gram251 : Tree 12 := .split 5 0x51205063653260322130 3 6 (-11866337580396) box12112_7_gram252 box12112_7_gram263
private theorem box12112_7_gram251_checked : box12112_7_gram251.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram245_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram251_run box12112_7_gram251_left_eq box12112_7_gram251_right_eq box12112_7_gram252_checked box12112_7_gram263_checked

def box12112_7_gram245 : Tree 12 := .split 0 0x0 2 3 (50413566100351) box12112_7_gram246 box12112_7_gram251
private theorem box12112_7_gram245_checked : box12112_7_gram245.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram244_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram245_run box12112_7_gram245_left_eq box12112_7_gram245_right_eq box12112_7_gram246_checked box12112_7_gram251_checked

private def box12112_7_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram244_right.bind (run row12112Orientation.signs 3 0x865265324285))).map Grid.toRows)
private def box12112_7_gram274_run0 : Option (Grid 12) := box12112_7_gram274_run0Rows.map Grid.ofRows
private theorem box12112_7_gram274_run0_eq : (box12112_7_gram244_right.bind (run row12112Orientation.signs 3 0x865265324285)) = box12112_7_gram274_run0 := by decide +kernel

private theorem box12112_7_gram274_run : box12112_7_gram244_right.bind (run row12112Orientation.signs 3 0x865265324285) = box12112_7_gram274_run0 :=
  box12112_7_gram274_run0_eq

private def box12112_7_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram274_run0 0 0 2 3 (56191779865465) false).map Grid.toRows)
private def box12112_7_gram274_left : Option (Grid 12) := box12112_7_gram274_leftRows.map Grid.ofRows
private theorem box12112_7_gram274_left_eq : splitChild? row12112Orientation.signs box12112_7_gram274_run0 0 0 2 3 (56191779865465) false = box12112_7_gram274_left := by decide +kernel

private def box12112_7_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram274_run0 0 0 2 3 (56191779865465) true).map Grid.toRows)
private def box12112_7_gram274_right : Option (Grid 12) := box12112_7_gram274_rightRows.map Grid.ofRows
private theorem box12112_7_gram274_right_eq : splitChild? row12112Orientation.signs box12112_7_gram274_run0 0 0 2 3 (56191779865465) true = box12112_7_gram274_right := by decide +kernel

private def box12112_7_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram274_left.bind (run row12112Orientation.signs 1 0x8632))).map Grid.toRows)
private def box12112_7_gram275_run0 : Option (Grid 12) := box12112_7_gram275_run0Rows.map Grid.ofRows
private theorem box12112_7_gram275_run0_eq : (box12112_7_gram274_left.bind (run row12112Orientation.signs 1 0x8632)) = box12112_7_gram275_run0 := by decide +kernel

private theorem box12112_7_gram275_run : box12112_7_gram274_left.bind (run row12112Orientation.signs 1 0x8632) = box12112_7_gram275_run0 :=
  box12112_7_gram275_run0_eq

def box12112_7_gram275 : Tree 12 := .close 1 0x8632
private theorem box12112_7_gram275_checked : box12112_7_gram275.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram274_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram275_run (by decide +kernel)

private def box12112_7_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram274_right.bind (run row12112Orientation.signs 12 0x619491849182618284216480421092866082863281322130))).map Grid.toRows)
private def box12112_7_gram276_run0 : Option (Grid 12) := box12112_7_gram276_run0Rows.map Grid.ofRows
private theorem box12112_7_gram276_run0_eq : (box12112_7_gram274_right.bind (run row12112Orientation.signs 12 0x619491849182618284216480421092866082863281322130)) = box12112_7_gram276_run0 := by decide +kernel

private theorem box12112_7_gram276_run : box12112_7_gram274_right.bind (run row12112Orientation.signs 12 0x619491849182618284216480421092866082863281322130) = box12112_7_gram276_run0 :=
  box12112_7_gram276_run0_eq

def box12112_7_gram276 : Tree 12 := .close 12 0x619491849182618284216480421092866082863281322130
private theorem box12112_7_gram276_checked : box12112_7_gram276.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram274_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram276_run (by decide +kernel)

def box12112_7_gram274 : Tree 12 := .split 3 0x865265324285 2 3 (56191779865465) box12112_7_gram275 box12112_7_gram276
private theorem box12112_7_gram274_checked : box12112_7_gram274.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram244_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram274_run box12112_7_gram274_left_eq box12112_7_gram274_right_eq box12112_7_gram275_checked box12112_7_gram276_checked

def box12112_7_gram244 : Tree 12 := .split 1 0x6130 2 8 (-64341176766532) box12112_7_gram245 box12112_7_gram274
theorem box12112_7_gram244_checked : box12112_7_gram244.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram196_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram244_run box12112_7_gram244_left_eq box12112_7_gram244_right_eq box12112_7_gram245_checked box12112_7_gram274_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
