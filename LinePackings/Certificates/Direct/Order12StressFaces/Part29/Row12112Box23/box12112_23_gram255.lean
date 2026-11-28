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
private theorem box12112_23_gram255_run : box12112_23_gram221_right.bind (run row12112Orientation.signs 0 0x0) = box12112_23_gram221_right :=
  run_from_zero row12112Orientation.signs 0 box12112_23_gram221_right

private def box12112_23_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram221_right 0 0 2 3 (38978760866757) false).map Grid.toRows)
private def box12112_23_gram255_left : Option (Grid 12) := box12112_23_gram255_leftRows.map Grid.ofRows
private theorem box12112_23_gram255_left_eq : splitChild? row12112Orientation.signs box12112_23_gram221_right 0 0 2 3 (38978760866757) false = box12112_23_gram255_left := by decide +kernel

private def box12112_23_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram221_right 0 0 2 3 (38978760866757) true).map Grid.toRows)
private def box12112_23_gram255_right : Option (Grid 12) := box12112_23_gram255_rightRows.map Grid.ofRows
private theorem box12112_23_gram255_right_eq : splitChild? row12112Orientation.signs box12112_23_gram221_right 0 0 2 3 (38978760866757) true = box12112_23_gram255_right := by decide +kernel

private def box12112_23_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram255_left.bind (run row12112Orientation.signs 15 0x76b3b263b372b263b3728132b276b1657683816386327283865265322130))).map Grid.toRows)
private def box12112_23_gram256_run0 : Option (Grid 12) := box12112_23_gram256_run0Rows.map Grid.ofRows
private theorem box12112_23_gram256_run0_eq : (box12112_23_gram255_left.bind (run row12112Orientation.signs 15 0x76b3b263b372b263b3728132b276b1657683816386327283865265322130)) = box12112_23_gram256_run0 := by decide +kernel

private theorem box12112_23_gram256_run : box12112_23_gram255_left.bind (run row12112Orientation.signs 15 0x76b3b263b372b263b3728132b276b1657683816386327283865265322130) = box12112_23_gram256_run0 :=
  box12112_23_gram256_run0_eq

private def box12112_23_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram256_run0 0 0 3 6 (-16666236474296) false).map Grid.toRows)
private def box12112_23_gram256_left : Option (Grid 12) := box12112_23_gram256_leftRows.map Grid.ofRows
private theorem box12112_23_gram256_left_eq : splitChild? row12112Orientation.signs box12112_23_gram256_run0 0 0 3 6 (-16666236474296) false = box12112_23_gram256_left := by decide +kernel

private def box12112_23_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram256_run0 0 0 3 6 (-16666236474296) true).map Grid.toRows)
private def box12112_23_gram256_right : Option (Grid 12) := box12112_23_gram256_rightRows.map Grid.ofRows
private theorem box12112_23_gram256_right_eq : splitChild? row12112Orientation.signs box12112_23_gram256_run0 0 0 3 6 (-16666236474296) true = box12112_23_gram256_right := by decide +kernel

private def box12112_23_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram256_left.bind (run row12112Orientation.signs 32 0x5386a8b5a265a6b3b8738673b2637263a253b372b53265325386a3b576b38673b2637263b372b832b532538676b38673b2637263b372a38576b3b2637263b37265325386a8b576b3b8738673b563b2637263b372b832b532538676b3b263b372863265326132))).map Grid.toRows)
private def box12112_23_gram257_run0 : Option (Grid 12) := box12112_23_gram257_run0Rows.map Grid.ofRows
private theorem box12112_23_gram257_run0_eq : (box12112_23_gram256_left.bind (run row12112Orientation.signs 32 0x5386a8b5a265a6b3b8738673b2637263a253b372b53265325386a3b576b38673b2637263b372b832b532538676b38673b2637263b372a38576b3b2637263b37265325386a8b576b3b8738673b563b2637263b372b832b532538676b3b263b372863265326132)) = box12112_23_gram257_run0 := by decide +kernel

private def box12112_23_gram257_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram257_run0.bind (run row12112Orientation.signs 19 0x5386a8b5a265a6b3b8738673b2637263a253b372b53265325386a3b576b38673b2637263b372))).map Grid.toRows)
private def box12112_23_gram257_run32 : Option (Grid 12) := box12112_23_gram257_run32Rows.map Grid.ofRows
private theorem box12112_23_gram257_run32_eq : (box12112_23_gram257_run0.bind (run row12112Orientation.signs 19 0x5386a8b5a265a6b3b8738673b2637263a253b372b53265325386a3b576b38673b2637263b372)) = box12112_23_gram257_run32 := by decide +kernel

private theorem box12112_23_gram257_run : box12112_23_gram256_left.bind (run row12112Orientation.signs 51 0x5386a8b5a265a6b3b8738673b2637263a253b372b53265325386a3b576b38673b2637263b372b832b532538676b38673b2637263b372a38576b3b2637263b37265325386a8b576b3b8738673b563b2637263b372b832b532538676b3b263b372863265326132) = box12112_23_gram257_run32 :=
  run_from_eq row12112Orientation.signs 32 19 0x5386a8b5a265a6b3b8738673b2637263a253b372b53265325386a3b576b38673b2637263b372b832b532538676b38673b2637263b372a38576b3b2637263b37265325386a8b576b3b8738673b563b2637263b372b832b532538676b3b263b372863265326132 box12112_23_gram257_run0_eq (box12112_23_gram257_run32_eq)

private def box12112_23_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram257_run32 0 0 2 8 (-128517674419538) false).map Grid.toRows)
private def box12112_23_gram257_left : Option (Grid 12) := box12112_23_gram257_leftRows.map Grid.ofRows
private theorem box12112_23_gram257_left_eq : splitChild? row12112Orientation.signs box12112_23_gram257_run32 0 0 2 8 (-128517674419538) false = box12112_23_gram257_left := by decide +kernel

private def box12112_23_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram257_run32 0 0 2 8 (-128517674419538) true).map Grid.toRows)
private def box12112_23_gram257_right : Option (Grid 12) := box12112_23_gram257_rightRows.map Grid.ofRows
private theorem box12112_23_gram257_right_eq : splitChild? row12112Orientation.signs box12112_23_gram257_run32 0 0 2 8 (-128517674419538) true = box12112_23_gram257_right := by decide +kernel

private theorem box12112_23_gram258_run : box12112_23_gram257_left.bind (run row12112Orientation.signs 0 0x0) = box12112_23_gram257_left :=
  run_from_zero row12112Orientation.signs 0 box12112_23_gram257_left

private def box12112_23_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram257_left 0 0 2 3 (32510292184609) false).map Grid.toRows)
private def box12112_23_gram258_left : Option (Grid 12) := box12112_23_gram258_leftRows.map Grid.ofRows
private theorem box12112_23_gram258_left_eq : splitChild? row12112Orientation.signs box12112_23_gram257_left 0 0 2 3 (32510292184609) false = box12112_23_gram258_left := by decide +kernel

private def box12112_23_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram257_left 0 0 2 3 (32510292184609) true).map Grid.toRows)
private def box12112_23_gram258_right : Option (Grid 12) := box12112_23_gram258_rightRows.map Grid.ofRows
private theorem box12112_23_gram258_right_eq : splitChild? row12112Orientation.signs box12112_23_gram257_left 0 0 2 3 (32510292184609) true = box12112_23_gram258_right := by decide +kernel

private def box12112_23_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram258_left.bind (run row12112Orientation.signs 7 0x51baa1b8a182b132813251322130))).map Grid.toRows)
private def box12112_23_gram259_run0 : Option (Grid 12) := box12112_23_gram259_run0Rows.map Grid.ofRows
private theorem box12112_23_gram259_run0_eq : (box12112_23_gram258_left.bind (run row12112Orientation.signs 7 0x51baa1b8a182b132813251322130)) = box12112_23_gram259_run0 := by decide +kernel

private theorem box12112_23_gram259_run : box12112_23_gram258_left.bind (run row12112Orientation.signs 7 0x51baa1b8a182b132813251322130) = box12112_23_gram259_run0 :=
  box12112_23_gram259_run0_eq

def box12112_23_gram259 : Tree 12 := .close 7 0x51baa1b8a182b132813251322130
private theorem box12112_23_gram259_checked : box12112_23_gram259.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram258_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram259_run (by decide +kernel)

private def box12112_23_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram258_right.bind (run row12112Orientation.signs 5 0xb1a5a182b13251322130))).map Grid.toRows)
private def box12112_23_gram260_run0 : Option (Grid 12) := box12112_23_gram260_run0Rows.map Grid.ofRows
private theorem box12112_23_gram260_run0_eq : (box12112_23_gram258_right.bind (run row12112Orientation.signs 5 0xb1a5a182b13251322130)) = box12112_23_gram260_run0 := by decide +kernel

private theorem box12112_23_gram260_run : box12112_23_gram258_right.bind (run row12112Orientation.signs 5 0xb1a5a182b13251322130) = box12112_23_gram260_run0 :=
  box12112_23_gram260_run0_eq

def box12112_23_gram260 : Tree 12 := .close 5 0xb1a5a182b13251322130
private theorem box12112_23_gram260_checked : box12112_23_gram260.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram258_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram260_run (by decide +kernel)

def box12112_23_gram258 : Tree 12 := .split 0 0x0 2 3 (32510292184609) box12112_23_gram259 box12112_23_gram260
private theorem box12112_23_gram258_checked : box12112_23_gram258.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram257_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram258_run box12112_23_gram258_left_eq box12112_23_gram258_right_eq box12112_23_gram259_checked box12112_23_gram260_checked

private def box12112_23_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram257_right.bind (run row12112Orientation.signs 14 0x51baa1b8a8b5b1a5b873b56351635382a182b372b8326532b1328132))).map Grid.toRows)
private def box12112_23_gram261_run0 : Option (Grid 12) := box12112_23_gram261_run0Rows.map Grid.ofRows
private theorem box12112_23_gram261_run0_eq : (box12112_23_gram257_right.bind (run row12112Orientation.signs 14 0x51baa1b8a8b5b1a5b873b56351635382a182b372b8326532b1328132)) = box12112_23_gram261_run0 := by decide +kernel

private theorem box12112_23_gram261_run : box12112_23_gram257_right.bind (run row12112Orientation.signs 14 0x51baa1b8a8b5b1a5b873b56351635382a182b372b8326532b1328132) = box12112_23_gram261_run0 :=
  box12112_23_gram261_run0_eq

def box12112_23_gram261 : Tree 12 := .close 14 0x51baa1b8a8b5b1a5b873b56351635382a182b372b8326532b1328132
private theorem box12112_23_gram261_checked : box12112_23_gram261.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram257_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram261_run (by decide +kernel)

def box12112_23_gram257 : Tree 12 := .split 51 0x5386a8b5a265a6b3b8738673b2637263a253b372b53265325386a3b576b38673b2637263b372b832b532538676b38673b2637263b372a38576b3b2637263b37265325386a8b576b3b8738673b563b2637263b372b832b532538676b3b263b372863265326132 2 8 (-128517674419538) box12112_23_gram258 box12112_23_gram261
private theorem box12112_23_gram257_checked : box12112_23_gram257.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram256_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram257_run box12112_23_gram257_left_eq box12112_23_gram257_right_eq box12112_23_gram258_checked box12112_23_gram261_checked

private def box12112_23_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram256_right.bind (run row12112Orientation.signs 32 0x51baa1b8a187a8b5a7b5b1a5b873b563756381635163b372a15275326532b1325132a2b85386a8b576b3b8738673b563b2637263b372b8326532538676b3b26372635163b372863265326132))).map Grid.toRows)
private def box12112_23_gram262_run0 : Option (Grid 12) := box12112_23_gram262_run0Rows.map Grid.ofRows
private theorem box12112_23_gram262_run0_eq : (box12112_23_gram256_right.bind (run row12112Orientation.signs 32 0x51baa1b8a187a8b5a7b5b1a5b873b563756381635163b372a15275326532b1325132a2b85386a8b576b3b8738673b563b2637263b372b8326532538676b3b26372635163b372863265326132)) = box12112_23_gram262_run0 := by decide +kernel

private def box12112_23_gram262_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram262_run0.bind (run row12112Orientation.signs 6 0x51baa1b8a187a8b5a7b5b1a5))).map Grid.toRows)
private def box12112_23_gram262_run32 : Option (Grid 12) := box12112_23_gram262_run32Rows.map Grid.ofRows
private theorem box12112_23_gram262_run32_eq : (box12112_23_gram262_run0.bind (run row12112Orientation.signs 6 0x51baa1b8a187a8b5a7b5b1a5)) = box12112_23_gram262_run32 := by decide +kernel

private theorem box12112_23_gram262_run : box12112_23_gram256_right.bind (run row12112Orientation.signs 38 0x51baa1b8a187a8b5a7b5b1a5b873b563756381635163b372a15275326532b1325132a2b85386a8b576b3b8738673b563b2637263b372b8326532538676b3b26372635163b372863265326132) = box12112_23_gram262_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0x51baa1b8a187a8b5a7b5b1a5b873b563756381635163b372a15275326532b1325132a2b85386a8b576b3b8738673b563b2637263b372b8326532538676b3b26372635163b372863265326132 box12112_23_gram262_run0_eq (box12112_23_gram262_run32_eq)

def box12112_23_gram262 : Tree 12 := .close 38 0x51baa1b8a187a8b5a7b5b1a5b873b563756381635163b372a15275326532b1325132a2b85386a8b576b3b8738673b563b2637263b372b8326532538676b3b26372635163b372863265326132
private theorem box12112_23_gram262_checked : box12112_23_gram262.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram256_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram262_run (by decide +kernel)

def box12112_23_gram256 : Tree 12 := .split 15 0x76b3b263b372b263b3728132b276b1657683816386327283865265322130 3 6 (-16666236474296) box12112_23_gram257 box12112_23_gram262
private theorem box12112_23_gram256_checked : box12112_23_gram256.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram255_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram256_run box12112_23_gram256_left_eq box12112_23_gram256_right_eq box12112_23_gram257_checked box12112_23_gram262_checked

private def box12112_23_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram255_right.bind (run row12112Orientation.signs 3 0x865265322130))).map Grid.toRows)
private def box12112_23_gram263_run0 : Option (Grid 12) := box12112_23_gram263_run0Rows.map Grid.ofRows
private theorem box12112_23_gram263_run0_eq : (box12112_23_gram255_right.bind (run row12112Orientation.signs 3 0x865265322130)) = box12112_23_gram263_run0 := by decide +kernel

private theorem box12112_23_gram263_run : box12112_23_gram255_right.bind (run row12112Orientation.signs 3 0x865265322130) = box12112_23_gram263_run0 :=
  box12112_23_gram263_run0_eq

private def box12112_23_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram263_run0 0 0 3 6 (-16666236474296) false).map Grid.toRows)
private def box12112_23_gram263_left : Option (Grid 12) := box12112_23_gram263_leftRows.map Grid.ofRows
private theorem box12112_23_gram263_left_eq : splitChild? row12112Orientation.signs box12112_23_gram263_run0 0 0 3 6 (-16666236474296) false = box12112_23_gram263_left := by decide +kernel

private def box12112_23_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram263_run0 0 0 3 6 (-16666236474296) true).map Grid.toRows)
private def box12112_23_gram263_right : Option (Grid 12) := box12112_23_gram263_rightRows.map Grid.ofRows
private theorem box12112_23_gram263_right_eq : splitChild? row12112Orientation.signs box12112_23_gram263_run0 0 0 3 6 (-16666236474296) true = box12112_23_gram263_right := by decide +kernel

private def box12112_23_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram263_left.bind (run row12112Orientation.signs 29 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b276b1657683728372638163863265326032))).map Grid.toRows)
private def box12112_23_gram264_run0 : Option (Grid 12) := box12112_23_gram264_run0Rows.map Grid.ofRows
private theorem box12112_23_gram264_run0_eq : (box12112_23_gram263_left.bind (run row12112Orientation.signs 29 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b276b1657683728372638163863265326032)) = box12112_23_gram264_run0 := by decide +kernel

private theorem box12112_23_gram264_run : box12112_23_gram263_left.bind (run row12112Orientation.signs 29 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b276b1657683728372638163863265326032) = box12112_23_gram264_run0 :=
  box12112_23_gram264_run0_eq

private def box12112_23_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram264_run0 0 0 2 8 (-128517674419538) false).map Grid.toRows)
private def box12112_23_gram264_left : Option (Grid 12) := box12112_23_gram264_leftRows.map Grid.ofRows
private theorem box12112_23_gram264_left_eq : splitChild? row12112Orientation.signs box12112_23_gram264_run0 0 0 2 8 (-128517674419538) false = box12112_23_gram264_left := by decide +kernel

private def box12112_23_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram264_run0 0 0 2 8 (-128517674419538) true).map Grid.toRows)
private def box12112_23_gram264_right : Option (Grid 12) := box12112_23_gram264_rightRows.map Grid.ofRows
private theorem box12112_23_gram264_right_eq : splitChild? row12112Orientation.signs box12112_23_gram264_run0 0 0 2 8 (-128517674419538) true = box12112_23_gram264_right := by decide +kernel

private def box12112_23_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram264_left.bind (run row12112Orientation.signs 5 0xb263b372928672838632))).map Grid.toRows)
private def box12112_23_gram265_run0 : Option (Grid 12) := box12112_23_gram265_run0Rows.map Grid.ofRows
private theorem box12112_23_gram265_run0_eq : (box12112_23_gram264_left.bind (run row12112Orientation.signs 5 0xb263b372928672838632)) = box12112_23_gram265_run0 := by decide +kernel

private theorem box12112_23_gram265_run : box12112_23_gram264_left.bind (run row12112Orientation.signs 5 0xb263b372928672838632) = box12112_23_gram265_run0 :=
  box12112_23_gram265_run0_eq

private def box12112_23_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram265_run0 0 0 2 3 (45447229548904) false).map Grid.toRows)
private def box12112_23_gram265_left : Option (Grid 12) := box12112_23_gram265_leftRows.map Grid.ofRows
private theorem box12112_23_gram265_left_eq : splitChild? row12112Orientation.signs box12112_23_gram265_run0 0 0 2 3 (45447229548904) false = box12112_23_gram265_left := by decide +kernel

private def box12112_23_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram265_run0 0 0 2 3 (45447229548904) true).map Grid.toRows)
private def box12112_23_gram265_right : Option (Grid 12) := box12112_23_gram265_rightRows.map Grid.ofRows
private theorem box12112_23_gram265_right_eq : splitChild? row12112Orientation.signs box12112_23_gram265_run0 0 0 2 3 (45447229548904) true = box12112_23_gram265_right := by decide +kernel

private def box12112_23_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram265_left.bind (run row12112Orientation.signs 12 0xb1a5a194b563538291825182b3726532b132813251322130))).map Grid.toRows)
private def box12112_23_gram266_run0 : Option (Grid 12) := box12112_23_gram266_run0Rows.map Grid.ofRows
private theorem box12112_23_gram266_run0_eq : (box12112_23_gram265_left.bind (run row12112Orientation.signs 12 0xb1a5a194b563538291825182b3726532b132813251322130)) = box12112_23_gram266_run0 := by decide +kernel

private theorem box12112_23_gram266_run : box12112_23_gram265_left.bind (run row12112Orientation.signs 12 0xb1a5a194b563538291825182b3726532b132813251322130) = box12112_23_gram266_run0 :=
  box12112_23_gram266_run0_eq

def box12112_23_gram266 : Tree 12 := .close 12 0xb1a5a194b563538291825182b3726532b132813251322130
private theorem box12112_23_gram266_checked : box12112_23_gram266.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram265_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram266_run (by decide +kernel)

private def box12112_23_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram265_right.bind (run row12112Orientation.signs 12 0xb1a5a194b563538291825182b3726532b132813251322130))).map Grid.toRows)
private def box12112_23_gram267_run0 : Option (Grid 12) := box12112_23_gram267_run0Rows.map Grid.ofRows
private theorem box12112_23_gram267_run0_eq : (box12112_23_gram265_right.bind (run row12112Orientation.signs 12 0xb1a5a194b563538291825182b3726532b132813251322130)) = box12112_23_gram267_run0 := by decide +kernel

private theorem box12112_23_gram267_run : box12112_23_gram265_right.bind (run row12112Orientation.signs 12 0xb1a5a194b563538291825182b3726532b132813251322130) = box12112_23_gram267_run0 :=
  box12112_23_gram267_run0_eq

def box12112_23_gram267 : Tree 12 := .close 12 0xb1a5a194b563538291825182b3726532b132813251322130
private theorem box12112_23_gram267_checked : box12112_23_gram267.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram265_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram267_run (by decide +kernel)

def box12112_23_gram265 : Tree 12 := .split 5 0xb263b372928672838632 2 3 (45447229548904) box12112_23_gram266 box12112_23_gram267
private theorem box12112_23_gram265_checked : box12112_23_gram265.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram264_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram265_run box12112_23_gram265_left_eq box12112_23_gram265_right_eq box12112_23_gram266_checked box12112_23_gram267_checked

private def box12112_23_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram264_right.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a251a15051baa0b8a8b5b1a5b873b563b263a182b372b832b132b032a251a150a0b8a8b5a285b873b863b563b263b063b372a05265325132b0325032a8b57283b873b563b2638063506365825382b372b83286328132))).map Grid.toRows)
private def box12112_23_gram268_run0 : Option (Grid 12) := box12112_23_gram268_run0Rows.map Grid.ofRows
private theorem box12112_23_gram268_run0_eq : (box12112_23_gram264_right.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a251a15051baa0b8a8b5b1a5b873b563b263a182b372b832b132b032a251a150a0b8a8b5a285b873b863b563b263b063b372a05265325132b0325032a8b57283b873b563b2638063506365825382b372b83286328132)) = box12112_23_gram268_run0 := by decide +kernel

private def box12112_23_gram268_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram268_run0.bind (run row12112Orientation.signs 14 0xb1a2a152a2b1a251a15051baa0b8a8b5b1a5b873b563b263a182b372))).map Grid.toRows)
private def box12112_23_gram268_run32 : Option (Grid 12) := box12112_23_gram268_run32Rows.map Grid.ofRows
private theorem box12112_23_gram268_run32_eq : (box12112_23_gram268_run0.bind (run row12112Orientation.signs 14 0xb1a2a152a2b1a251a15051baa0b8a8b5b1a5b873b563b263a182b372)) = box12112_23_gram268_run32 := by decide +kernel

private theorem box12112_23_gram268_run : box12112_23_gram264_right.bind (run row12112Orientation.signs 46 0xb1a2a152a2b1a251a15051baa0b8a8b5b1a5b873b563b263a182b372b832b132b032a251a150a0b8a8b5a285b873b863b563b263b063b372a05265325132b0325032a8b57283b873b563b2638063506365825382b372b83286328132) = box12112_23_gram268_run32 :=
  run_from_eq row12112Orientation.signs 32 14 0xb1a2a152a2b1a251a15051baa0b8a8b5b1a5b873b563b263a182b372b832b132b032a251a150a0b8a8b5a285b873b863b563b263b063b372a05265325132b0325032a8b57283b873b563b2638063506365825382b372b83286328132 box12112_23_gram268_run0_eq (box12112_23_gram268_run32_eq)

def box12112_23_gram268 : Tree 12 := .close 46 0xb1a2a152a2b1a251a15051baa0b8a8b5b1a5b873b563b263a182b372b832b132b032a251a150a0b8a8b5a285b873b863b563b263b063b372a05265325132b0325032a8b57283b873b563b2638063506365825382b372b83286328132
private theorem box12112_23_gram268_checked : box12112_23_gram268.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram264_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram268_run (by decide +kernel)

def box12112_23_gram264 : Tree 12 := .split 29 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b276b1657683728372638163863265326032 2 8 (-128517674419538) box12112_23_gram265 box12112_23_gram268
private theorem box12112_23_gram264_checked : box12112_23_gram264.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram263_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram264_run box12112_23_gram264_left_eq box12112_23_gram264_right_eq box12112_23_gram265_checked box12112_23_gram268_checked

private def box12112_23_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram263_right.bind (run row12112Orientation.signs 27 0xa8b5b873b563b263b372b832b263b372b263b372b263b372b263b372b2767683728372638163a0528632b16576835062865265326032))).map Grid.toRows)
private def box12112_23_gram269_run0 : Option (Grid 12) := box12112_23_gram269_run0Rows.map Grid.ofRows
private theorem box12112_23_gram269_run0_eq : (box12112_23_gram263_right.bind (run row12112Orientation.signs 27 0xa8b5b873b563b263b372b832b263b372b263b372b263b372b263b372b2767683728372638163a0528632b16576835062865265326032)) = box12112_23_gram269_run0 := by decide +kernel

private theorem box12112_23_gram269_run : box12112_23_gram263_right.bind (run row12112Orientation.signs 27 0xa8b5b873b563b263b372b832b263b372b263b372b263b372b263b372b2767683728372638163a0528632b16576835062865265326032) = box12112_23_gram269_run0 :=
  box12112_23_gram269_run0_eq

private def box12112_23_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram269_run0 0 0 2 8 (-128517674419538) false).map Grid.toRows)
private def box12112_23_gram269_left : Option (Grid 12) := box12112_23_gram269_leftRows.map Grid.ofRows
private theorem box12112_23_gram269_left_eq : splitChild? row12112Orientation.signs box12112_23_gram269_run0 0 0 2 8 (-128517674419538) false = box12112_23_gram269_left := by decide +kernel

private def box12112_23_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram269_run0 0 0 2 8 (-128517674419538) true).map Grid.toRows)
private def box12112_23_gram269_right : Option (Grid 12) := box12112_23_gram269_rightRows.map Grid.ofRows
private theorem box12112_23_gram269_right_eq : splitChild? row12112Orientation.signs box12112_23_gram269_run0 0 0 2 8 (-128517674419538) true = box12112_23_gram269_right := by decide +kernel

private def box12112_23_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram269_left.bind (run row12112Orientation.signs 5 0xb372b263b37272835382))).map Grid.toRows)
private def box12112_23_gram270_run0 : Option (Grid 12) := box12112_23_gram270_run0Rows.map Grid.ofRows
private theorem box12112_23_gram270_run0_eq : (box12112_23_gram269_left.bind (run row12112Orientation.signs 5 0xb372b263b37272835382)) = box12112_23_gram270_run0 := by decide +kernel

private theorem box12112_23_gram270_run : box12112_23_gram269_left.bind (run row12112Orientation.signs 5 0xb372b263b37272835382) = box12112_23_gram270_run0 :=
  box12112_23_gram270_run0_eq

private def box12112_23_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram270_run0 0 0 2 3 (45447229548904) false).map Grid.toRows)
private def box12112_23_gram270_left : Option (Grid 12) := box12112_23_gram270_leftRows.map Grid.ofRows
private theorem box12112_23_gram270_left_eq : splitChild? row12112Orientation.signs box12112_23_gram270_run0 0 0 2 3 (45447229548904) false = box12112_23_gram270_left := by decide +kernel

private def box12112_23_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram270_run0 0 0 2 3 (45447229548904) true).map Grid.toRows)
private def box12112_23_gram270_right : Option (Grid 12) := box12112_23_gram270_rightRows.map Grid.ofRows
private theorem box12112_23_gram270_right_eq : splitChild? row12112Orientation.signs box12112_23_gram270_run0 0 0 2 3 (45447229548904) true = box12112_23_gram270_right := by decide +kernel

private def box12112_23_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram270_left.bind (run row12112Orientation.signs 14 0xb1a5a1949183b56353825182b37293626532b1328132513292712130))).map Grid.toRows)
private def box12112_23_gram271_run0 : Option (Grid 12) := box12112_23_gram271_run0Rows.map Grid.ofRows
private theorem box12112_23_gram271_run0_eq : (box12112_23_gram270_left.bind (run row12112Orientation.signs 14 0xb1a5a1949183b56353825182b37293626532b1328132513292712130)) = box12112_23_gram271_run0 := by decide +kernel

private theorem box12112_23_gram271_run : box12112_23_gram270_left.bind (run row12112Orientation.signs 14 0xb1a5a1949183b56353825182b37293626532b1328132513292712130) = box12112_23_gram271_run0 :=
  box12112_23_gram271_run0_eq

def box12112_23_gram271 : Tree 12 := .close 14 0xb1a5a1949183b56353825182b37293626532b1328132513292712130
private theorem box12112_23_gram271_checked : box12112_23_gram271.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram270_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram271_run (by decide +kernel)

private def box12112_23_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram270_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130))).map Grid.toRows)
private def box12112_23_gram272_run0 : Option (Grid 12) := box12112_23_gram272_run0Rows.map Grid.ofRows
private theorem box12112_23_gram272_run0_eq : (box12112_23_gram270_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130)) = box12112_23_gram272_run0 := by decide +kernel

private theorem box12112_23_gram272_run : box12112_23_gram270_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130) = box12112_23_gram272_run0 :=
  box12112_23_gram272_run0_eq

def box12112_23_gram272 : Tree 12 := .close 9 0xb1a5a19491839362b1328132513292712130
private theorem box12112_23_gram272_checked : box12112_23_gram272.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram270_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram272_run (by decide +kernel)

def box12112_23_gram270 : Tree 12 := .split 5 0xb372b263b37272835382 2 3 (45447229548904) box12112_23_gram271 box12112_23_gram272
private theorem box12112_23_gram270_checked : box12112_23_gram270.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram269_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram270_run box12112_23_gram270_left_eq box12112_23_gram270_right_eq box12112_23_gram271_checked box12112_23_gram272_checked

private def box12112_23_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram269_right.bind (run row12112Orientation.signs 32 0xb1a2a152b132a2b1a251a15051baa0b8a8b5b1a5b873b863b563b263b063a182b3726532b1325132b387a8b5a2857283b873b5638063506365825382b372b83286328132))).map Grid.toRows)
private def box12112_23_gram273_run0 : Option (Grid 12) := box12112_23_gram273_run0Rows.map Grid.ofRows
private theorem box12112_23_gram273_run0_eq : (box12112_23_gram269_right.bind (run row12112Orientation.signs 32 0xb1a2a152b132a2b1a251a15051baa0b8a8b5b1a5b873b863b563b263b063a182b3726532b1325132b387a8b5a2857283b873b5638063506365825382b372b83286328132)) = box12112_23_gram273_run0 := by decide +kernel

private def box12112_23_gram273_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram273_run0.bind (run row12112Orientation.signs 2 0xb1a2a152))).map Grid.toRows)
private def box12112_23_gram273_run32 : Option (Grid 12) := box12112_23_gram273_run32Rows.map Grid.ofRows
private theorem box12112_23_gram273_run32_eq : (box12112_23_gram273_run0.bind (run row12112Orientation.signs 2 0xb1a2a152)) = box12112_23_gram273_run32 := by decide +kernel

private theorem box12112_23_gram273_run : box12112_23_gram269_right.bind (run row12112Orientation.signs 34 0xb1a2a152b132a2b1a251a15051baa0b8a8b5b1a5b873b863b563b263b063a182b3726532b1325132b387a8b5a2857283b873b5638063506365825382b372b83286328132) = box12112_23_gram273_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0xb1a2a152b132a2b1a251a15051baa0b8a8b5b1a5b873b863b563b263b063a182b3726532b1325132b387a8b5a2857283b873b5638063506365825382b372b83286328132 box12112_23_gram273_run0_eq (box12112_23_gram273_run32_eq)

def box12112_23_gram273 : Tree 12 := .close 34 0xb1a2a152b132a2b1a251a15051baa0b8a8b5b1a5b873b863b563b263b063a182b3726532b1325132b387a8b5a2857283b873b5638063506365825382b372b83286328132
private theorem box12112_23_gram273_checked : box12112_23_gram273.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram269_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram273_run (by decide +kernel)

def box12112_23_gram269 : Tree 12 := .split 27 0xa8b5b873b563b263b372b832b263b372b263b372b263b372b263b372b2767683728372638163a0528632b16576835062865265326032 2 8 (-128517674419538) box12112_23_gram270 box12112_23_gram273
private theorem box12112_23_gram269_checked : box12112_23_gram269.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram263_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram269_run box12112_23_gram269_left_eq box12112_23_gram269_right_eq box12112_23_gram270_checked box12112_23_gram273_checked

def box12112_23_gram263 : Tree 12 := .split 3 0x865265322130 3 6 (-16666236474296) box12112_23_gram264 box12112_23_gram269
private theorem box12112_23_gram263_checked : box12112_23_gram263.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram255_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram263_run box12112_23_gram263_left_eq box12112_23_gram263_right_eq box12112_23_gram264_checked box12112_23_gram269_checked

def box12112_23_gram255 : Tree 12 := .split 0 0x0 2 3 (38978760866757) box12112_23_gram256 box12112_23_gram263
theorem box12112_23_gram255_checked : box12112_23_gram255.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram221_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram255_run box12112_23_gram255_left_eq box12112_23_gram255_right_eq box12112_23_gram256_checked box12112_23_gram263_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
