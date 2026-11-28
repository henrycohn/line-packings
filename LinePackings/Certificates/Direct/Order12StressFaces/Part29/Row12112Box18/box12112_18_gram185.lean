module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box18.Bounds

/-! # Gram checks for row 12112 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_18_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram184_left.bind (run row12112Orientation.signs 5 0x72635163516265326132))).map Grid.toRows)
private def box12112_18_gram185_run0 : Option (Grid 12) := box12112_18_gram185_run0Rows.map Grid.ofRows
private theorem box12112_18_gram185_run0_eq : (box12112_18_gram184_left.bind (run row12112Orientation.signs 5 0x72635163516265326132)) = box12112_18_gram185_run0 := by decide +kernel

private theorem box12112_18_gram185_run : box12112_18_gram184_left.bind (run row12112Orientation.signs 5 0x72635163516265326132) = box12112_18_gram185_run0 :=
  box12112_18_gram185_run0_eq

private def box12112_18_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram185_run0 0 0 2 8 (-138304980232202) false).map Grid.toRows)
private def box12112_18_gram185_left : Option (Grid 12) := box12112_18_gram185_leftRows.map Grid.ofRows
private theorem box12112_18_gram185_left_eq : splitChild? row12112Orientation.signs box12112_18_gram185_run0 0 0 2 8 (-138304980232202) false = box12112_18_gram185_left := by decide +kernel

private def box12112_18_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram185_run0 0 0 2 8 (-138304980232202) true).map Grid.toRows)
private def box12112_18_gram185_right : Option (Grid 12) := box12112_18_gram185_rightRows.map Grid.ofRows
private theorem box12112_18_gram185_right_eq : splitChild? row12112Orientation.signs box12112_18_gram185_run0 0 0 2 8 (-138304980232202) true = box12112_18_gram185_right := by decide +kernel

private theorem box12112_18_gram186_run : box12112_18_gram185_left.bind (run row12112Orientation.signs 0 0x0) = box12112_18_gram185_left :=
  run_from_zero row12112Orientation.signs 0 box12112_18_gram185_left

private def box12112_18_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram185_left 0 0 2 3 (36930289253690) false).map Grid.toRows)
private def box12112_18_gram186_left : Option (Grid 12) := box12112_18_gram186_leftRows.map Grid.ofRows
private theorem box12112_18_gram186_left_eq : splitChild? row12112Orientation.signs box12112_18_gram185_left 0 0 2 3 (36930289253690) false = box12112_18_gram186_left := by decide +kernel

private def box12112_18_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram185_left 0 0 2 3 (36930289253690) true).map Grid.toRows)
private def box12112_18_gram186_right : Option (Grid 12) := box12112_18_gram186_rightRows.map Grid.ofRows
private theorem box12112_18_gram186_right_eq : splitChild? row12112Orientation.signs box12112_18_gram185_left 0 0 2 3 (36930289253690) true = box12112_18_gram186_right := by decide +kernel

private def box12112_18_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram186_left.bind (run row12112Orientation.signs 7 0x4210768372838652863265322130))).map Grid.toRows)
private def box12112_18_gram187_run0 : Option (Grid 12) := box12112_18_gram187_run0Rows.map Grid.ofRows
private theorem box12112_18_gram187_run0_eq : (box12112_18_gram186_left.bind (run row12112Orientation.signs 7 0x4210768372838652863265322130)) = box12112_18_gram187_run0 := by decide +kernel

private theorem box12112_18_gram187_run : box12112_18_gram186_left.bind (run row12112Orientation.signs 7 0x4210768372838652863265322130) = box12112_18_gram187_run0 :=
  box12112_18_gram187_run0_eq

private def box12112_18_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram187_run0 0 0 3 6 (-18970789882913) false).map Grid.toRows)
private def box12112_18_gram187_left : Option (Grid 12) := box12112_18_gram187_leftRows.map Grid.ofRows
private theorem box12112_18_gram187_left_eq : splitChild? row12112Orientation.signs box12112_18_gram187_run0 0 0 3 6 (-18970789882913) false = box12112_18_gram187_left := by decide +kernel

private def box12112_18_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram187_run0 0 0 3 6 (-18970789882913) true).map Grid.toRows)
private def box12112_18_gram187_right : Option (Grid 12) := box12112_18_gram187_rightRows.map Grid.ofRows
private theorem box12112_18_gram187_right_eq : splitChild? row12112Orientation.signs box12112_18_gram187_run0 0 0 3 6 (-18970789882913) true = box12112_18_gram187_right := by decide +kernel

private def box12112_18_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram187_left.bind (run row12112Orientation.signs 2 0x75637632))).map Grid.toRows)
private def box12112_18_gram188_run0 : Option (Grid 12) := box12112_18_gram188_run0Rows.map Grid.ofRows
private theorem box12112_18_gram188_run0_eq : (box12112_18_gram187_left.bind (run row12112Orientation.signs 2 0x75637632)) = box12112_18_gram188_run0 := by decide +kernel

private theorem box12112_18_gram188_run : box12112_18_gram187_left.bind (run row12112Orientation.signs 2 0x75637632) = box12112_18_gram188_run0 :=
  box12112_18_gram188_run0_eq

private def box12112_18_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram188_run0 0 0 2 8 (-149803737569231) false).map Grid.toRows)
private def box12112_18_gram188_left : Option (Grid 12) := box12112_18_gram188_leftRows.map Grid.ofRows
private theorem box12112_18_gram188_left_eq : splitChild? row12112Orientation.signs box12112_18_gram188_run0 0 0 2 8 (-149803737569231) false = box12112_18_gram188_left := by decide +kernel

private def box12112_18_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram188_run0 0 0 2 8 (-149803737569231) true).map Grid.toRows)
private def box12112_18_gram188_right : Option (Grid 12) := box12112_18_gram188_rightRows.map Grid.ofRows
private theorem box12112_18_gram188_right_eq : splitChild? row12112Orientation.signs box12112_18_gram188_run0 0 0 2 8 (-149803737569231) true = box12112_18_gram188_right := by decide +kernel

private def box12112_18_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram188_left.bind (run row12112Orientation.signs 5 0x72857532728575327285))).map Grid.toRows)
private def box12112_18_gram189_run0 : Option (Grid 12) := box12112_18_gram189_run0Rows.map Grid.ofRows
private theorem box12112_18_gram189_run0_eq : (box12112_18_gram188_left.bind (run row12112Orientation.signs 5 0x72857532728575327285)) = box12112_18_gram189_run0 := by decide +kernel

private theorem box12112_18_gram189_run : box12112_18_gram188_left.bind (run row12112Orientation.signs 5 0x72857532728575327285) = box12112_18_gram189_run0 :=
  box12112_18_gram189_run0_eq

private def box12112_18_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram189_run0 0 0 2 3 (30123848057802) false).map Grid.toRows)
private def box12112_18_gram189_left : Option (Grid 12) := box12112_18_gram189_leftRows.map Grid.ofRows
private theorem box12112_18_gram189_left_eq : splitChild? row12112Orientation.signs box12112_18_gram189_run0 0 0 2 3 (30123848057802) false = box12112_18_gram189_left := by decide +kernel

private def box12112_18_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram189_run0 0 0 2 3 (30123848057802) true).map Grid.toRows)
private def box12112_18_gram189_right : Option (Grid 12) := box12112_18_gram189_rightRows.map Grid.ofRows
private theorem box12112_18_gram189_right_eq : splitChild? row12112Orientation.signs box12112_18_gram189_run0 0 0 2 3 (30123848057802) true = box12112_18_gram189_right := by decide +kernel

private def box12112_18_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram189_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5a154b83254ba51bab1a5b372b532b432b132425154bab563b263b372a194b263b37291727132513242109286b276b165768372838163516353828632653261322130))).map Grid.toRows)
private def box12112_18_gram190_run0 : Option (Grid 12) := box12112_18_gram190_run0Rows.map Grid.ofRows
private theorem box12112_18_gram190_run0_eq : (box12112_18_gram189_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5a154b83254ba51bab1a5b372b532b432b132425154bab563b263b372a194b263b37291727132513242109286b276b165768372838163516353828632653261322130)) = box12112_18_gram190_run0 := by decide +kernel

private def box12112_18_gram190_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram190_run0.bind (run row12112Orientation.signs 5 0x51baa1b8a8b5b1a5a154))).map Grid.toRows)
private def box12112_18_gram190_run32 : Option (Grid 12) := box12112_18_gram190_run32Rows.map Grid.ofRows
private theorem box12112_18_gram190_run32_eq : (box12112_18_gram190_run0.bind (run row12112Orientation.signs 5 0x51baa1b8a8b5b1a5a154)) = box12112_18_gram190_run32 := by decide +kernel

private theorem box12112_18_gram190_run : box12112_18_gram189_left.bind (run row12112Orientation.signs 37 0x51baa1b8a8b5b1a5a154b83254ba51bab1a5b372b532b432b132425154bab563b263b372a194b263b37291727132513242109286b276b165768372838163516353828632653261322130) = box12112_18_gram190_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0x51baa1b8a8b5b1a5a154b83254ba51bab1a5b372b532b432b132425154bab563b263b372a194b263b37291727132513242109286b276b165768372838163516353828632653261322130 box12112_18_gram190_run0_eq (box12112_18_gram190_run32_eq)

def box12112_18_gram190 : Tree 12 := .close 37 0x51baa1b8a8b5b1a5a154b83254ba51bab1a5b372b532b432b132425154bab563b263b372a194b263b37291727132513242109286b276b165768372838163516353828632653261322130
private theorem box12112_18_gram190_checked : box12112_18_gram190.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram189_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram190_run (by decide +kernel)

private def box12112_18_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram189_right.bind (run row12112Orientation.signs 32 0x619464818490849140819071403143986197918393629062763271327032849192718196928672857283918393628652815286327532653281327132613251328032603292712130))).map Grid.toRows)
private def box12112_18_gram191_run0 : Option (Grid 12) := box12112_18_gram191_run0Rows.map Grid.ofRows
private theorem box12112_18_gram191_run0_eq : (box12112_18_gram189_right.bind (run row12112Orientation.signs 32 0x619464818490849140819071403143986197918393629062763271327032849192718196928672857283918393628652815286327532653281327132613251328032603292712130)) = box12112_18_gram191_run0 := by decide +kernel

private def box12112_18_gram191_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram191_run0.bind (run row12112Orientation.signs 4 0x6194648184908491))).map Grid.toRows)
private def box12112_18_gram191_run32 : Option (Grid 12) := box12112_18_gram191_run32Rows.map Grid.ofRows
private theorem box12112_18_gram191_run32_eq : (box12112_18_gram191_run0.bind (run row12112Orientation.signs 4 0x6194648184908491)) = box12112_18_gram191_run32 := by decide +kernel

private theorem box12112_18_gram191_run : box12112_18_gram189_right.bind (run row12112Orientation.signs 36 0x619464818490849140819071403143986197918393629062763271327032849192718196928672857283918393628652815286327532653281327132613251328032603292712130) = box12112_18_gram191_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x619464818490849140819071403143986197918393629062763271327032849192718196928672857283918393628652815286327532653281327132613251328032603292712130 box12112_18_gram191_run0_eq (box12112_18_gram191_run32_eq)

def box12112_18_gram191 : Tree 12 := .close 36 0x619464818490849140819071403143986197918393629062763271327032849192718196928672857283918393628652815286327532653281327132613251328032603292712130
private theorem box12112_18_gram191_checked : box12112_18_gram191.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram189_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram191_run (by decide +kernel)

def box12112_18_gram189 : Tree 12 := .split 5 0x72857532728575327285 2 3 (30123848057802) box12112_18_gram190 box12112_18_gram191
private theorem box12112_18_gram189_checked : box12112_18_gram189.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram188_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram189_run box12112_18_gram189_left_eq box12112_18_gram189_right_eq box12112_18_gram190_checked box12112_18_gram191_checked

private def box12112_18_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram188_right.bind (run row12112Orientation.signs 18 0xb263a8b5a285b873b372b832b532b263b372b263b372b276b16576837283816353828632))).map Grid.toRows)
private def box12112_18_gram192_run0 : Option (Grid 12) := box12112_18_gram192_run0Rows.map Grid.ofRows
private theorem box12112_18_gram192_run0_eq : (box12112_18_gram188_right.bind (run row12112Orientation.signs 18 0xb263a8b5a285b873b372b832b532b263b372b263b372b276b16576837283816353828632)) = box12112_18_gram192_run0 := by decide +kernel

private theorem box12112_18_gram192_run : box12112_18_gram188_right.bind (run row12112Orientation.signs 18 0xb263a8b5a285b873b372b832b532b263b372b263b372b276b16576837283816353828632) = box12112_18_gram192_run0 :=
  box12112_18_gram192_run0_eq

private def box12112_18_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram192_run0 0 0 2 3 (30123848057802) false).map Grid.toRows)
private def box12112_18_gram192_left : Option (Grid 12) := box12112_18_gram192_leftRows.map Grid.ofRows
private theorem box12112_18_gram192_left_eq : splitChild? row12112Orientation.signs box12112_18_gram192_run0 0 0 2 3 (30123848057802) false = box12112_18_gram192_left := by decide +kernel

private def box12112_18_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram192_run0 0 0 2 3 (30123848057802) true).map Grid.toRows)
private def box12112_18_gram192_right : Option (Grid 12) := box12112_18_gram192_rightRows.map Grid.ofRows
private theorem box12112_18_gram192_right_eq : splitChild? row12112Orientation.signs box12112_18_gram192_run0 0 0 2 3 (30123848057802) true = box12112_18_gram192_right := by decide +kernel

private def box12112_18_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram192_left.bind (run row12112Orientation.signs 16 0x51baa1b8a8b5b1a5b873b56351635382a182b372b8326532b132813261322130))).map Grid.toRows)
private def box12112_18_gram193_run0 : Option (Grid 12) := box12112_18_gram193_run0Rows.map Grid.ofRows
private theorem box12112_18_gram193_run0_eq : (box12112_18_gram192_left.bind (run row12112Orientation.signs 16 0x51baa1b8a8b5b1a5b873b56351635382a182b372b8326532b132813261322130)) = box12112_18_gram193_run0 := by decide +kernel

private theorem box12112_18_gram193_run : box12112_18_gram192_left.bind (run row12112Orientation.signs 16 0x51baa1b8a8b5b1a5b873b56351635382a182b372b8326532b132813261322130) = box12112_18_gram193_run0 :=
  box12112_18_gram193_run0_eq

def box12112_18_gram193 : Tree 12 := .close 16 0x51baa1b8a8b5b1a5b873b56351635382a182b372b8326532b132813261322130
private theorem box12112_18_gram193_checked : box12112_18_gram193.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram192_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram193_run (by decide +kernel)

private def box12112_18_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram192_right.bind (run row12112Orientation.signs 7 0xb1a5a182b532b132813251322130))).map Grid.toRows)
private def box12112_18_gram194_run0 : Option (Grid 12) := box12112_18_gram194_run0Rows.map Grid.ofRows
private theorem box12112_18_gram194_run0_eq : (box12112_18_gram192_right.bind (run row12112Orientation.signs 7 0xb1a5a182b532b132813251322130)) = box12112_18_gram194_run0 := by decide +kernel

private theorem box12112_18_gram194_run : box12112_18_gram192_right.bind (run row12112Orientation.signs 7 0xb1a5a182b532b132813251322130) = box12112_18_gram194_run0 :=
  box12112_18_gram194_run0_eq

def box12112_18_gram194 : Tree 12 := .close 7 0xb1a5a182b532b132813251322130
private theorem box12112_18_gram194_checked : box12112_18_gram194.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram192_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram194_run (by decide +kernel)

def box12112_18_gram192 : Tree 12 := .split 18 0xb263a8b5a285b873b372b832b532b263b372b263b372b276b16576837283816353828632 2 3 (30123848057802) box12112_18_gram193 box12112_18_gram194
private theorem box12112_18_gram192_checked : box12112_18_gram192.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram188_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram192_run box12112_18_gram192_left_eq box12112_18_gram192_right_eq box12112_18_gram193_checked box12112_18_gram194_checked

def box12112_18_gram188 : Tree 12 := .split 2 0x75637632 2 8 (-149803737569231) box12112_18_gram189 box12112_18_gram192
private theorem box12112_18_gram188_checked : box12112_18_gram188.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram187_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram188_run box12112_18_gram188_left_eq box12112_18_gram188_right_eq box12112_18_gram189_checked box12112_18_gram192_checked

private def box12112_18_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram187_right.bind (run row12112Orientation.signs 4 0x7563865265326132))).map Grid.toRows)
private def box12112_18_gram195_run0 : Option (Grid 12) := box12112_18_gram195_run0Rows.map Grid.ofRows
private theorem box12112_18_gram195_run0_eq : (box12112_18_gram187_right.bind (run row12112Orientation.signs 4 0x7563865265326132)) = box12112_18_gram195_run0 := by decide +kernel

private theorem box12112_18_gram195_run : box12112_18_gram187_right.bind (run row12112Orientation.signs 4 0x7563865265326132) = box12112_18_gram195_run0 :=
  box12112_18_gram195_run0_eq

private def box12112_18_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram195_run0 0 0 2 8 (-149803737569231) false).map Grid.toRows)
private def box12112_18_gram195_left : Option (Grid 12) := box12112_18_gram195_leftRows.map Grid.ofRows
private theorem box12112_18_gram195_left_eq : splitChild? row12112Orientation.signs box12112_18_gram195_run0 0 0 2 8 (-149803737569231) false = box12112_18_gram195_left := by decide +kernel

private def box12112_18_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram195_run0 0 0 2 8 (-149803737569231) true).map Grid.toRows)
private def box12112_18_gram195_right : Option (Grid 12) := box12112_18_gram195_rightRows.map Grid.ofRows
private theorem box12112_18_gram195_right_eq : splitChild? row12112Orientation.signs box12112_18_gram195_run0 0 0 2 8 (-149803737569231) true = box12112_18_gram195_right := by decide +kernel

private def box12112_18_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram195_left.bind (run row12112Orientation.signs 3 0x728575327283))).map Grid.toRows)
private def box12112_18_gram196_run0 : Option (Grid 12) := box12112_18_gram196_run0Rows.map Grid.ofRows
private theorem box12112_18_gram196_run0_eq : (box12112_18_gram195_left.bind (run row12112Orientation.signs 3 0x728575327283)) = box12112_18_gram196_run0 := by decide +kernel

private theorem box12112_18_gram196_run : box12112_18_gram195_left.bind (run row12112Orientation.signs 3 0x728575327283) = box12112_18_gram196_run0 :=
  box12112_18_gram196_run0_eq

private def box12112_18_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram196_run0 0 0 2 3 (30123848057802) false).map Grid.toRows)
private def box12112_18_gram196_left : Option (Grid 12) := box12112_18_gram196_leftRows.map Grid.ofRows
private theorem box12112_18_gram196_left_eq : splitChild? row12112Orientation.signs box12112_18_gram196_run0 0 0 2 3 (30123848057802) false = box12112_18_gram196_left := by decide +kernel

private def box12112_18_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram196_run0 0 0 2 3 (30123848057802) true).map Grid.toRows)
private def box12112_18_gram196_right : Option (Grid 12) := box12112_18_gram196_rightRows.map Grid.ofRows
private theorem box12112_18_gram196_right_eq : splitChild? row12112Orientation.signs box12112_18_gram196_run0 0 0 2 3 (30123848057802) true = box12112_18_gram196_right := by decide +kernel

private def box12112_18_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram196_left.bind (run row12112Orientation.signs 32 0xb194b983b972b832b432b13242314310b26343b2b3724251405154bab563b263b163b3729362b2635163b372917242109286b2767683728386326532513250322130))).map Grid.toRows)
private def box12112_18_gram197_run0 : Option (Grid 12) := box12112_18_gram197_run0Rows.map Grid.ofRows
private theorem box12112_18_gram197_run0_eq : (box12112_18_gram196_left.bind (run row12112Orientation.signs 32 0xb194b983b972b832b432b13242314310b26343b2b3724251405154bab563b263b163b3729362b2635163b372917242109286b2767683728386326532513250322130)) = box12112_18_gram197_run0 := by decide +kernel

private def box12112_18_gram197_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram197_run0.bind (run row12112Orientation.signs 1 0xb194))).map Grid.toRows)
private def box12112_18_gram197_run32 : Option (Grid 12) := box12112_18_gram197_run32Rows.map Grid.ofRows
private theorem box12112_18_gram197_run32_eq : (box12112_18_gram197_run0.bind (run row12112Orientation.signs 1 0xb194)) = box12112_18_gram197_run32 := by decide +kernel

private theorem box12112_18_gram197_run : box12112_18_gram196_left.bind (run row12112Orientation.signs 33 0xb194b983b972b832b432b13242314310b26343b2b3724251405154bab563b263b163b3729362b2635163b372917242109286b2767683728386326532513250322130) = box12112_18_gram197_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0xb194b983b972b832b432b13242314310b26343b2b3724251405154bab563b263b163b3729362b2635163b372917242109286b2767683728386326532513250322130 box12112_18_gram197_run0_eq (box12112_18_gram197_run32_eq)

def box12112_18_gram197 : Tree 12 := .close 33 0xb194b983b972b832b432b13242314310b26343b2b3724251405154bab563b263b163b3729362b2635163b372917242109286b2767683728386326532513250322130
private theorem box12112_18_gram197_checked : box12112_18_gram197.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram196_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram197_run (by decide +kernel)

private def box12112_18_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram196_right.bind (run row12112Orientation.signs 32 0x9461643163214321439842966194916492839362648192718461849064809062408190717285928393629062849192719183936275327132703292718196928672857283918393628652815286327532653281327132613251328032603292712130))).map Grid.toRows)
private def box12112_18_gram198_run0 : Option (Grid 12) := box12112_18_gram198_run0Rows.map Grid.ofRows
private theorem box12112_18_gram198_run0_eq : (box12112_18_gram196_right.bind (run row12112Orientation.signs 32 0x9461643163214321439842966194916492839362648192718461849064809062408190717285928393629062849192719183936275327132703292718196928672857283918393628652815286327532653281327132613251328032603292712130)) = box12112_18_gram198_run0 := by decide +kernel

private def box12112_18_gram198_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram198_run0.bind (run row12112Orientation.signs 17 0x94616431632143214398429661949164928393626481927184618490648090624081))).map Grid.toRows)
private def box12112_18_gram198_run32 : Option (Grid 12) := box12112_18_gram198_run32Rows.map Grid.ofRows
private theorem box12112_18_gram198_run32_eq : (box12112_18_gram198_run0.bind (run row12112Orientation.signs 17 0x94616431632143214398429661949164928393626481927184618490648090624081)) = box12112_18_gram198_run32 := by decide +kernel

private theorem box12112_18_gram198_run : box12112_18_gram196_right.bind (run row12112Orientation.signs 49 0x9461643163214321439842966194916492839362648192718461849064809062408190717285928393629062849192719183936275327132703292718196928672857283918393628652815286327532653281327132613251328032603292712130) = box12112_18_gram198_run32 :=
  run_from_eq row12112Orientation.signs 32 17 0x9461643163214321439842966194916492839362648192718461849064809062408190717285928393629062849192719183936275327132703292718196928672857283918393628652815286327532653281327132613251328032603292712130 box12112_18_gram198_run0_eq (box12112_18_gram198_run32_eq)

def box12112_18_gram198 : Tree 12 := .close 49 0x9461643163214321439842966194916492839362648192718461849064809062408190717285928393629062849192719183936275327132703292718196928672857283918393628652815286327532653281327132613251328032603292712130
private theorem box12112_18_gram198_checked : box12112_18_gram198.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram196_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram198_run (by decide +kernel)

def box12112_18_gram196 : Tree 12 := .split 3 0x728575327283 2 3 (30123848057802) box12112_18_gram197 box12112_18_gram198
private theorem box12112_18_gram196_checked : box12112_18_gram196.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram195_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram196_run box12112_18_gram196_left_eq box12112_18_gram196_right_eq box12112_18_gram197_checked box12112_18_gram198_checked

private def box12112_18_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram195_right.bind (run row12112Orientation.signs 32 0x51bab1a4b432b132a132a341431043b2a1524251405154baa2b8b432425154baa3b5a385b873b563b263b372a8b5a285b873b863b563b263b372b263b1635163b37265325132b27676837283538250828632))).map Grid.toRows)
private def box12112_18_gram199_run0 : Option (Grid 12) := box12112_18_gram199_run0Rows.map Grid.ofRows
private theorem box12112_18_gram199_run0_eq : (box12112_18_gram195_right.bind (run row12112Orientation.signs 32 0x51bab1a4b432b132a132a341431043b2a1524251405154baa2b8b432425154baa3b5a385b873b563b263b372a8b5a285b873b863b563b263b372b263b1635163b37265325132b27676837283538250828632)) = box12112_18_gram199_run0 := by decide +kernel

private def box12112_18_gram199_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram199_run0.bind (run row12112Orientation.signs 9 0x51bab1a4b432b132a132a341431043b2a152))).map Grid.toRows)
private def box12112_18_gram199_run32 : Option (Grid 12) := box12112_18_gram199_run32Rows.map Grid.ofRows
private theorem box12112_18_gram199_run32_eq : (box12112_18_gram199_run0.bind (run row12112Orientation.signs 9 0x51bab1a4b432b132a132a341431043b2a152)) = box12112_18_gram199_run32 := by decide +kernel

private theorem box12112_18_gram199_run : box12112_18_gram195_right.bind (run row12112Orientation.signs 41 0x51bab1a4b432b132a132a341431043b2a1524251405154baa2b8b432425154baa3b5a385b873b563b263b372a8b5a285b873b863b563b263b372b263b1635163b37265325132b27676837283538250828632) = box12112_18_gram199_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0x51bab1a4b432b132a132a341431043b2a1524251405154baa2b8b432425154baa3b5a385b873b563b263b372a8b5a285b873b863b563b263b372b263b1635163b37265325132b27676837283538250828632 box12112_18_gram199_run0_eq (box12112_18_gram199_run32_eq)

def box12112_18_gram199 : Tree 12 := .close 41 0x51bab1a4b432b132a132a341431043b2a1524251405154baa2b8b432425154baa3b5a385b873b563b263b372a8b5a285b873b863b563b263b372b263b1635163b37265325132b27676837283538250828632
private theorem box12112_18_gram199_checked : box12112_18_gram199.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram195_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram199_run (by decide +kernel)

def box12112_18_gram195 : Tree 12 := .split 4 0x7563865265326132 2 8 (-149803737569231) box12112_18_gram196 box12112_18_gram199
private theorem box12112_18_gram195_checked : box12112_18_gram195.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram187_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram195_run box12112_18_gram195_left_eq box12112_18_gram195_right_eq box12112_18_gram196_checked box12112_18_gram199_checked

def box12112_18_gram187 : Tree 12 := .split 7 0x4210768372838652863265322130 3 6 (-18970789882913) box12112_18_gram188 box12112_18_gram195
private theorem box12112_18_gram187_checked : box12112_18_gram187.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram186_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram187_run box12112_18_gram187_left_eq box12112_18_gram187_right_eq box12112_18_gram188_checked box12112_18_gram195_checked

private def box12112_18_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram186_right.bind (run row12112Orientation.signs 13 0x7132927172857532728575327285753272857521728351322130))).map Grid.toRows)
private def box12112_18_gram200_run0 : Option (Grid 12) := box12112_18_gram200_run0Rows.map Grid.ofRows
private theorem box12112_18_gram200_run0_eq : (box12112_18_gram186_right.bind (run row12112Orientation.signs 13 0x7132927172857532728575327285753272857521728351322130)) = box12112_18_gram200_run0 := by decide +kernel

private theorem box12112_18_gram200_run : box12112_18_gram186_right.bind (run row12112Orientation.signs 13 0x7132927172857532728575327285753272857521728351322130) = box12112_18_gram200_run0 :=
  box12112_18_gram200_run0_eq

private def box12112_18_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram200_run0 0 0 3 6 (-18970789882913) false).map Grid.toRows)
private def box12112_18_gram200_left : Option (Grid 12) := box12112_18_gram200_leftRows.map Grid.ofRows
private theorem box12112_18_gram200_left_eq : splitChild? row12112Orientation.signs box12112_18_gram200_run0 0 0 3 6 (-18970789882913) false = box12112_18_gram200_left := by decide +kernel

private def box12112_18_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram200_run0 0 0 3 6 (-18970789882913) true).map Grid.toRows)
private def box12112_18_gram200_right : Option (Grid 12) := box12112_18_gram200_rightRows.map Grid.ofRows
private theorem box12112_18_gram200_right_eq : splitChild? row12112Orientation.signs box12112_18_gram200_run0 0 0 3 6 (-18970789882913) true = box12112_18_gram200_right := by decide +kernel

private def box12112_18_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram200_left.bind (run row12112Orientation.signs 3 0xb16586736132))).map Grid.toRows)
private def box12112_18_gram201_run0 : Option (Grid 12) := box12112_18_gram201_run0Rows.map Grid.ofRows
private theorem box12112_18_gram201_run0_eq : (box12112_18_gram200_left.bind (run row12112Orientation.signs 3 0xb16586736132)) = box12112_18_gram201_run0 := by decide +kernel

private theorem box12112_18_gram201_run : box12112_18_gram200_left.bind (run row12112Orientation.signs 3 0xb16586736132) = box12112_18_gram201_run0 :=
  box12112_18_gram201_run0_eq

private def box12112_18_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram201_run0 0 0 2 8 (-149803737569231) false).map Grid.toRows)
private def box12112_18_gram201_left : Option (Grid 12) := box12112_18_gram201_leftRows.map Grid.ofRows
private theorem box12112_18_gram201_left_eq : splitChild? row12112Orientation.signs box12112_18_gram201_run0 0 0 2 8 (-149803737569231) false = box12112_18_gram201_left := by decide +kernel

private def box12112_18_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram201_run0 0 0 2 8 (-149803737569231) true).map Grid.toRows)
private def box12112_18_gram201_right : Option (Grid 12) := box12112_18_gram201_rightRows.map Grid.ofRows
private theorem box12112_18_gram201_right_eq : splitChild? row12112Orientation.signs box12112_18_gram201_run0 0 0 2 8 (-149803737569231) true = box12112_18_gram201_right := by decide +kernel

private def box12112_18_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram201_left.bind (run row12112Orientation.signs 10 0x6198819681638692917292719286728386328132))).map Grid.toRows)
private def box12112_18_gram202_run0 : Option (Grid 12) := box12112_18_gram202_run0Rows.map Grid.ofRows
private theorem box12112_18_gram202_run0_eq : (box12112_18_gram201_left.bind (run row12112Orientation.signs 10 0x6198819681638692917292719286728386328132)) = box12112_18_gram202_run0 := by decide +kernel

private theorem box12112_18_gram202_run : box12112_18_gram201_left.bind (run row12112Orientation.signs 10 0x6198819681638692917292719286728386328132) = box12112_18_gram202_run0 :=
  box12112_18_gram202_run0_eq

def box12112_18_gram202 : Tree 12 := .close 10 0x6198819681638692917292719286728386328132
private theorem box12112_18_gram202_checked : box12112_18_gram202.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram201_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram202_run (by decide +kernel)

private def box12112_18_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram201_right.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_18_gram203_run0 : Option (Grid 12) := box12112_18_gram203_run0Rows.map Grid.ofRows
private theorem box12112_18_gram203_run0_eq : (box12112_18_gram201_right.bind (run row12112Orientation.signs 1 0x8652)) = box12112_18_gram203_run0 := by decide +kernel

private theorem box12112_18_gram203_run : box12112_18_gram201_right.bind (run row12112Orientation.signs 1 0x8652) = box12112_18_gram203_run0 :=
  box12112_18_gram203_run0_eq

private def box12112_18_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram203_run0 0 0 2 3 (43736730449578) false).map Grid.toRows)
private def box12112_18_gram203_left : Option (Grid 12) := box12112_18_gram203_leftRows.map Grid.ofRows
private theorem box12112_18_gram203_left_eq : splitChild? row12112Orientation.signs box12112_18_gram203_run0 0 0 2 3 (43736730449578) false = box12112_18_gram203_left := by decide +kernel

private def box12112_18_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram203_run0 0 0 2 3 (43736730449578) true).map Grid.toRows)
private def box12112_18_gram203_right : Option (Grid 12) := box12112_18_gram203_rightRows.map Grid.ofRows
private theorem box12112_18_gram203_right_eq : splitChild? row12112Orientation.signs box12112_18_gram203_run0 0 0 2 3 (43736730449578) true = box12112_18_gram203_right := by decide +kernel

private def box12112_18_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram203_left.bind (run row12112Orientation.signs 22 0x621061b7b1a5b563b372b1727632653271325132b276a1947683728391835382936286328132613260322130))).map Grid.toRows)
private def box12112_18_gram204_run0 : Option (Grid 12) := box12112_18_gram204_run0Rows.map Grid.ofRows
private theorem box12112_18_gram204_run0_eq : (box12112_18_gram203_left.bind (run row12112Orientation.signs 22 0x621061b7b1a5b563b372b1727632653271325132b276a1947683728391835382936286328132613260322130)) = box12112_18_gram204_run0 := by decide +kernel

private theorem box12112_18_gram204_run : box12112_18_gram203_left.bind (run row12112Orientation.signs 22 0x621061b7b1a5b563b372b1727632653271325132b276a1947683728391835382936286328132613260322130) = box12112_18_gram204_run0 :=
  box12112_18_gram204_run0_eq

def box12112_18_gram204 : Tree 12 := .close 22 0x621061b7b1a5b563b372b1727632653271325132b276a1947683728391835382936286328132613260322130
private theorem box12112_18_gram204_checked : box12112_18_gram204.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram203_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram204_run (by decide +kernel)

private def box12112_18_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram203_right.bind (run row12112Orientation.signs 12 0x326161988196918393628652815286326532813261322130))).map Grid.toRows)
private def box12112_18_gram205_run0 : Option (Grid 12) := box12112_18_gram205_run0Rows.map Grid.ofRows
private theorem box12112_18_gram205_run0_eq : (box12112_18_gram203_right.bind (run row12112Orientation.signs 12 0x326161988196918393628652815286326532813261322130)) = box12112_18_gram205_run0 := by decide +kernel

private theorem box12112_18_gram205_run : box12112_18_gram203_right.bind (run row12112Orientation.signs 12 0x326161988196918393628652815286326532813261322130) = box12112_18_gram205_run0 :=
  box12112_18_gram205_run0_eq

def box12112_18_gram205 : Tree 12 := .close 12 0x326161988196918393628652815286326532813261322130
private theorem box12112_18_gram205_checked : box12112_18_gram205.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram203_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram205_run (by decide +kernel)

def box12112_18_gram203 : Tree 12 := .split 1 0x8652 2 3 (43736730449578) box12112_18_gram204 box12112_18_gram205
private theorem box12112_18_gram203_checked : box12112_18_gram203.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram201_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram203_run box12112_18_gram203_left_eq box12112_18_gram203_right_eq box12112_18_gram204_checked box12112_18_gram205_checked

def box12112_18_gram201 : Tree 12 := .split 3 0xb16586736132 2 8 (-149803737569231) box12112_18_gram202 box12112_18_gram203
private theorem box12112_18_gram201_checked : box12112_18_gram201.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram200_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram201_run box12112_18_gram201_left_eq box12112_18_gram201_right_eq box12112_18_gram202_checked box12112_18_gram203_checked

private def box12112_18_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram200_right.bind (run row12112Orientation.signs 5 0x93628652653261326032))).map Grid.toRows)
private def box12112_18_gram206_run0 : Option (Grid 12) := box12112_18_gram206_run0Rows.map Grid.ofRows
private theorem box12112_18_gram206_run0_eq : (box12112_18_gram200_right.bind (run row12112Orientation.signs 5 0x93628652653261326032)) = box12112_18_gram206_run0 := by decide +kernel

private theorem box12112_18_gram206_run : box12112_18_gram200_right.bind (run row12112Orientation.signs 5 0x93628652653261326032) = box12112_18_gram206_run0 :=
  box12112_18_gram206_run0_eq

private def box12112_18_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram206_run0 0 0 2 8 (-149803737569231) false).map Grid.toRows)
private def box12112_18_gram206_left : Option (Grid 12) := box12112_18_gram206_leftRows.map Grid.ofRows
private theorem box12112_18_gram206_left_eq : splitChild? row12112Orientation.signs box12112_18_gram206_run0 0 0 2 8 (-149803737569231) false = box12112_18_gram206_left := by decide +kernel

private def box12112_18_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram206_run0 0 0 2 8 (-149803737569231) true).map Grid.toRows)
private def box12112_18_gram206_right : Option (Grid 12) := box12112_18_gram206_rightRows.map Grid.ofRows
private theorem box12112_18_gram206_right_eq : splitChild? row12112Orientation.signs box12112_18_gram206_run0 0 0 2 8 (-149803737569231) true = box12112_18_gram206_right := by decide +kernel

private def box12112_18_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram206_left.bind (run row12112Orientation.signs 26 0x86418690648081969086869184914081907161988196918386929362906271327032849192719286728572839183815286328132))).map Grid.toRows)
private def box12112_18_gram207_run0 : Option (Grid 12) := box12112_18_gram207_run0Rows.map Grid.ofRows
private theorem box12112_18_gram207_run0_eq : (box12112_18_gram206_left.bind (run row12112Orientation.signs 26 0x86418690648081969086869184914081907161988196918386929362906271327032849192719286728572839183815286328132)) = box12112_18_gram207_run0 := by decide +kernel

private theorem box12112_18_gram207_run : box12112_18_gram206_left.bind (run row12112Orientation.signs 26 0x86418690648081969086869184914081907161988196918386929362906271327032849192719286728572839183815286328132) = box12112_18_gram207_run0 :=
  box12112_18_gram207_run0_eq

def box12112_18_gram207 : Tree 12 := .close 26 0x86418690648081969086869184914081907161988196918386929362906271327032849192719286728572839183815286328132
private theorem box12112_18_gram207_checked : box12112_18_gram207.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram206_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram207_run (by decide +kernel)

private def box12112_18_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram206_right.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_18_gram208_run0 : Option (Grid 12) := box12112_18_gram208_run0Rows.map Grid.ofRows
private theorem box12112_18_gram208_run0_eq : (box12112_18_gram206_right.bind (run row12112Orientation.signs 1 0x8652)) = box12112_18_gram208_run0 := by decide +kernel

private theorem box12112_18_gram208_run : box12112_18_gram206_right.bind (run row12112Orientation.signs 1 0x8652) = box12112_18_gram208_run0 :=
  box12112_18_gram208_run0_eq

private def box12112_18_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram208_run0 0 0 2 3 (43736730449578) false).map Grid.toRows)
private def box12112_18_gram208_left : Option (Grid 12) := box12112_18_gram208_leftRows.map Grid.ofRows
private theorem box12112_18_gram208_left_eq : splitChild? row12112Orientation.signs box12112_18_gram208_run0 0 0 2 3 (43736730449578) false = box12112_18_gram208_left := by decide +kernel

private def box12112_18_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram208_run0 0 0 2 3 (43736730449578) true).map Grid.toRows)
private def box12112_18_gram208_right : Option (Grid 12) := box12112_18_gram208_rightRows.map Grid.ofRows
private theorem box12112_18_gram208_right_eq : splitChild? row12112Orientation.signs box12112_18_gram208_run0 0 0 2 3 (43736730449578) true = box12112_18_gram208_right := by decide +kernel

private def box12112_18_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram208_left.bind (run row12112Orientation.signs 18 0x21b7b1a5b563b263b163b372653271325132b276a1947683728391835382863281322130))).map Grid.toRows)
private def box12112_18_gram209_run0 : Option (Grid 12) := box12112_18_gram209_run0Rows.map Grid.ofRows
private theorem box12112_18_gram209_run0_eq : (box12112_18_gram208_left.bind (run row12112Orientation.signs 18 0x21b7b1a5b563b263b163b372653271325132b276a1947683728391835382863281322130)) = box12112_18_gram209_run0 := by decide +kernel

private theorem box12112_18_gram209_run : box12112_18_gram208_left.bind (run row12112Orientation.signs 18 0x21b7b1a5b563b263b163b372653271325132b276a1947683728391835382863281322130) = box12112_18_gram209_run0 :=
  box12112_18_gram209_run0_eq

def box12112_18_gram209 : Tree 12 := .close 18 0x21b7b1a5b563b263b163b372653271325132b276a1947683728391835382863281322130
private theorem box12112_18_gram209_checked : box12112_18_gram209.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram208_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram209_run (by decide +kernel)

private def box12112_18_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram208_right.bind (run row12112Orientation.signs 20 0x86418690619881969086869184919071803181969183936290628152863281326132703260322130))).map Grid.toRows)
private def box12112_18_gram210_run0 : Option (Grid 12) := box12112_18_gram210_run0Rows.map Grid.ofRows
private theorem box12112_18_gram210_run0_eq : (box12112_18_gram208_right.bind (run row12112Orientation.signs 20 0x86418690619881969086869184919071803181969183936290628152863281326132703260322130)) = box12112_18_gram210_run0 := by decide +kernel

private theorem box12112_18_gram210_run : box12112_18_gram208_right.bind (run row12112Orientation.signs 20 0x86418690619881969086869184919071803181969183936290628152863281326132703260322130) = box12112_18_gram210_run0 :=
  box12112_18_gram210_run0_eq

def box12112_18_gram210 : Tree 12 := .close 20 0x86418690619881969086869184919071803181969183936290628152863281326132703260322130
private theorem box12112_18_gram210_checked : box12112_18_gram210.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram208_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram210_run (by decide +kernel)

def box12112_18_gram208 : Tree 12 := .split 1 0x8652 2 3 (43736730449578) box12112_18_gram209 box12112_18_gram210
private theorem box12112_18_gram208_checked : box12112_18_gram208.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram206_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram208_run box12112_18_gram208_left_eq box12112_18_gram208_right_eq box12112_18_gram209_checked box12112_18_gram210_checked

def box12112_18_gram206 : Tree 12 := .split 5 0x93628652653261326032 2 8 (-149803737569231) box12112_18_gram207 box12112_18_gram208
private theorem box12112_18_gram206_checked : box12112_18_gram206.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram200_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram206_run box12112_18_gram206_left_eq box12112_18_gram206_right_eq box12112_18_gram207_checked box12112_18_gram208_checked

def box12112_18_gram200 : Tree 12 := .split 13 0x7132927172857532728575327285753272857521728351322130 3 6 (-18970789882913) box12112_18_gram201 box12112_18_gram206
private theorem box12112_18_gram200_checked : box12112_18_gram200.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram186_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram200_run box12112_18_gram200_left_eq box12112_18_gram200_right_eq box12112_18_gram201_checked box12112_18_gram206_checked

def box12112_18_gram186 : Tree 12 := .split 0 0x0 2 3 (36930289253690) box12112_18_gram187 box12112_18_gram200
private theorem box12112_18_gram186_checked : box12112_18_gram186.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram185_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram186_run box12112_18_gram186_left_eq box12112_18_gram186_right_eq box12112_18_gram187_checked box12112_18_gram200_checked

private def box12112_18_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram185_right.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_18_gram211_run0 : Option (Grid 12) := box12112_18_gram211_run0Rows.map Grid.ofRows
private theorem box12112_18_gram211_run0_eq : (box12112_18_gram185_right.bind (run row12112Orientation.signs 1 0x8652)) = box12112_18_gram211_run0 := by decide +kernel

private theorem box12112_18_gram211_run : box12112_18_gram185_right.bind (run row12112Orientation.signs 1 0x8652) = box12112_18_gram211_run0 :=
  box12112_18_gram211_run0_eq

private def box12112_18_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram211_run0 0 0 2 3 (36930289253690) false).map Grid.toRows)
private def box12112_18_gram211_left : Option (Grid 12) := box12112_18_gram211_leftRows.map Grid.ofRows
private theorem box12112_18_gram211_left_eq : splitChild? row12112Orientation.signs box12112_18_gram211_run0 0 0 2 3 (36930289253690) false = box12112_18_gram211_left := by decide +kernel

private def box12112_18_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram211_run0 0 0 2 3 (36930289253690) true).map Grid.toRows)
private def box12112_18_gram211_right : Option (Grid 12) := box12112_18_gram211_rightRows.map Grid.ofRows
private theorem box12112_18_gram211_right_eq : splitChild? row12112Orientation.signs box12112_18_gram211_run0 0 0 2 3 (36930289253690) true = box12112_18_gram211_right := by decide +kernel

private def box12112_18_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram211_left.bind (run row12112Orientation.signs 32 0x51baa1b8a187a8b5b1a5b8735163b832b532b1325132b387a1875386a8b586b3b873b263b832b532a7b8b3875386a8b586b3b873b263b832b5326532b387538686b3b873b263b8326532b387b873b263b832b3875386b873b263b387b873b372b832b263b372b263b3728132b276b16576837283b26381638632653261322130))).map Grid.toRows)
private def box12112_18_gram212_run0 : Option (Grid 12) := box12112_18_gram212_run0Rows.map Grid.ofRows
private theorem box12112_18_gram212_run0_eq : (box12112_18_gram211_left.bind (run row12112Orientation.signs 32 0x51baa1b8a187a8b5b1a5b8735163b832b532b1325132b387a1875386a8b586b3b873b263b832b532a7b8b3875386a8b586b3b873b263b832b5326532b387538686b3b873b263b8326532b387b873b263b832b3875386b873b263b387b873b372b832b263b372b263b3728132b276b16576837283b26381638632653261322130)) = box12112_18_gram212_run0 := by decide +kernel

private def box12112_18_gram212_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram212_run0.bind (run row12112Orientation.signs 32 0x51baa1b8a187a8b5b1a5b8735163b832b532b1325132b387a1875386a8b586b3b873b263b832b532a7b8b3875386a8b586b3b873b263b832b5326532b3875386))).map Grid.toRows)
private def box12112_18_gram212_run32 : Option (Grid 12) := box12112_18_gram212_run32Rows.map Grid.ofRows
private theorem box12112_18_gram212_run32_eq : (box12112_18_gram212_run0.bind (run row12112Orientation.signs 32 0x51baa1b8a187a8b5b1a5b8735163b832b532b1325132b387a1875386a8b586b3b873b263b832b532a7b8b3875386a8b586b3b873b263b832b5326532b3875386)) = box12112_18_gram212_run32 := by decide +kernel

private theorem box12112_18_gram212_run : box12112_18_gram211_left.bind (run row12112Orientation.signs 64 0x51baa1b8a187a8b5b1a5b8735163b832b532b1325132b387a1875386a8b586b3b873b263b832b532a7b8b3875386a8b586b3b873b263b832b5326532b387538686b3b873b263b8326532b387b873b263b832b3875386b873b263b387b873b372b832b263b372b263b3728132b276b16576837283b26381638632653261322130) = box12112_18_gram212_run32 :=
  run_from_eq row12112Orientation.signs 32 32 0x51baa1b8a187a8b5b1a5b8735163b832b532b1325132b387a1875386a8b586b3b873b263b832b532a7b8b3875386a8b586b3b873b263b832b5326532b387538686b3b873b263b8326532b387b873b263b832b3875386b873b263b387b873b372b832b263b372b263b3728132b276b16576837283b26381638632653261322130 box12112_18_gram212_run0_eq (box12112_18_gram212_run32_eq)

def box12112_18_gram212 : Tree 12 := .close 64 0x51baa1b8a187a8b5b1a5b8735163b832b532b1325132b387a1875386a8b586b3b873b263b832b532a7b8b3875386a8b586b3b873b263b832b5326532b387538686b3b873b263b8326532b387b873b263b832b3875386b873b263b387b873b372b832b263b372b263b3728132b276b16576837283b26381638632653261322130
private theorem box12112_18_gram212_checked : box12112_18_gram212.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram211_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram212_run (by decide +kernel)

private def box12112_18_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram211_right.bind (run row12112Orientation.signs 7 0x7132927172837263815251322130))).map Grid.toRows)
private def box12112_18_gram213_run0 : Option (Grid 12) := box12112_18_gram213_run0Rows.map Grid.ofRows
private theorem box12112_18_gram213_run0_eq : (box12112_18_gram211_right.bind (run row12112Orientation.signs 7 0x7132927172837263815251322130)) = box12112_18_gram213_run0 := by decide +kernel

private theorem box12112_18_gram213_run : box12112_18_gram211_right.bind (run row12112Orientation.signs 7 0x7132927172837263815251322130) = box12112_18_gram213_run0 :=
  box12112_18_gram213_run0_eq

private def box12112_18_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram213_run0 0 0 3 6 (-18970789882913) false).map Grid.toRows)
private def box12112_18_gram213_left : Option (Grid 12) := box12112_18_gram213_leftRows.map Grid.ofRows
private theorem box12112_18_gram213_left_eq : splitChild? row12112Orientation.signs box12112_18_gram213_run0 0 0 3 6 (-18970789882913) false = box12112_18_gram213_left := by decide +kernel

private def box12112_18_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram213_run0 0 0 3 6 (-18970789882913) true).map Grid.toRows)
private def box12112_18_gram213_right : Option (Grid 12) := box12112_18_gram213_rightRows.map Grid.ofRows
private theorem box12112_18_gram213_right_eq : splitChild? row12112Orientation.signs box12112_18_gram213_run0 0 0 3 6 (-18970789882913) true = box12112_18_gram213_right := by decide +kernel

private def box12112_18_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram213_left.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b3729362a05250329271b276b16576835063863265326032))).map Grid.toRows)
private def box12112_18_gram214_run0 : Option (Grid 12) := box12112_18_gram214_run0Rows.map Grid.ofRows
private theorem box12112_18_gram214_run0_eq : (box12112_18_gram213_left.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b3729362a05250329271b276b16576835063863265326032)) = box12112_18_gram214_run0 := by decide +kernel

private theorem box12112_18_gram214_run : box12112_18_gram213_left.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b3729362a05250329271b276b16576835063863265326032) = box12112_18_gram214_run0 :=
  box12112_18_gram214_run0_eq

private def box12112_18_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram214_run0 0 0 2 8 (-126806222895173) false).map Grid.toRows)
private def box12112_18_gram214_left : Option (Grid 12) := box12112_18_gram214_leftRows.map Grid.ofRows
private theorem box12112_18_gram214_left_eq : splitChild? row12112Orientation.signs box12112_18_gram214_run0 0 0 2 8 (-126806222895173) false = box12112_18_gram214_left := by decide +kernel

private def box12112_18_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram214_run0 0 0 2 8 (-126806222895173) true).map Grid.toRows)
private def box12112_18_gram214_right : Option (Grid 12) := box12112_18_gram214_rightRows.map Grid.ofRows
private theorem box12112_18_gram214_right_eq : splitChild? row12112Orientation.signs box12112_18_gram214_run0 0 0 2 8 (-126806222895173) true = box12112_18_gram214_right := by decide +kernel

private def box12112_18_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram214_left.bind (run row12112Orientation.signs 32 0x21a5a1949172a152a2b172b1a15051baa0b8a8b5b1a5a1949183b873b563b263b063b3729362b8326532b1327132513250329271928672839183b263806353825082b37286328132))).map Grid.toRows)
private def box12112_18_gram215_run0 : Option (Grid 12) := box12112_18_gram215_run0Rows.map Grid.ofRows
private theorem box12112_18_gram215_run0_eq : (box12112_18_gram214_left.bind (run row12112Orientation.signs 32 0x21a5a1949172a152a2b172b1a15051baa0b8a8b5b1a5a1949183b873b563b263b063b3729362b8326532b1327132513250329271928672839183b263806353825082b37286328132)) = box12112_18_gram215_run0 := by decide +kernel

private def box12112_18_gram215_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram215_run0.bind (run row12112Orientation.signs 4 0x21a5a1949172a152))).map Grid.toRows)
private def box12112_18_gram215_run32 : Option (Grid 12) := box12112_18_gram215_run32Rows.map Grid.ofRows
private theorem box12112_18_gram215_run32_eq : (box12112_18_gram215_run0.bind (run row12112Orientation.signs 4 0x21a5a1949172a152)) = box12112_18_gram215_run32 := by decide +kernel

private theorem box12112_18_gram215_run : box12112_18_gram214_left.bind (run row12112Orientation.signs 36 0x21a5a1949172a152a2b172b1a15051baa0b8a8b5b1a5a1949183b873b563b263b063b3729362b8326532b1327132513250329271928672839183b263806353825082b37286328132) = box12112_18_gram215_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x21a5a1949172a152a2b172b1a15051baa0b8a8b5b1a5a1949183b873b563b263b063b3729362b8326532b1327132513250329271928672839183b263806353825082b37286328132 box12112_18_gram215_run0_eq (box12112_18_gram215_run32_eq)

def box12112_18_gram215 : Tree 12 := .close 36 0x21a5a1949172a152a2b172b1a15051baa0b8a8b5b1a5a1949183b873b563b263b063b3729362b8326532b1327132513250329271928672839183b263806353825082b37286328132
private theorem box12112_18_gram215_checked : box12112_18_gram215.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram214_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram215_run (by decide +kernel)

private def box12112_18_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram214_right.bind (run row12112Orientation.signs 22 0x51baa1b8a8b5b1a5b873b563a182b3726532a8b5a2857283b873b563658253825182b372b8328632b1328132))).map Grid.toRows)
private def box12112_18_gram216_run0 : Option (Grid 12) := box12112_18_gram216_run0Rows.map Grid.ofRows
private theorem box12112_18_gram216_run0_eq : (box12112_18_gram214_right.bind (run row12112Orientation.signs 22 0x51baa1b8a8b5b1a5b873b563a182b3726532a8b5a2857283b873b563658253825182b372b8328632b1328132)) = box12112_18_gram216_run0 := by decide +kernel

private theorem box12112_18_gram216_run : box12112_18_gram214_right.bind (run row12112Orientation.signs 22 0x51baa1b8a8b5b1a5b873b563a182b3726532a8b5a2857283b873b563658253825182b372b8328632b1328132) = box12112_18_gram216_run0 :=
  box12112_18_gram216_run0_eq

def box12112_18_gram216 : Tree 12 := .close 22 0x51baa1b8a8b5b1a5b873b563a182b3726532a8b5a2857283b873b563658253825182b372b8328632b1328132
private theorem box12112_18_gram216_checked : box12112_18_gram216.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram214_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram216_run (by decide +kernel)

def box12112_18_gram214 : Tree 12 := .split 19 0xb263b372b263b372b263b372b263b3729362a05250329271b276b16576835063863265326032 2 8 (-126806222895173) box12112_18_gram215 box12112_18_gram216
private theorem box12112_18_gram214_checked : box12112_18_gram214.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram213_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram214_run box12112_18_gram214_left_eq box12112_18_gram214_right_eq box12112_18_gram215_checked box12112_18_gram216_checked

private def box12112_18_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram213_right.bind (run row12112Orientation.signs 32 0x5386a8b5a2858673b563b2637263b372b8326532a8b576b3b8737263b37276b3b563b263b372b263b372b263b372b263b163b3729362a05292715386b27676839163506393628632653261326032))).map Grid.toRows)
private def box12112_18_gram217_run0 : Option (Grid 12) := box12112_18_gram217_run0Rows.map Grid.ofRows
private theorem box12112_18_gram217_run0_eq : (box12112_18_gram213_right.bind (run row12112Orientation.signs 32 0x5386a8b5a2858673b563b2637263b372b8326532a8b576b3b8737263b37276b3b563b263b372b263b372b263b372b263b163b3729362a05292715386b27676839163506393628632653261326032)) = box12112_18_gram217_run0 := by decide +kernel

private def box12112_18_gram217_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram217_run0.bind (run row12112Orientation.signs 7 0x5386a8b5a2858673b563b2637263))).map Grid.toRows)
private def box12112_18_gram217_run32 : Option (Grid 12) := box12112_18_gram217_run32Rows.map Grid.ofRows
private theorem box12112_18_gram217_run32_eq : (box12112_18_gram217_run0.bind (run row12112Orientation.signs 7 0x5386a8b5a2858673b563b2637263)) = box12112_18_gram217_run32 := by decide +kernel

private theorem box12112_18_gram217_run : box12112_18_gram213_right.bind (run row12112Orientation.signs 39 0x5386a8b5a2858673b563b2637263b372b8326532a8b576b3b8737263b37276b3b563b263b372b263b372b263b372b263b163b3729362a05292715386b27676839163506393628632653261326032) = box12112_18_gram217_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0x5386a8b5a2858673b563b2637263b372b8326532a8b576b3b8737263b37276b3b563b263b372b263b372b263b372b263b163b3729362a05292715386b27676839163506393628632653261326032 box12112_18_gram217_run0_eq (box12112_18_gram217_run32_eq)

private def box12112_18_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram217_run32 0 0 2 8 (-126806222895173) false).map Grid.toRows)
private def box12112_18_gram217_left : Option (Grid 12) := box12112_18_gram217_leftRows.map Grid.ofRows
private theorem box12112_18_gram217_left_eq : splitChild? row12112Orientation.signs box12112_18_gram217_run32 0 0 2 8 (-126806222895173) false = box12112_18_gram217_left := by decide +kernel

private def box12112_18_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram217_run32 0 0 2 8 (-126806222895173) true).map Grid.toRows)
private def box12112_18_gram217_right : Option (Grid 12) := box12112_18_gram217_rightRows.map Grid.ofRows
private theorem box12112_18_gram217_right_eq : splitChild? row12112Orientation.signs box12112_18_gram217_run32 0 0 2 8 (-126806222895173) true = box12112_18_gram217_right := by decide +kernel

private def box12112_18_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram217_left.bind (run row12112Orientation.signs 32 0x7196918691a486b376b3b87371b2b372a152a2b172b1b321a150a0b8a8b5b1a5b873b563b263b063a182b3726532b13271325132b0325032a8b5a285a19472839183b563b263806353825082b372b832863265328132))).map Grid.toRows)
private def box12112_18_gram218_run0 : Option (Grid 12) := box12112_18_gram218_run0Rows.map Grid.ofRows
private theorem box12112_18_gram218_run0_eq : (box12112_18_gram217_left.bind (run row12112Orientation.signs 32 0x7196918691a486b376b3b87371b2b372a152a2b172b1b321a150a0b8a8b5b1a5b873b563b263b063a182b3726532b13271325132b0325032a8b5a285a19472839183b563b263806353825082b372b832863265328132)) = box12112_18_gram218_run0 := by decide +kernel

private def box12112_18_gram218_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram218_run0.bind (run row12112Orientation.signs 11 0x7196918691a486b376b3b87371b2b372a152a2b172b1))).map Grid.toRows)
private def box12112_18_gram218_run32 : Option (Grid 12) := box12112_18_gram218_run32Rows.map Grid.ofRows
private theorem box12112_18_gram218_run32_eq : (box12112_18_gram218_run0.bind (run row12112Orientation.signs 11 0x7196918691a486b376b3b87371b2b372a152a2b172b1)) = box12112_18_gram218_run32 := by decide +kernel

private theorem box12112_18_gram218_run : box12112_18_gram217_left.bind (run row12112Orientation.signs 43 0x7196918691a486b376b3b87371b2b372a152a2b172b1b321a150a0b8a8b5b1a5b873b563b263b063a182b3726532b13271325132b0325032a8b5a285a19472839183b563b263806353825082b372b832863265328132) = box12112_18_gram218_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0x7196918691a486b376b3b87371b2b372a152a2b172b1b321a150a0b8a8b5b1a5b873b563b263b063a182b3726532b13271325132b0325032a8b5a285a19472839183b563b263806353825082b372b832863265328132 box12112_18_gram218_run0_eq (box12112_18_gram218_run32_eq)

def box12112_18_gram218 : Tree 12 := .close 43 0x7196918691a486b376b3b87371b2b372a152a2b172b1b321a150a0b8a8b5b1a5b873b563b263b063a182b3726532b13271325132b0325032a8b5a285a19472839183b563b263806353825082b372b832863265328132
private theorem box12112_18_gram218_checked : box12112_18_gram218.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram217_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram218_run (by decide +kernel)

private def box12112_18_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram217_right.bind (run row12112Orientation.signs 13 0x51baa1b8a8b5b1a5b56365825382a1825182b8328632b1328132))).map Grid.toRows)
private def box12112_18_gram219_run0 : Option (Grid 12) := box12112_18_gram219_run0Rows.map Grid.ofRows
private theorem box12112_18_gram219_run0_eq : (box12112_18_gram217_right.bind (run row12112Orientation.signs 13 0x51baa1b8a8b5b1a5b56365825382a1825182b8328632b1328132)) = box12112_18_gram219_run0 := by decide +kernel

private theorem box12112_18_gram219_run : box12112_18_gram217_right.bind (run row12112Orientation.signs 13 0x51baa1b8a8b5b1a5b56365825382a1825182b8328632b1328132) = box12112_18_gram219_run0 :=
  box12112_18_gram219_run0_eq

def box12112_18_gram219 : Tree 12 := .close 13 0x51baa1b8a8b5b1a5b56365825382a1825182b8328632b1328132
private theorem box12112_18_gram219_checked : box12112_18_gram219.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram217_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram219_run (by decide +kernel)

def box12112_18_gram217 : Tree 12 := .split 39 0x5386a8b5a2858673b563b2637263b372b8326532a8b576b3b8737263b37276b3b563b263b372b263b372b263b372b263b163b3729362a05292715386b27676839163506393628632653261326032 2 8 (-126806222895173) box12112_18_gram218 box12112_18_gram219
private theorem box12112_18_gram217_checked : box12112_18_gram217.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram213_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram217_run box12112_18_gram217_left_eq box12112_18_gram217_right_eq box12112_18_gram218_checked box12112_18_gram219_checked

def box12112_18_gram213 : Tree 12 := .split 7 0x7132927172837263815251322130 3 6 (-18970789882913) box12112_18_gram214 box12112_18_gram217
private theorem box12112_18_gram213_checked : box12112_18_gram213.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram211_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram213_run box12112_18_gram213_left_eq box12112_18_gram213_right_eq box12112_18_gram214_checked box12112_18_gram217_checked

def box12112_18_gram211 : Tree 12 := .split 1 0x8652 2 3 (36930289253690) box12112_18_gram212 box12112_18_gram213
private theorem box12112_18_gram211_checked : box12112_18_gram211.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram185_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram211_run box12112_18_gram211_left_eq box12112_18_gram211_right_eq box12112_18_gram212_checked box12112_18_gram213_checked

def box12112_18_gram185 : Tree 12 := .split 5 0x72635163516265326132 2 8 (-138304980232202) box12112_18_gram186 box12112_18_gram211
theorem box12112_18_gram185_checked : box12112_18_gram185.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram184_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram185_run box12112_18_gram185_left_eq box12112_18_gram185_right_eq box12112_18_gram186_checked box12112_18_gram211_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
