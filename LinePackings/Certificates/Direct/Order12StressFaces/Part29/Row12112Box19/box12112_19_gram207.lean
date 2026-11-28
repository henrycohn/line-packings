module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box19.Bounds

/-! # Gram checks for row 12112 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_19_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram206_left.bind (run row12112Orientation.signs 5 0x72635163516265326132))).map Grid.toRows)
private def box12112_19_gram207_run0 : Option (Grid 12) := box12112_19_gram207_run0Rows.map Grid.ofRows
private theorem box12112_19_gram207_run0_eq : (box12112_19_gram206_left.bind (run row12112Orientation.signs 5 0x72635163516265326132)) = box12112_19_gram207_run0 := by decide +kernel

private theorem box12112_19_gram207_run : box12112_19_gram206_left.bind (run row12112Orientation.signs 5 0x72635163516265326132) = box12112_19_gram207_run0 :=
  box12112_19_gram207_run0_eq

private def box12112_19_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram207_run0 0 0 2 8 (-138624396537689) false).map Grid.toRows)
private def box12112_19_gram207_left : Option (Grid 12) := box12112_19_gram207_leftRows.map Grid.ofRows
private theorem box12112_19_gram207_left_eq : splitChild? row12112Orientation.signs box12112_19_gram207_run0 0 0 2 8 (-138624396537689) false = box12112_19_gram207_left := by decide +kernel

private def box12112_19_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram207_run0 0 0 2 8 (-138624396537689) true).map Grid.toRows)
private def box12112_19_gram207_right : Option (Grid 12) := box12112_19_gram207_rightRows.map Grid.ofRows
private theorem box12112_19_gram207_right_eq : splitChild? row12112Orientation.signs box12112_19_gram207_run0 0 0 2 8 (-138624396537689) true = box12112_19_gram207_right := by decide +kernel

private theorem box12112_19_gram208_run : box12112_19_gram207_left.bind (run row12112Orientation.signs 0 0x0) = box12112_19_gram207_left :=
  run_from_zero row12112Orientation.signs 0 box12112_19_gram207_left

private def box12112_19_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram207_left 0 0 2 3 (37340539293347) false).map Grid.toRows)
private def box12112_19_gram208_left : Option (Grid 12) := box12112_19_gram208_leftRows.map Grid.ofRows
private theorem box12112_19_gram208_left_eq : splitChild? row12112Orientation.signs box12112_19_gram207_left 0 0 2 3 (37340539293347) false = box12112_19_gram208_left := by decide +kernel

private def box12112_19_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram207_left 0 0 2 3 (37340539293347) true).map Grid.toRows)
private def box12112_19_gram208_right : Option (Grid 12) := box12112_19_gram208_rightRows.map Grid.ofRows
private theorem box12112_19_gram208_right_eq : splitChild? row12112Orientation.signs box12112_19_gram207_left 0 0 2 3 (37340539293347) true = box12112_19_gram208_right := by decide +kernel

private def box12112_19_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram208_left.bind (run row12112Orientation.signs 4 0x7683728386526532))).map Grid.toRows)
private def box12112_19_gram209_run0 : Option (Grid 12) := box12112_19_gram209_run0Rows.map Grid.ofRows
private theorem box12112_19_gram209_run0_eq : (box12112_19_gram208_left.bind (run row12112Orientation.signs 4 0x7683728386526532)) = box12112_19_gram209_run0 := by decide +kernel

private theorem box12112_19_gram209_run : box12112_19_gram208_left.bind (run row12112Orientation.signs 4 0x7683728386526532) = box12112_19_gram209_run0 :=
  box12112_19_gram209_run0_eq

private def box12112_19_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram209_run0 0 0 3 6 (-18512424242896) false).map Grid.toRows)
private def box12112_19_gram209_left : Option (Grid 12) := box12112_19_gram209_leftRows.map Grid.ofRows
private theorem box12112_19_gram209_left_eq : splitChild? row12112Orientation.signs box12112_19_gram209_run0 0 0 3 6 (-18512424242896) false = box12112_19_gram209_left := by decide +kernel

private def box12112_19_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram209_run0 0 0 3 6 (-18512424242896) true).map Grid.toRows)
private def box12112_19_gram209_right : Option (Grid 12) := box12112_19_gram209_rightRows.map Grid.ofRows
private theorem box12112_19_gram209_right_eq : splitChild? row12112Orientation.signs box12112_19_gram209_run0 0 0 3 6 (-18512424242896) true = box12112_19_gram209_right := by decide +kernel

private def box12112_19_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram209_left.bind (run row12112Orientation.signs 2 0x75637632))).map Grid.toRows)
private def box12112_19_gram210_run0 : Option (Grid 12) := box12112_19_gram210_run0Rows.map Grid.ofRows
private theorem box12112_19_gram210_run0_eq : (box12112_19_gram209_left.bind (run row12112Orientation.signs 2 0x75637632)) = box12112_19_gram210_run0 := by decide +kernel

private theorem box12112_19_gram210_run : box12112_19_gram209_left.bind (run row12112Orientation.signs 2 0x75637632) = box12112_19_gram210_run0 :=
  box12112_19_gram210_run0_eq

private def box12112_19_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram210_run0 0 0 2 8 (-150100704149381) false).map Grid.toRows)
private def box12112_19_gram210_left : Option (Grid 12) := box12112_19_gram210_leftRows.map Grid.ofRows
private theorem box12112_19_gram210_left_eq : splitChild? row12112Orientation.signs box12112_19_gram210_run0 0 0 2 8 (-150100704149381) false = box12112_19_gram210_left := by decide +kernel

private def box12112_19_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram210_run0 0 0 2 8 (-150100704149381) true).map Grid.toRows)
private def box12112_19_gram210_right : Option (Grid 12) := box12112_19_gram210_rightRows.map Grid.ofRows
private theorem box12112_19_gram210_right_eq : splitChild? row12112Orientation.signs box12112_19_gram210_run0 0 0 2 8 (-150100704149381) true = box12112_19_gram210_right := by decide +kernel

private def box12112_19_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram210_left.bind (run row12112Orientation.signs 3 0x728575327283))).map Grid.toRows)
private def box12112_19_gram211_run0 : Option (Grid 12) := box12112_19_gram211_run0Rows.map Grid.ofRows
private theorem box12112_19_gram211_run0_eq : (box12112_19_gram210_left.bind (run row12112Orientation.signs 3 0x728575327283)) = box12112_19_gram211_run0 := by decide +kernel

private theorem box12112_19_gram211_run : box12112_19_gram210_left.bind (run row12112Orientation.signs 3 0x728575327283) = box12112_19_gram211_run0 :=
  box12112_19_gram211_run0_eq

private def box12112_19_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram211_run0 0 0 2 3 (30600929857057) false).map Grid.toRows)
private def box12112_19_gram211_left : Option (Grid 12) := box12112_19_gram211_leftRows.map Grid.ofRows
private theorem box12112_19_gram211_left_eq : splitChild? row12112Orientation.signs box12112_19_gram211_run0 0 0 2 3 (30600929857057) false = box12112_19_gram211_left := by decide +kernel

private def box12112_19_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram211_run0 0 0 2 3 (30600929857057) true).map Grid.toRows)
private def box12112_19_gram211_right : Option (Grid 12) := box12112_19_gram211_rightRows.map Grid.ofRows
private theorem box12112_19_gram211_right_eq : splitChild? row12112Orientation.signs box12112_19_gram211_run0 0 0 2 3 (30600929857057) true = box12112_19_gram211_right := by decide +kernel

private def box12112_19_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram211_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5a154b83254ba51bab532b432b132425154bab1a5b563b263b372b263b163b372a194b2635163b372917265328132713242109286b27676837283816353828632613251322130))).map Grid.toRows)
private def box12112_19_gram212_run0 : Option (Grid 12) := box12112_19_gram212_run0Rows.map Grid.ofRows
private theorem box12112_19_gram212_run0_eq : (box12112_19_gram211_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5a154b83254ba51bab532b432b132425154bab1a5b563b263b372b263b163b372a194b2635163b372917265328132713242109286b27676837283816353828632613251322130)) = box12112_19_gram212_run0 := by decide +kernel

private def box12112_19_gram212_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram212_run0.bind (run row12112Orientation.signs 7 0x51baa1b8a8b5b1a5a154b83254ba))).map Grid.toRows)
private def box12112_19_gram212_run32 : Option (Grid 12) := box12112_19_gram212_run32Rows.map Grid.ofRows
private theorem box12112_19_gram212_run32_eq : (box12112_19_gram212_run0.bind (run row12112Orientation.signs 7 0x51baa1b8a8b5b1a5a154b83254ba)) = box12112_19_gram212_run32 := by decide +kernel

private theorem box12112_19_gram212_run : box12112_19_gram211_left.bind (run row12112Orientation.signs 39 0x51baa1b8a8b5b1a5a154b83254ba51bab532b432b132425154bab1a5b563b263b372b263b163b372a194b2635163b372917265328132713242109286b27676837283816353828632613251322130) = box12112_19_gram212_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0x51baa1b8a8b5b1a5a154b83254ba51bab532b432b132425154bab1a5b563b263b372b263b163b372a194b2635163b372917265328132713242109286b27676837283816353828632613251322130 box12112_19_gram212_run0_eq (box12112_19_gram212_run32_eq)

def box12112_19_gram212 : Tree 12 := .close 39 0x51baa1b8a8b5b1a5a154b83254ba51bab532b432b132425154bab1a5b563b263b372b263b163b372a194b2635163b372917265328132713242109286b27676837283816353828632613251322130
private theorem box12112_19_gram212_checked : box12112_19_gram212.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram211_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram212_run (by decide +kernel)

private def box12112_19_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram211_right.bind (run row12112Orientation.signs 24 0x619464818490906240819271907184918196928691839362906281528632813271326132513280327032603292712130))).map Grid.toRows)
private def box12112_19_gram213_run0 : Option (Grid 12) := box12112_19_gram213_run0Rows.map Grid.ofRows
private theorem box12112_19_gram213_run0_eq : (box12112_19_gram211_right.bind (run row12112Orientation.signs 24 0x619464818490906240819271907184918196928691839362906281528632813271326132513280327032603292712130)) = box12112_19_gram213_run0 := by decide +kernel

private theorem box12112_19_gram213_run : box12112_19_gram211_right.bind (run row12112Orientation.signs 24 0x619464818490906240819271907184918196928691839362906281528632813271326132513280327032603292712130) = box12112_19_gram213_run0 :=
  box12112_19_gram213_run0_eq

def box12112_19_gram213 : Tree 12 := .close 24 0x619464818490906240819271907184918196928691839362906281528632813271326132513280327032603292712130
private theorem box12112_19_gram213_checked : box12112_19_gram213.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram211_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram213_run (by decide +kernel)

def box12112_19_gram211 : Tree 12 := .split 3 0x728575327283 2 3 (30600929857057) box12112_19_gram212 box12112_19_gram213
private theorem box12112_19_gram211_checked : box12112_19_gram211.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram210_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram211_run box12112_19_gram211_left_eq box12112_19_gram211_right_eq box12112_19_gram212_checked box12112_19_gram213_checked

private def box12112_19_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram210_right.bind (run row12112Orientation.signs 25 0xa253a3b5a385a285a8b5b832b532b873b263b372b263b372b263b372b263b372b263b372b276b16576837283816353828632))).map Grid.toRows)
private def box12112_19_gram214_run0 : Option (Grid 12) := box12112_19_gram214_run0Rows.map Grid.ofRows
private theorem box12112_19_gram214_run0_eq : (box12112_19_gram210_right.bind (run row12112Orientation.signs 25 0xa253a3b5a385a285a8b5b832b532b873b263b372b263b372b263b372b263b372b263b372b276b16576837283816353828632)) = box12112_19_gram214_run0 := by decide +kernel

private theorem box12112_19_gram214_run : box12112_19_gram210_right.bind (run row12112Orientation.signs 25 0xa253a3b5a385a285a8b5b832b532b873b263b372b263b372b263b372b263b372b263b372b276b16576837283816353828632) = box12112_19_gram214_run0 :=
  box12112_19_gram214_run0_eq

private def box12112_19_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram214_run0 0 0 2 3 (30600929857057) false).map Grid.toRows)
private def box12112_19_gram214_left : Option (Grid 12) := box12112_19_gram214_leftRows.map Grid.ofRows
private theorem box12112_19_gram214_left_eq : splitChild? row12112Orientation.signs box12112_19_gram214_run0 0 0 2 3 (30600929857057) false = box12112_19_gram214_left := by decide +kernel

private def box12112_19_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram214_run0 0 0 2 3 (30600929857057) true).map Grid.toRows)
private def box12112_19_gram214_right : Option (Grid 12) := box12112_19_gram214_rightRows.map Grid.ofRows
private theorem box12112_19_gram214_right_eq : splitChild? row12112Orientation.signs box12112_19_gram214_run0 0 0 2 3 (30600929857057) true = box12112_19_gram214_right := by decide +kernel

private def box12112_19_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram214_left.bind (run row12112Orientation.signs 16 0x51baa1b8a8b5b1a5b873b56351635382a182b372b8326532b132813261322130))).map Grid.toRows)
private def box12112_19_gram215_run0 : Option (Grid 12) := box12112_19_gram215_run0Rows.map Grid.ofRows
private theorem box12112_19_gram215_run0_eq : (box12112_19_gram214_left.bind (run row12112Orientation.signs 16 0x51baa1b8a8b5b1a5b873b56351635382a182b372b8326532b132813261322130)) = box12112_19_gram215_run0 := by decide +kernel

private theorem box12112_19_gram215_run : box12112_19_gram214_left.bind (run row12112Orientation.signs 16 0x51baa1b8a8b5b1a5b873b56351635382a182b372b8326532b132813261322130) = box12112_19_gram215_run0 :=
  box12112_19_gram215_run0_eq

def box12112_19_gram215 : Tree 12 := .close 16 0x51baa1b8a8b5b1a5b873b56351635382a182b372b8326532b132813261322130
private theorem box12112_19_gram215_checked : box12112_19_gram215.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram214_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram215_run (by decide +kernel)

private def box12112_19_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram214_right.bind (run row12112Orientation.signs 5 0xb1a5a152b13251322130))).map Grid.toRows)
private def box12112_19_gram216_run0 : Option (Grid 12) := box12112_19_gram216_run0Rows.map Grid.ofRows
private theorem box12112_19_gram216_run0_eq : (box12112_19_gram214_right.bind (run row12112Orientation.signs 5 0xb1a5a152b13251322130)) = box12112_19_gram216_run0 := by decide +kernel

private theorem box12112_19_gram216_run : box12112_19_gram214_right.bind (run row12112Orientation.signs 5 0xb1a5a152b13251322130) = box12112_19_gram216_run0 :=
  box12112_19_gram216_run0_eq

def box12112_19_gram216 : Tree 12 := .close 5 0xb1a5a152b13251322130
private theorem box12112_19_gram216_checked : box12112_19_gram216.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram214_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram216_run (by decide +kernel)

def box12112_19_gram214 : Tree 12 := .split 25 0xa253a3b5a385a285a8b5b832b532b873b263b372b263b372b263b372b263b372b263b372b276b16576837283816353828632 2 3 (30600929857057) box12112_19_gram215 box12112_19_gram216
private theorem box12112_19_gram214_checked : box12112_19_gram214.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram210_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram214_run box12112_19_gram214_left_eq box12112_19_gram214_right_eq box12112_19_gram215_checked box12112_19_gram216_checked

def box12112_19_gram210 : Tree 12 := .split 2 0x75637632 2 8 (-150100704149381) box12112_19_gram211 box12112_19_gram214
private theorem box12112_19_gram210_checked : box12112_19_gram210.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram209_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram210_run box12112_19_gram210_left_eq box12112_19_gram210_right_eq box12112_19_gram211_checked box12112_19_gram214_checked

private def box12112_19_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram209_right.bind (run row12112Orientation.signs 3 0x756386526532))).map Grid.toRows)
private def box12112_19_gram217_run0 : Option (Grid 12) := box12112_19_gram217_run0Rows.map Grid.ofRows
private theorem box12112_19_gram217_run0_eq : (box12112_19_gram209_right.bind (run row12112Orientation.signs 3 0x756386526532)) = box12112_19_gram217_run0 := by decide +kernel

private theorem box12112_19_gram217_run : box12112_19_gram209_right.bind (run row12112Orientation.signs 3 0x756386526532) = box12112_19_gram217_run0 :=
  box12112_19_gram217_run0_eq

private def box12112_19_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram217_run0 0 0 2 8 (-150100704149381) false).map Grid.toRows)
private def box12112_19_gram217_left : Option (Grid 12) := box12112_19_gram217_leftRows.map Grid.ofRows
private theorem box12112_19_gram217_left_eq : splitChild? row12112Orientation.signs box12112_19_gram217_run0 0 0 2 8 (-150100704149381) false = box12112_19_gram217_left := by decide +kernel

private def box12112_19_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram217_run0 0 0 2 8 (-150100704149381) true).map Grid.toRows)
private def box12112_19_gram217_right : Option (Grid 12) := box12112_19_gram217_rightRows.map Grid.ofRows
private theorem box12112_19_gram217_right_eq : splitChild? row12112Orientation.signs box12112_19_gram217_run0 0 0 2 8 (-150100704149381) true = box12112_19_gram217_right := by decide +kernel

private def box12112_19_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram217_left.bind (run row12112Orientation.signs 4 0x7285753272857283))).map Grid.toRows)
private def box12112_19_gram218_run0 : Option (Grid 12) := box12112_19_gram218_run0Rows.map Grid.ofRows
private theorem box12112_19_gram218_run0_eq : (box12112_19_gram217_left.bind (run row12112Orientation.signs 4 0x7285753272857283)) = box12112_19_gram218_run0 := by decide +kernel

private theorem box12112_19_gram218_run : box12112_19_gram217_left.bind (run row12112Orientation.signs 4 0x7285753272857283) = box12112_19_gram218_run0 :=
  box12112_19_gram218_run0_eq

private def box12112_19_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram218_run0 0 0 2 3 (30600929857057) false).map Grid.toRows)
private def box12112_19_gram218_left : Option (Grid 12) := box12112_19_gram218_leftRows.map Grid.ofRows
private theorem box12112_19_gram218_left_eq : splitChild? row12112Orientation.signs box12112_19_gram218_run0 0 0 2 3 (30600929857057) false = box12112_19_gram218_left := by decide +kernel

private def box12112_19_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram218_run0 0 0 2 3 (30600929857057) true).map Grid.toRows)
private def box12112_19_gram218_right : Option (Grid 12) := box12112_19_gram218_rightRows.map Grid.ofRows
private theorem box12112_19_gram218_right_eq : splitChild? row12112Orientation.signs box12112_19_gram218_run0 0 0 2 3 (30600929857057) true = box12112_19_gram218_right := by decide +kernel

private def box12112_19_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram218_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a4a154b832b532b432b132425154bab372b432425154bab563b263b163b372b2635163b3724210b27676837283816386326532613251322130))).map Grid.toRows)
private def box12112_19_gram219_run0 : Option (Grid 12) := box12112_19_gram219_run0Rows.map Grid.ofRows
private theorem box12112_19_gram219_run0_eq : (box12112_19_gram218_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a4a154b832b532b432b132425154bab372b432425154bab563b263b163b372b2635163b3724210b27676837283816386326532613251322130)) = box12112_19_gram219_run0 := by decide +kernel

private theorem box12112_19_gram219_run : box12112_19_gram218_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a4a154b832b532b432b132425154bab372b432425154bab563b263b163b372b2635163b3724210b27676837283816386326532613251322130) = box12112_19_gram219_run0 :=
  box12112_19_gram219_run0_eq

def box12112_19_gram219 : Tree 12 := .close 32 0x51baa1b8a8b5b1a4a154b832b532b432b132425154bab372b432425154bab563b263b163b372b2635163b3724210b27676837283816386326532613251322130
private theorem box12112_19_gram219_checked : box12112_19_gram219.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram218_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram219_run (by decide +kernel)

private def box12112_19_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram218_right.bind (run row12112Orientation.signs 32 0xb372b342428184614361326164316321432143984296819661949283b263b3729362648184906430b263b372408192717285b263906275327132849143919071b3769183936276329271819692867285728391839362865281528632753265328132713261325132903280327032603292712130))).map Grid.toRows)
private def box12112_19_gram220_run0 : Option (Grid 12) := box12112_19_gram220_run0Rows.map Grid.ofRows
private theorem box12112_19_gram220_run0_eq : (box12112_19_gram218_right.bind (run row12112Orientation.signs 32 0xb372b342428184614361326164316321432143984296819661949283b263b3729362648184906430b263b372408192717285b263906275327132849143919071b3769183936276329271819692867285728391839362865281528632753265328132713261325132903280327032603292712130)) = box12112_19_gram220_run0 := by decide +kernel

private def box12112_19_gram220_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram220_run0.bind (run row12112Orientation.signs 26 0xb372b342428184614361326164316321432143984296819661949283b263b3729362648184906430b263b372408192717285b263))).map Grid.toRows)
private def box12112_19_gram220_run32 : Option (Grid 12) := box12112_19_gram220_run32Rows.map Grid.ofRows
private theorem box12112_19_gram220_run32_eq : (box12112_19_gram220_run0.bind (run row12112Orientation.signs 26 0xb372b342428184614361326164316321432143984296819661949283b263b3729362648184906430b263b372408192717285b263)) = box12112_19_gram220_run32 := by decide +kernel

private theorem box12112_19_gram220_run : box12112_19_gram218_right.bind (run row12112Orientation.signs 58 0xb372b342428184614361326164316321432143984296819661949283b263b3729362648184906430b263b372408192717285b263906275327132849143919071b3769183936276329271819692867285728391839362865281528632753265328132713261325132903280327032603292712130) = box12112_19_gram220_run32 :=
  run_from_eq row12112Orientation.signs 32 26 0xb372b342428184614361326164316321432143984296819661949283b263b3729362648184906430b263b372408192717285b263906275327132849143919071b3769183936276329271819692867285728391839362865281528632753265328132713261325132903280327032603292712130 box12112_19_gram220_run0_eq (box12112_19_gram220_run32_eq)

def box12112_19_gram220 : Tree 12 := .close 58 0xb372b342428184614361326164316321432143984296819661949283b263b3729362648184906430b263b372408192717285b263906275327132849143919071b3769183936276329271819692867285728391839362865281528632753265328132713261325132903280327032603292712130
private theorem box12112_19_gram220_checked : box12112_19_gram220.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram218_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram220_run (by decide +kernel)

def box12112_19_gram218 : Tree 12 := .split 4 0x7285753272857283 2 3 (30600929857057) box12112_19_gram219 box12112_19_gram220
private theorem box12112_19_gram218_checked : box12112_19_gram218.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram217_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram218_run box12112_19_gram218_left_eq box12112_19_gram218_right_eq box12112_19_gram219_checked box12112_19_gram220_checked

private def box12112_19_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram217_right.bind (run row12112Orientation.signs 16 0xa2b8a8b5b873b863b563b263b372b263b163b3726532b2767683728353828632))).map Grid.toRows)
private def box12112_19_gram221_run0 : Option (Grid 12) := box12112_19_gram221_run0Rows.map Grid.ofRows
private theorem box12112_19_gram221_run0_eq : (box12112_19_gram217_right.bind (run row12112Orientation.signs 16 0xa2b8a8b5b873b863b563b263b372b263b163b3726532b2767683728353828632)) = box12112_19_gram221_run0 := by decide +kernel

private theorem box12112_19_gram221_run : box12112_19_gram217_right.bind (run row12112Orientation.signs 16 0xa2b8a8b5b873b863b563b263b372b263b163b3726532b2767683728353828632) = box12112_19_gram221_run0 :=
  box12112_19_gram221_run0_eq

private def box12112_19_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram221_run0 0 0 2 3 (30600929857057) false).map Grid.toRows)
private def box12112_19_gram221_left : Option (Grid 12) := box12112_19_gram221_leftRows.map Grid.ofRows
private theorem box12112_19_gram221_left_eq : splitChild? row12112Orientation.signs box12112_19_gram221_run0 0 0 2 3 (30600929857057) false = box12112_19_gram221_left := by decide +kernel

private def box12112_19_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram221_run0 0 0 2 3 (30600929857057) true).map Grid.toRows)
private def box12112_19_gram221_right : Option (Grid 12) := box12112_19_gram221_rightRows.map Grid.ofRows
private theorem box12112_19_gram221_right_eq : splitChild? row12112Orientation.signs box12112_19_gram221_run0 0 0 2 3 (30600929857057) true = box12112_19_gram221_right := by decide +kernel

private def box12112_19_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram221_left.bind (run row12112Orientation.signs 18 0x51baa1b8a8b5b1a5b873b563816351635382b372a152b83286326532b132613251322130))).map Grid.toRows)
private def box12112_19_gram222_run0 : Option (Grid 12) := box12112_19_gram222_run0Rows.map Grid.ofRows
private theorem box12112_19_gram222_run0_eq : (box12112_19_gram221_left.bind (run row12112Orientation.signs 18 0x51baa1b8a8b5b1a5b873b563816351635382b372a152b83286326532b132613251322130)) = box12112_19_gram222_run0 := by decide +kernel

private theorem box12112_19_gram222_run : box12112_19_gram221_left.bind (run row12112Orientation.signs 18 0x51baa1b8a8b5b1a5b873b563816351635382b372a152b83286326532b132613251322130) = box12112_19_gram222_run0 :=
  box12112_19_gram222_run0_eq

def box12112_19_gram222 : Tree 12 := .close 18 0x51baa1b8a8b5b1a5b873b563816351635382b372a152b83286326532b132613251322130
private theorem box12112_19_gram222_checked : box12112_19_gram222.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram221_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram222_run (by decide +kernel)

private def box12112_19_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram221_right.bind (run row12112Orientation.signs 10 0xb1a5a19491839362a152b1328132513292712130))).map Grid.toRows)
private def box12112_19_gram223_run0 : Option (Grid 12) := box12112_19_gram223_run0Rows.map Grid.ofRows
private theorem box12112_19_gram223_run0_eq : (box12112_19_gram221_right.bind (run row12112Orientation.signs 10 0xb1a5a19491839362a152b1328132513292712130)) = box12112_19_gram223_run0 := by decide +kernel

private theorem box12112_19_gram223_run : box12112_19_gram221_right.bind (run row12112Orientation.signs 10 0xb1a5a19491839362a152b1328132513292712130) = box12112_19_gram223_run0 :=
  box12112_19_gram223_run0_eq

def box12112_19_gram223 : Tree 12 := .close 10 0xb1a5a19491839362a152b1328132513292712130
private theorem box12112_19_gram223_checked : box12112_19_gram223.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram221_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram223_run (by decide +kernel)

def box12112_19_gram221 : Tree 12 := .split 16 0xa2b8a8b5b873b863b563b263b372b263b163b3726532b2767683728353828632 2 3 (30600929857057) box12112_19_gram222 box12112_19_gram223
private theorem box12112_19_gram221_checked : box12112_19_gram221.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram217_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram221_run box12112_19_gram221_left_eq box12112_19_gram221_right_eq box12112_19_gram222_checked box12112_19_gram223_checked

def box12112_19_gram217 : Tree 12 := .split 3 0x756386526532 2 8 (-150100704149381) box12112_19_gram218 box12112_19_gram221
private theorem box12112_19_gram217_checked : box12112_19_gram217.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram209_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram217_run box12112_19_gram217_left_eq box12112_19_gram217_right_eq box12112_19_gram218_checked box12112_19_gram221_checked

def box12112_19_gram209 : Tree 12 := .split 4 0x7683728386526532 3 6 (-18512424242896) box12112_19_gram210 box12112_19_gram217
private theorem box12112_19_gram209_checked : box12112_19_gram209.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram208_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram209_run box12112_19_gram209_left_eq box12112_19_gram209_right_eq box12112_19_gram210_checked box12112_19_gram217_checked

private def box12112_19_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram208_right.bind (run row12112Orientation.signs 10 0x7532713292717285753272857521728351322130))).map Grid.toRows)
private def box12112_19_gram224_run0 : Option (Grid 12) := box12112_19_gram224_run0Rows.map Grid.ofRows
private theorem box12112_19_gram224_run0_eq : (box12112_19_gram208_right.bind (run row12112Orientation.signs 10 0x7532713292717285753272857521728351322130)) = box12112_19_gram224_run0 := by decide +kernel

private theorem box12112_19_gram224_run : box12112_19_gram208_right.bind (run row12112Orientation.signs 10 0x7532713292717285753272857521728351322130) = box12112_19_gram224_run0 :=
  box12112_19_gram224_run0_eq

private def box12112_19_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram224_run0 0 0 3 6 (-18512424242896) false).map Grid.toRows)
private def box12112_19_gram224_left : Option (Grid 12) := box12112_19_gram224_leftRows.map Grid.ofRows
private theorem box12112_19_gram224_left_eq : splitChild? row12112Orientation.signs box12112_19_gram224_run0 0 0 3 6 (-18512424242896) false = box12112_19_gram224_left := by decide +kernel

private def box12112_19_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram224_run0 0 0 3 6 (-18512424242896) true).map Grid.toRows)
private def box12112_19_gram224_right : Option (Grid 12) := box12112_19_gram224_rightRows.map Grid.ofRows
private theorem box12112_19_gram224_right_eq : splitChild? row12112Orientation.signs box12112_19_gram224_run0 0 0 3 6 (-18512424242896) true = box12112_19_gram224_right := by decide +kernel

private def box12112_19_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram224_left.bind (run row12112Orientation.signs 4 0x8673863265326132))).map Grid.toRows)
private def box12112_19_gram225_run0 : Option (Grid 12) := box12112_19_gram225_run0Rows.map Grid.ofRows
private theorem box12112_19_gram225_run0_eq : (box12112_19_gram224_left.bind (run row12112Orientation.signs 4 0x8673863265326132)) = box12112_19_gram225_run0 := by decide +kernel

private theorem box12112_19_gram225_run : box12112_19_gram224_left.bind (run row12112Orientation.signs 4 0x8673863265326132) = box12112_19_gram225_run0 :=
  box12112_19_gram225_run0_eq

private def box12112_19_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram225_run0 0 0 2 8 (-150100704149381) false).map Grid.toRows)
private def box12112_19_gram225_left : Option (Grid 12) := box12112_19_gram225_leftRows.map Grid.ofRows
private theorem box12112_19_gram225_left_eq : splitChild? row12112Orientation.signs box12112_19_gram225_run0 0 0 2 8 (-150100704149381) false = box12112_19_gram225_left := by decide +kernel

private def box12112_19_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram225_run0 0 0 2 8 (-150100704149381) true).map Grid.toRows)
private def box12112_19_gram225_right : Option (Grid 12) := box12112_19_gram225_rightRows.map Grid.ofRows
private theorem box12112_19_gram225_right_eq : splitChild? row12112Orientation.signs box12112_19_gram225_run0 0 0 2 8 (-150100704149381) true = box12112_19_gram225_right := by decide +kernel

private def box12112_19_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram225_left.bind (run row12112Orientation.signs 10 0x6198819686929172927192867283815286328132))).map Grid.toRows)
private def box12112_19_gram226_run0 : Option (Grid 12) := box12112_19_gram226_run0Rows.map Grid.ofRows
private theorem box12112_19_gram226_run0_eq : (box12112_19_gram225_left.bind (run row12112Orientation.signs 10 0x6198819686929172927192867283815286328132)) = box12112_19_gram226_run0 := by decide +kernel

private theorem box12112_19_gram226_run : box12112_19_gram225_left.bind (run row12112Orientation.signs 10 0x6198819686929172927192867283815286328132) = box12112_19_gram226_run0 :=
  box12112_19_gram226_run0_eq

def box12112_19_gram226 : Tree 12 := .close 10 0x6198819686929172927192867283815286328132
private theorem box12112_19_gram226_checked : box12112_19_gram226.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram225_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram226_run (by decide +kernel)

private def box12112_19_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram225_right.bind (run row12112Orientation.signs 3 0x928672858652))).map Grid.toRows)
private def box12112_19_gram227_run0 : Option (Grid 12) := box12112_19_gram227_run0Rows.map Grid.ofRows
private theorem box12112_19_gram227_run0_eq : (box12112_19_gram225_right.bind (run row12112Orientation.signs 3 0x928672858652)) = box12112_19_gram227_run0 := by decide +kernel

private theorem box12112_19_gram227_run : box12112_19_gram225_right.bind (run row12112Orientation.signs 3 0x928672858652) = box12112_19_gram227_run0 :=
  box12112_19_gram227_run0_eq

private def box12112_19_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram227_run0 0 0 2 3 (44080148729637) false).map Grid.toRows)
private def box12112_19_gram227_left : Option (Grid 12) := box12112_19_gram227_leftRows.map Grid.ofRows
private theorem box12112_19_gram227_left_eq : splitChild? row12112Orientation.signs box12112_19_gram227_run0 0 0 2 3 (44080148729637) false = box12112_19_gram227_left := by decide +kernel

private def box12112_19_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram227_run0 0 0 2 3 (44080148729637) true).map Grid.toRows)
private def box12112_19_gram227_right : Option (Grid 12) := box12112_19_gram227_rightRows.map Grid.ofRows
private theorem box12112_19_gram227_right_eq : splitChild? row12112Orientation.signs box12112_19_gram227_run0 0 0 2 3 (44080148729637) true = box12112_19_gram227_right := by decide +kernel

private def box12112_19_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram227_left.bind (run row12112Orientation.signs 29 0x61946481869064808196807386927032849170819271907181969286908672839183936290628152863281327132613251327032603292712130))).map Grid.toRows)
private def box12112_19_gram228_run0 : Option (Grid 12) := box12112_19_gram228_run0Rows.map Grid.ofRows
private theorem box12112_19_gram228_run0_eq : (box12112_19_gram227_left.bind (run row12112Orientation.signs 29 0x61946481869064808196807386927032849170819271907181969286908672839183936290628152863281327132613251327032603292712130)) = box12112_19_gram228_run0 := by decide +kernel

private theorem box12112_19_gram228_run : box12112_19_gram227_left.bind (run row12112Orientation.signs 29 0x61946481869064808196807386927032849170819271907181969286908672839183936290628152863281327132613251327032603292712130) = box12112_19_gram228_run0 :=
  box12112_19_gram228_run0_eq

def box12112_19_gram228 : Tree 12 := .close 29 0x61946481869064808196807386927032849170819271907181969286908672839183936290628152863281327132613251327032603292712130
private theorem box12112_19_gram228_checked : box12112_19_gram228.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram227_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram228_run (by decide +kernel)

private def box12112_19_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram227_right.bind (run row12112Orientation.signs 13 0x6310619881969183936286528152863265328132613260322130))).map Grid.toRows)
private def box12112_19_gram229_run0 : Option (Grid 12) := box12112_19_gram229_run0Rows.map Grid.ofRows
private theorem box12112_19_gram229_run0_eq : (box12112_19_gram227_right.bind (run row12112Orientation.signs 13 0x6310619881969183936286528152863265328132613260322130)) = box12112_19_gram229_run0 := by decide +kernel

private theorem box12112_19_gram229_run : box12112_19_gram227_right.bind (run row12112Orientation.signs 13 0x6310619881969183936286528152863265328132613260322130) = box12112_19_gram229_run0 :=
  box12112_19_gram229_run0_eq

def box12112_19_gram229 : Tree 12 := .close 13 0x6310619881969183936286528152863265328132613260322130
private theorem box12112_19_gram229_checked : box12112_19_gram229.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram227_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram229_run (by decide +kernel)

def box12112_19_gram227 : Tree 12 := .split 3 0x928672858652 2 3 (44080148729637) box12112_19_gram228 box12112_19_gram229
private theorem box12112_19_gram227_checked : box12112_19_gram227.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram225_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram227_run box12112_19_gram227_left_eq box12112_19_gram227_right_eq box12112_19_gram228_checked box12112_19_gram229_checked

def box12112_19_gram225 : Tree 12 := .split 4 0x8673863265326132 2 8 (-150100704149381) box12112_19_gram226 box12112_19_gram227
private theorem box12112_19_gram225_checked : box12112_19_gram225.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram224_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram225_run box12112_19_gram225_left_eq box12112_19_gram225_right_eq box12112_19_gram226_checked box12112_19_gram227_checked

private def box12112_19_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram224_right.bind (run row12112Orientation.signs 5 0x93628652653261326032))).map Grid.toRows)
private def box12112_19_gram230_run0 : Option (Grid 12) := box12112_19_gram230_run0Rows.map Grid.ofRows
private theorem box12112_19_gram230_run0_eq : (box12112_19_gram224_right.bind (run row12112Orientation.signs 5 0x93628652653261326032)) = box12112_19_gram230_run0 := by decide +kernel

private theorem box12112_19_gram230_run : box12112_19_gram224_right.bind (run row12112Orientation.signs 5 0x93628652653261326032) = box12112_19_gram230_run0 :=
  box12112_19_gram230_run0_eq

private def box12112_19_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram230_run0 0 0 2 8 (-150100704149381) false).map Grid.toRows)
private def box12112_19_gram230_left : Option (Grid 12) := box12112_19_gram230_leftRows.map Grid.ofRows
private theorem box12112_19_gram230_left_eq : splitChild? row12112Orientation.signs box12112_19_gram230_run0 0 0 2 8 (-150100704149381) false = box12112_19_gram230_left := by decide +kernel

private def box12112_19_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram230_run0 0 0 2 8 (-150100704149381) true).map Grid.toRows)
private def box12112_19_gram230_right : Option (Grid 12) := box12112_19_gram230_rightRows.map Grid.ofRows
private theorem box12112_19_gram230_right_eq : splitChild? row12112Orientation.signs box12112_19_gram230_run0 0 0 2 8 (-150100704149381) true = box12112_19_gram230_right := by decide +kernel

private def box12112_19_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram230_left.bind (run row12112Orientation.signs 25 0x8641869064808196908686918491408190716198819691838692936290627032849192719286728572839183815286328132))).map Grid.toRows)
private def box12112_19_gram231_run0 : Option (Grid 12) := box12112_19_gram231_run0Rows.map Grid.ofRows
private theorem box12112_19_gram231_run0_eq : (box12112_19_gram230_left.bind (run row12112Orientation.signs 25 0x8641869064808196908686918491408190716198819691838692936290627032849192719286728572839183815286328132)) = box12112_19_gram231_run0 := by decide +kernel

private theorem box12112_19_gram231_run : box12112_19_gram230_left.bind (run row12112Orientation.signs 25 0x8641869064808196908686918491408190716198819691838692936290627032849192719286728572839183815286328132) = box12112_19_gram231_run0 :=
  box12112_19_gram231_run0_eq

def box12112_19_gram231 : Tree 12 := .close 25 0x8641869064808196908686918491408190716198819691838692936290627032849192719286728572839183815286328132
private theorem box12112_19_gram231_checked : box12112_19_gram231.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram230_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram231_run (by decide +kernel)

private def box12112_19_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram230_right.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_19_gram232_run0 : Option (Grid 12) := box12112_19_gram232_run0Rows.map Grid.ofRows
private theorem box12112_19_gram232_run0_eq : (box12112_19_gram230_right.bind (run row12112Orientation.signs 1 0x8652)) = box12112_19_gram232_run0 := by decide +kernel

private theorem box12112_19_gram232_run : box12112_19_gram230_right.bind (run row12112Orientation.signs 1 0x8652) = box12112_19_gram232_run0 :=
  box12112_19_gram232_run0_eq

private def box12112_19_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram232_run0 0 0 2 3 (44080148729637) false).map Grid.toRows)
private def box12112_19_gram232_left : Option (Grid 12) := box12112_19_gram232_leftRows.map Grid.ofRows
private theorem box12112_19_gram232_left_eq : splitChild? row12112Orientation.signs box12112_19_gram232_run0 0 0 2 3 (44080148729637) false = box12112_19_gram232_left := by decide +kernel

private def box12112_19_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram232_run0 0 0 2 3 (44080148729637) true).map Grid.toRows)
private def box12112_19_gram232_right : Option (Grid 12) := box12112_19_gram232_rightRows.map Grid.ofRows
private theorem box12112_19_gram232_right_eq : splitChild? row12112Orientation.signs box12112_19_gram232_run0 0 0 2 3 (44080148729637) true = box12112_19_gram232_right := by decide +kernel

private def box12112_19_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram232_left.bind (run row12112Orientation.signs 19 0x21b7b1a5b563b263b163b372653271325132b276a19476837283918353829362863281322130))).map Grid.toRows)
private def box12112_19_gram233_run0 : Option (Grid 12) := box12112_19_gram233_run0Rows.map Grid.ofRows
private theorem box12112_19_gram233_run0_eq : (box12112_19_gram232_left.bind (run row12112Orientation.signs 19 0x21b7b1a5b563b263b163b372653271325132b276a19476837283918353829362863281322130)) = box12112_19_gram233_run0 := by decide +kernel

private theorem box12112_19_gram233_run : box12112_19_gram232_left.bind (run row12112Orientation.signs 19 0x21b7b1a5b563b263b163b372653271325132b276a19476837283918353829362863281322130) = box12112_19_gram233_run0 :=
  box12112_19_gram233_run0_eq

def box12112_19_gram233 : Tree 12 := .close 19 0x21b7b1a5b563b263b163b372653271325132b276a19476837283918353829362863281322130
private theorem box12112_19_gram233_checked : box12112_19_gram233.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram232_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram233_run (by decide +kernel)

private def box12112_19_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram232_right.bind (run row12112Orientation.signs 26 0x86418690849081969086906586929582408192719071819692867285906572839183815286328132713261327032603250322130))).map Grid.toRows)
private def box12112_19_gram234_run0 : Option (Grid 12) := box12112_19_gram234_run0Rows.map Grid.ofRows
private theorem box12112_19_gram234_run0_eq : (box12112_19_gram232_right.bind (run row12112Orientation.signs 26 0x86418690849081969086906586929582408192719071819692867285906572839183815286328132713261327032603250322130)) = box12112_19_gram234_run0 := by decide +kernel

private theorem box12112_19_gram234_run : box12112_19_gram232_right.bind (run row12112Orientation.signs 26 0x86418690849081969086906586929582408192719071819692867285906572839183815286328132713261327032603250322130) = box12112_19_gram234_run0 :=
  box12112_19_gram234_run0_eq

def box12112_19_gram234 : Tree 12 := .close 26 0x86418690849081969086906586929582408192719071819692867285906572839183815286328132713261327032603250322130
private theorem box12112_19_gram234_checked : box12112_19_gram234.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram232_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram234_run (by decide +kernel)

def box12112_19_gram232 : Tree 12 := .split 1 0x8652 2 3 (44080148729637) box12112_19_gram233 box12112_19_gram234
private theorem box12112_19_gram232_checked : box12112_19_gram232.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram230_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram232_run box12112_19_gram232_left_eq box12112_19_gram232_right_eq box12112_19_gram233_checked box12112_19_gram234_checked

def box12112_19_gram230 : Tree 12 := .split 5 0x93628652653261326032 2 8 (-150100704149381) box12112_19_gram231 box12112_19_gram232
private theorem box12112_19_gram230_checked : box12112_19_gram230.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram224_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram230_run box12112_19_gram230_left_eq box12112_19_gram230_right_eq box12112_19_gram231_checked box12112_19_gram232_checked

def box12112_19_gram224 : Tree 12 := .split 10 0x7532713292717285753272857521728351322130 3 6 (-18512424242896) box12112_19_gram225 box12112_19_gram230
private theorem box12112_19_gram224_checked : box12112_19_gram224.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram208_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram224_run box12112_19_gram224_left_eq box12112_19_gram224_right_eq box12112_19_gram225_checked box12112_19_gram230_checked

def box12112_19_gram208 : Tree 12 := .split 0 0x0 2 3 (37340539293347) box12112_19_gram209 box12112_19_gram224
private theorem box12112_19_gram208_checked : box12112_19_gram208.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram207_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram208_run box12112_19_gram208_left_eq box12112_19_gram208_right_eq box12112_19_gram209_checked box12112_19_gram224_checked

private def box12112_19_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram207_right.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_19_gram235_run0 : Option (Grid 12) := box12112_19_gram235_run0Rows.map Grid.ofRows
private theorem box12112_19_gram235_run0_eq : (box12112_19_gram207_right.bind (run row12112Orientation.signs 1 0x8652)) = box12112_19_gram235_run0 := by decide +kernel

private theorem box12112_19_gram235_run : box12112_19_gram207_right.bind (run row12112Orientation.signs 1 0x8652) = box12112_19_gram235_run0 :=
  box12112_19_gram235_run0_eq

private def box12112_19_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram235_run0 0 0 2 3 (37340539293347) false).map Grid.toRows)
private def box12112_19_gram235_left : Option (Grid 12) := box12112_19_gram235_leftRows.map Grid.ofRows
private theorem box12112_19_gram235_left_eq : splitChild? row12112Orientation.signs box12112_19_gram235_run0 0 0 2 3 (37340539293347) false = box12112_19_gram235_left := by decide +kernel

private def box12112_19_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram235_run0 0 0 2 3 (37340539293347) true).map Grid.toRows)
private def box12112_19_gram235_right : Option (Grid 12) := box12112_19_gram235_rightRows.map Grid.ofRows
private theorem box12112_19_gram235_right_eq : splitChild? row12112Orientation.signs box12112_19_gram235_run0 0 0 2 3 (37340539293347) true = box12112_19_gram235_right := by decide +kernel

private def box12112_19_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram235_left.bind (run row12112Orientation.signs 32 0xb387538686b3b873b263b8326532b387b873b263b387b873b832b3875386b873b263b387b873b832b263b372b263b3728132b276b165768372838163863265322130))).map Grid.toRows)
private def box12112_19_gram236_run0 : Option (Grid 12) := box12112_19_gram236_run0Rows.map Grid.ofRows
private theorem box12112_19_gram236_run0_eq : (box12112_19_gram235_left.bind (run row12112Orientation.signs 32 0xb387538686b3b873b263b8326532b387b873b263b387b873b832b3875386b873b263b387b873b832b263b372b263b3728132b276b165768372838163863265322130)) = box12112_19_gram236_run0 := by decide +kernel

private def box12112_19_gram236_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram236_run0.bind (run row12112Orientation.signs 1 0xb387))).map Grid.toRows)
private def box12112_19_gram236_run32 : Option (Grid 12) := box12112_19_gram236_run32Rows.map Grid.ofRows
private theorem box12112_19_gram236_run32_eq : (box12112_19_gram236_run0.bind (run row12112Orientation.signs 1 0xb387)) = box12112_19_gram236_run32 := by decide +kernel

private theorem box12112_19_gram236_run : box12112_19_gram235_left.bind (run row12112Orientation.signs 33 0xb387538686b3b873b263b8326532b387b873b263b387b873b832b3875386b873b263b387b873b832b263b372b263b3728132b276b165768372838163863265322130) = box12112_19_gram236_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0xb387538686b3b873b263b8326532b387b873b263b387b873b832b3875386b873b263b387b873b832b263b372b263b3728132b276b165768372838163863265322130 box12112_19_gram236_run0_eq (box12112_19_gram236_run32_eq)

private def box12112_19_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram236_run32 0 0 3 6 (-18512424242896) false).map Grid.toRows)
private def box12112_19_gram236_left : Option (Grid 12) := box12112_19_gram236_leftRows.map Grid.ofRows
private theorem box12112_19_gram236_left_eq : splitChild? row12112Orientation.signs box12112_19_gram236_run32 0 0 3 6 (-18512424242896) false = box12112_19_gram236_left := by decide +kernel

private def box12112_19_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram236_run32 0 0 3 6 (-18512424242896) true).map Grid.toRows)
private def box12112_19_gram236_right : Option (Grid 12) := box12112_19_gram236_rightRows.map Grid.ofRows
private theorem box12112_19_gram236_right_eq : splitChild? row12112Orientation.signs box12112_19_gram236_run32 0 0 3 6 (-18512424242896) true = box12112_19_gram236_right := by decide +kernel

private def box12112_19_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram236_left.bind (run row12112Orientation.signs 32 0x51baa1b8a187a8b5a7b5b1a5b873b56375635163b372b83275326532b1325132a1875386a8b5a7b5b87386737563b2637263b53275326532b387538686b376b3b873b263b83265326132))).map Grid.toRows)
private def box12112_19_gram237_run0 : Option (Grid 12) := box12112_19_gram237_run0Rows.map Grid.ofRows
private theorem box12112_19_gram237_run0_eq : (box12112_19_gram236_left.bind (run row12112Orientation.signs 32 0x51baa1b8a187a8b5a7b5b1a5b873b56375635163b372b83275326532b1325132a1875386a8b5a7b5b87386737563b2637263b53275326532b387538686b376b3b873b263b83265326132)) = box12112_19_gram237_run0 := by decide +kernel

private def box12112_19_gram237_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram237_run0.bind (run row12112Orientation.signs 5 0x51baa1b8a187a8b5a7b5))).map Grid.toRows)
private def box12112_19_gram237_run32 : Option (Grid 12) := box12112_19_gram237_run32Rows.map Grid.ofRows
private theorem box12112_19_gram237_run32_eq : (box12112_19_gram237_run0.bind (run row12112Orientation.signs 5 0x51baa1b8a187a8b5a7b5)) = box12112_19_gram237_run32 := by decide +kernel

private theorem box12112_19_gram237_run : box12112_19_gram236_left.bind (run row12112Orientation.signs 37 0x51baa1b8a187a8b5a7b5b1a5b873b56375635163b372b83275326532b1325132a1875386a8b5a7b5b87386737563b2637263b53275326532b387538686b376b3b873b263b83265326132) = box12112_19_gram237_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0x51baa1b8a187a8b5a7b5b1a5b873b56375635163b372b83275326532b1325132a1875386a8b5a7b5b87386737563b2637263b53275326532b387538686b376b3b873b263b83265326132 box12112_19_gram237_run0_eq (box12112_19_gram237_run32_eq)

def box12112_19_gram237 : Tree 12 := .close 37 0x51baa1b8a187a8b5a7b5b1a5b873b56375635163b372b83275326532b1325132a1875386a8b5a7b5b87386737563b2637263b53275326532b387538686b376b3b873b263b83265326132
private theorem box12112_19_gram237_checked : box12112_19_gram237.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram236_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram237_run (by decide +kernel)

private def box12112_19_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram236_right.bind (run row12112Orientation.signs 15 0x51baa1b8b1a5b5635163a1526532b1325132a2b85386a8b5b2638632b532))).map Grid.toRows)
private def box12112_19_gram238_run0 : Option (Grid 12) := box12112_19_gram238_run0Rows.map Grid.ofRows
private theorem box12112_19_gram238_run0_eq : (box12112_19_gram236_right.bind (run row12112Orientation.signs 15 0x51baa1b8b1a5b5635163a1526532b1325132a2b85386a8b5b2638632b532)) = box12112_19_gram238_run0 := by decide +kernel

private theorem box12112_19_gram238_run : box12112_19_gram236_right.bind (run row12112Orientation.signs 15 0x51baa1b8b1a5b5635163a1526532b1325132a2b85386a8b5b2638632b532) = box12112_19_gram238_run0 :=
  box12112_19_gram238_run0_eq

def box12112_19_gram238 : Tree 12 := .close 15 0x51baa1b8b1a5b5635163a1526532b1325132a2b85386a8b5b2638632b532
private theorem box12112_19_gram238_checked : box12112_19_gram238.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram236_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram238_run (by decide +kernel)

def box12112_19_gram236 : Tree 12 := .split 33 0xb387538686b3b873b263b8326532b387b873b263b387b873b832b3875386b873b263b387b873b832b263b372b263b3728132b276b165768372838163863265322130 3 6 (-18512424242896) box12112_19_gram237 box12112_19_gram238
private theorem box12112_19_gram236_checked : box12112_19_gram236.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram235_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram236_run box12112_19_gram236_left_eq box12112_19_gram236_right_eq box12112_19_gram237_checked box12112_19_gram238_checked

private def box12112_19_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram235_right.bind (run row12112Orientation.signs 8 0x81638632867376327283726351322130))).map Grid.toRows)
private def box12112_19_gram239_run0 : Option (Grid 12) := box12112_19_gram239_run0Rows.map Grid.ofRows
private theorem box12112_19_gram239_run0_eq : (box12112_19_gram235_right.bind (run row12112Orientation.signs 8 0x81638632867376327283726351322130)) = box12112_19_gram239_run0 := by decide +kernel

private theorem box12112_19_gram239_run : box12112_19_gram235_right.bind (run row12112Orientation.signs 8 0x81638632867376327283726351322130) = box12112_19_gram239_run0 :=
  box12112_19_gram239_run0_eq

private def box12112_19_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram239_run0 0 0 3 6 (-18512424242896) false).map Grid.toRows)
private def box12112_19_gram239_left : Option (Grid 12) := box12112_19_gram239_leftRows.map Grid.ofRows
private theorem box12112_19_gram239_left_eq : splitChild? row12112Orientation.signs box12112_19_gram239_run0 0 0 3 6 (-18512424242896) false = box12112_19_gram239_left := by decide +kernel

private def box12112_19_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram239_run0 0 0 3 6 (-18512424242896) true).map Grid.toRows)
private def box12112_19_gram239_right : Option (Grid 12) := box12112_19_gram239_rightRows.map Grid.ofRows
private theorem box12112_19_gram239_right_eq : splitChild? row12112Orientation.signs box12112_19_gram239_run0 0 0 3 6 (-18512424242896) true = box12112_19_gram239_right := by decide +kernel

private def box12112_19_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram239_left.bind (run row12112Orientation.signs 17 0xb263b063b372b263b372b263b372b263b372a0525032b276b1657683506365326032))).map Grid.toRows)
private def box12112_19_gram240_run0 : Option (Grid 12) := box12112_19_gram240_run0Rows.map Grid.ofRows
private theorem box12112_19_gram240_run0_eq : (box12112_19_gram239_left.bind (run row12112Orientation.signs 17 0xb263b063b372b263b372b263b372b263b372a0525032b276b1657683506365326032)) = box12112_19_gram240_run0 := by decide +kernel

private theorem box12112_19_gram240_run : box12112_19_gram239_left.bind (run row12112Orientation.signs 17 0xb263b063b372b263b372b263b372b263b372a0525032b276b1657683506365326032) = box12112_19_gram240_run0 :=
  box12112_19_gram240_run0_eq

private def box12112_19_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram240_run0 0 0 2 8 (-127148088925997) false).map Grid.toRows)
private def box12112_19_gram240_left : Option (Grid 12) := box12112_19_gram240_leftRows.map Grid.ofRows
private theorem box12112_19_gram240_left_eq : splitChild? row12112Orientation.signs box12112_19_gram240_run0 0 0 2 8 (-127148088925997) false = box12112_19_gram240_left := by decide +kernel

private def box12112_19_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram240_run0 0 0 2 8 (-127148088925997) true).map Grid.toRows)
private def box12112_19_gram240_right : Option (Grid 12) := box12112_19_gram240_rightRows.map Grid.ofRows
private theorem box12112_19_gram240_right_eq : splitChild? row12112Orientation.signs box12112_19_gram240_run0 0 0 2 8 (-127148088925997) true = box12112_19_gram240_right := by decide +kernel

private def box12112_19_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram240_left.bind (run row12112Orientation.signs 30 0xb1a5b132a15051baa0b8a8b5b1a5a194b873b563b263b063b37291726532b13271325132b0325032927192867283b263806353825082b372b8328632))).map Grid.toRows)
private def box12112_19_gram241_run0 : Option (Grid 12) := box12112_19_gram241_run0Rows.map Grid.ofRows
private theorem box12112_19_gram241_run0_eq : (box12112_19_gram240_left.bind (run row12112Orientation.signs 30 0xb1a5b132a15051baa0b8a8b5b1a5a194b873b563b263b063b37291726532b13271325132b0325032927192867283b263806353825082b372b8328632)) = box12112_19_gram241_run0 := by decide +kernel

private theorem box12112_19_gram241_run : box12112_19_gram240_left.bind (run row12112Orientation.signs 30 0xb1a5b132a15051baa0b8a8b5b1a5a194b873b563b263b063b37291726532b13271325132b0325032927192867283b263806353825082b372b8328632) = box12112_19_gram241_run0 :=
  box12112_19_gram241_run0_eq

def box12112_19_gram241 : Tree 12 := .close 30 0xb1a5b132a15051baa0b8a8b5b1a5a194b873b563b263b063b37291726532b13271325132b0325032927192867283b263806353825082b372b8328632
private theorem box12112_19_gram241_checked : box12112_19_gram241.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram240_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram241_run (by decide +kernel)

private def box12112_19_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram240_right.bind (run row12112Orientation.signs 32 0xb1a2a152b132a2b1a251a15051baa0b8a8b5b1a5b873b863b563b263b063a182b3726532b132513280325032a251a150a0b8b387a8b57283b873b563b26380635063658253825182b372b83286328132b032))).map Grid.toRows)
private def box12112_19_gram242_run0 : Option (Grid 12) := box12112_19_gram242_run0Rows.map Grid.ofRows
private theorem box12112_19_gram242_run0_eq : (box12112_19_gram240_right.bind (run row12112Orientation.signs 32 0xb1a2a152b132a2b1a251a15051baa0b8a8b5b1a5b873b863b563b263b063a182b3726532b132513280325032a251a150a0b8b387a8b57283b873b563b26380635063658253825182b372b83286328132b032)) = box12112_19_gram242_run0 := by decide +kernel

private def box12112_19_gram242_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram242_run0.bind (run row12112Orientation.signs 9 0xb1a2a152b132a2b1a251a15051baa0b8a8b5))).map Grid.toRows)
private def box12112_19_gram242_run32 : Option (Grid 12) := box12112_19_gram242_run32Rows.map Grid.ofRows
private theorem box12112_19_gram242_run32_eq : (box12112_19_gram242_run0.bind (run row12112Orientation.signs 9 0xb1a2a152b132a2b1a251a15051baa0b8a8b5)) = box12112_19_gram242_run32 := by decide +kernel

private theorem box12112_19_gram242_run : box12112_19_gram240_right.bind (run row12112Orientation.signs 41 0xb1a2a152b132a2b1a251a15051baa0b8a8b5b1a5b873b863b563b263b063a182b3726532b132513280325032a251a150a0b8b387a8b57283b873b563b26380635063658253825182b372b83286328132b032) = box12112_19_gram242_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0xb1a2a152b132a2b1a251a15051baa0b8a8b5b1a5b873b863b563b263b063a182b3726532b132513280325032a251a150a0b8b387a8b57283b873b563b26380635063658253825182b372b83286328132b032 box12112_19_gram242_run0_eq (box12112_19_gram242_run32_eq)

def box12112_19_gram242 : Tree 12 := .close 41 0xb1a2a152b132a2b1a251a15051baa0b8a8b5b1a5b873b863b563b263b063a182b3726532b132513280325032a251a150a0b8b387a8b57283b873b563b26380635063658253825182b372b83286328132b032
private theorem box12112_19_gram242_checked : box12112_19_gram242.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram240_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram242_run (by decide +kernel)

def box12112_19_gram240 : Tree 12 := .split 17 0xb263b063b372b263b372b263b372b263b372a0525032b276b1657683506365326032 2 8 (-127148088925997) box12112_19_gram241 box12112_19_gram242
private theorem box12112_19_gram240_checked : box12112_19_gram240.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram239_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram240_run box12112_19_gram240_left_eq box12112_19_gram240_right_eq box12112_19_gram241_checked box12112_19_gram242_checked

private def box12112_19_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram239_right.bind (run row12112Orientation.signs 32 0xa8b5a285b8738673b563b263b372b83265325386a8b576b3b8738673b563b263b372b8326532538676b3b263b37265325386867376b3b263b3726532b263b372b263b372a0529271b263b3725386b276b16576835063863265326032))).map Grid.toRows)
private def box12112_19_gram243_run0 : Option (Grid 12) := box12112_19_gram243_run0Rows.map Grid.ofRows
private theorem box12112_19_gram243_run0_eq : (box12112_19_gram239_right.bind (run row12112Orientation.signs 32 0xa8b5a285b8738673b563b263b372b83265325386a8b576b3b8738673b563b263b372b8326532538676b3b263b37265325386867376b3b263b3726532b263b372b263b372a0529271b263b3725386b276b16576835063863265326032)) = box12112_19_gram243_run0 := by decide +kernel

private def box12112_19_gram243_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram243_run0.bind (run row12112Orientation.signs 14 0xa8b5a285b8738673b563b263b372b83265325386a8b576b3b8738673))).map Grid.toRows)
private def box12112_19_gram243_run32 : Option (Grid 12) := box12112_19_gram243_run32Rows.map Grid.ofRows
private theorem box12112_19_gram243_run32_eq : (box12112_19_gram243_run0.bind (run row12112Orientation.signs 14 0xa8b5a285b8738673b563b263b372b83265325386a8b576b3b8738673)) = box12112_19_gram243_run32 := by decide +kernel

private theorem box12112_19_gram243_run : box12112_19_gram239_right.bind (run row12112Orientation.signs 46 0xa8b5a285b8738673b563b263b372b83265325386a8b576b3b8738673b563b263b372b8326532538676b3b263b37265325386867376b3b263b3726532b263b372b263b372a0529271b263b3725386b276b16576835063863265326032) = box12112_19_gram243_run32 :=
  run_from_eq row12112Orientation.signs 32 14 0xa8b5a285b8738673b563b263b372b83265325386a8b576b3b8738673b563b263b372b8326532538676b3b263b37265325386867376b3b263b3726532b263b372b263b372a0529271b263b3725386b276b16576835063863265326032 box12112_19_gram243_run0_eq (box12112_19_gram243_run32_eq)

private def box12112_19_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram243_run32 0 0 2 8 (-127148088925997) false).map Grid.toRows)
private def box12112_19_gram243_left : Option (Grid 12) := box12112_19_gram243_leftRows.map Grid.ofRows
private theorem box12112_19_gram243_left_eq : splitChild? row12112Orientation.signs box12112_19_gram243_run32 0 0 2 8 (-127148088925997) false = box12112_19_gram243_left := by decide +kernel

private def box12112_19_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram243_run32 0 0 2 8 (-127148088925997) true).map Grid.toRows)
private def box12112_19_gram243_right : Option (Grid 12) := box12112_19_gram243_rightRows.map Grid.ofRows
private theorem box12112_19_gram243_right_eq : splitChild? row12112Orientation.signs box12112_19_gram243_run32 0 0 2 8 (-127148088925997) true = box12112_19_gram243_right := by decide +kernel

private def box12112_19_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram243_left.bind (run row12112Orientation.signs 32 0x51bab1a5b563b372a152b132a2b1a150a0b8a8b5b1a5a1949183b873b563b263b063a182b37293626532b1325132503292719286a8b5a2857283b56380635382918286328132))).map Grid.toRows)
private def box12112_19_gram244_run0 : Option (Grid 12) := box12112_19_gram244_run0Rows.map Grid.ofRows
private theorem box12112_19_gram244_run0_eq : (box12112_19_gram243_left.bind (run row12112Orientation.signs 32 0x51bab1a5b563b372a152b132a2b1a150a0b8a8b5b1a5a1949183b873b563b263b063a182b37293626532b1325132503292719286a8b5a2857283b56380635382918286328132)) = box12112_19_gram244_run0 := by decide +kernel

private def box12112_19_gram244_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram244_run0.bind (run row12112Orientation.signs 3 0x51bab1a5b563))).map Grid.toRows)
private def box12112_19_gram244_run32 : Option (Grid 12) := box12112_19_gram244_run32Rows.map Grid.ofRows
private theorem box12112_19_gram244_run32_eq : (box12112_19_gram244_run0.bind (run row12112Orientation.signs 3 0x51bab1a5b563)) = box12112_19_gram244_run32 := by decide +kernel

private theorem box12112_19_gram244_run : box12112_19_gram243_left.bind (run row12112Orientation.signs 35 0x51bab1a5b563b372a152b132a2b1a150a0b8a8b5b1a5a1949183b873b563b263b063a182b37293626532b1325132503292719286a8b5a2857283b56380635382918286328132) = box12112_19_gram244_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0x51bab1a5b563b372a152b132a2b1a150a0b8a8b5b1a5a1949183b873b563b263b063a182b37293626532b1325132503292719286a8b5a2857283b56380635382918286328132 box12112_19_gram244_run0_eq (box12112_19_gram244_run32_eq)

def box12112_19_gram244 : Tree 12 := .close 35 0x51bab1a5b563b372a152b132a2b1a150a0b8a8b5b1a5a1949183b873b563b263b063a182b37293626532b1325132503292719286a8b5a2857283b56380635382918286328132
private theorem box12112_19_gram244_checked : box12112_19_gram244.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram243_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram244_run (by decide +kernel)

private def box12112_19_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram243_right.bind (run row12112Orientation.signs 14 0xb273b263b372b321b1a57283b56365825382a1825182b37286328132))).map Grid.toRows)
private def box12112_19_gram245_run0 : Option (Grid 12) := box12112_19_gram245_run0Rows.map Grid.ofRows
private theorem box12112_19_gram245_run0_eq : (box12112_19_gram243_right.bind (run row12112Orientation.signs 14 0xb273b263b372b321b1a57283b56365825382a1825182b37286328132)) = box12112_19_gram245_run0 := by decide +kernel

private theorem box12112_19_gram245_run : box12112_19_gram243_right.bind (run row12112Orientation.signs 14 0xb273b263b372b321b1a57283b56365825382a1825182b37286328132) = box12112_19_gram245_run0 :=
  box12112_19_gram245_run0_eq

def box12112_19_gram245 : Tree 12 := .close 14 0xb273b263b372b321b1a57283b56365825382a1825182b37286328132
private theorem box12112_19_gram245_checked : box12112_19_gram245.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram243_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram245_run (by decide +kernel)

def box12112_19_gram243 : Tree 12 := .split 46 0xa8b5a285b8738673b563b263b372b83265325386a8b576b3b8738673b563b263b372b8326532538676b3b263b37265325386867376b3b263b3726532b263b372b263b372a0529271b263b3725386b276b16576835063863265326032 2 8 (-127148088925997) box12112_19_gram244 box12112_19_gram245
private theorem box12112_19_gram243_checked : box12112_19_gram243.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram239_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram243_run box12112_19_gram243_left_eq box12112_19_gram243_right_eq box12112_19_gram244_checked box12112_19_gram245_checked

def box12112_19_gram239 : Tree 12 := .split 8 0x81638632867376327283726351322130 3 6 (-18512424242896) box12112_19_gram240 box12112_19_gram243
private theorem box12112_19_gram239_checked : box12112_19_gram239.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram235_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram239_run box12112_19_gram239_left_eq box12112_19_gram239_right_eq box12112_19_gram240_checked box12112_19_gram243_checked

def box12112_19_gram235 : Tree 12 := .split 1 0x8652 2 3 (37340539293347) box12112_19_gram236 box12112_19_gram239
private theorem box12112_19_gram235_checked : box12112_19_gram235.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram207_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram235_run box12112_19_gram235_left_eq box12112_19_gram235_right_eq box12112_19_gram236_checked box12112_19_gram239_checked

def box12112_19_gram207 : Tree 12 := .split 5 0x72635163516265326132 2 8 (-138624396537689) box12112_19_gram208 box12112_19_gram235
theorem box12112_19_gram207_checked : box12112_19_gram207.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram206_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram207_run box12112_19_gram207_left_eq box12112_19_gram207_right_eq box12112_19_gram208_checked box12112_19_gram235_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
