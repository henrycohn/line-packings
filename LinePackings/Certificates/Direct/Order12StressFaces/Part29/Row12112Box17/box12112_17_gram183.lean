module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box17.Bounds

/-! # Gram checks for row 12112 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_17_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram182_left.bind (run row12112Orientation.signs 4 0x5163516265326132))).map Grid.toRows)
private def box12112_17_gram183_run0 : Option (Grid 12) := box12112_17_gram183_run0Rows.map Grid.ofRows
private theorem box12112_17_gram183_run0_eq : (box12112_17_gram182_left.bind (run row12112Orientation.signs 4 0x5163516265326132)) = box12112_17_gram183_run0 := by decide +kernel

private theorem box12112_17_gram183_run : box12112_17_gram182_left.bind (run row12112Orientation.signs 4 0x5163516265326132) = box12112_17_gram183_run0 :=
  box12112_17_gram183_run0_eq

private def box12112_17_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram183_run0 0 0 2 8 (-137985745758452) false).map Grid.toRows)
private def box12112_17_gram183_left : Option (Grid 12) := box12112_17_gram183_leftRows.map Grid.ofRows
private theorem box12112_17_gram183_left_eq : splitChild? row12112Orientation.signs box12112_17_gram183_run0 0 0 2 8 (-137985745758452) false = box12112_17_gram183_left := by decide +kernel

private def box12112_17_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram183_run0 0 0 2 8 (-137985745758452) true).map Grid.toRows)
private def box12112_17_gram183_right : Option (Grid 12) := box12112_17_gram183_rightRows.map Grid.ofRows
private theorem box12112_17_gram183_right_eq : splitChild? row12112Orientation.signs box12112_17_gram183_run0 0 0 2 8 (-137985745758452) true = box12112_17_gram183_right := by decide +kernel

private theorem box12112_17_gram184_run : box12112_17_gram183_left.bind (run row12112Orientation.signs 0 0x0) = box12112_17_gram183_left :=
  run_from_zero row12112Orientation.signs 0 box12112_17_gram183_left

private def box12112_17_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram183_left 0 0 2 3 (36519799600684) false).map Grid.toRows)
private def box12112_17_gram184_left : Option (Grid 12) := box12112_17_gram184_leftRows.map Grid.ofRows
private theorem box12112_17_gram184_left_eq : splitChild? row12112Orientation.signs box12112_17_gram183_left 0 0 2 3 (36519799600684) false = box12112_17_gram184_left := by decide +kernel

private def box12112_17_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram183_left 0 0 2 3 (36519799600684) true).map Grid.toRows)
private def box12112_17_gram184_right : Option (Grid 12) := box12112_17_gram184_rightRows.map Grid.ofRows
private theorem box12112_17_gram184_right_eq : splitChild? row12112Orientation.signs box12112_17_gram183_left 0 0 2 3 (36519799600684) true = box12112_17_gram184_right := by decide +kernel

private def box12112_17_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram184_left.bind (run row12112Orientation.signs 7 0x4210768372838652863265322130))).map Grid.toRows)
private def box12112_17_gram185_run0 : Option (Grid 12) := box12112_17_gram185_run0Rows.map Grid.ofRows
private theorem box12112_17_gram185_run0_eq : (box12112_17_gram184_left.bind (run row12112Orientation.signs 7 0x4210768372838652863265322130)) = box12112_17_gram185_run0 := by decide +kernel

private theorem box12112_17_gram185_run : box12112_17_gram184_left.bind (run row12112Orientation.signs 7 0x4210768372838652863265322130) = box12112_17_gram185_run0 :=
  box12112_17_gram185_run0_eq

private def box12112_17_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram185_run0 0 0 3 6 (-19427885268775) false).map Grid.toRows)
private def box12112_17_gram185_left : Option (Grid 12) := box12112_17_gram185_leftRows.map Grid.ofRows
private theorem box12112_17_gram185_left_eq : splitChild? row12112Orientation.signs box12112_17_gram185_run0 0 0 3 6 (-19427885268775) false = box12112_17_gram185_left := by decide +kernel

private def box12112_17_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram185_run0 0 0 3 6 (-19427885268775) true).map Grid.toRows)
private def box12112_17_gram185_right : Option (Grid 12) := box12112_17_gram185_rightRows.map Grid.ofRows
private theorem box12112_17_gram185_right_eq : splitChild? row12112Orientation.signs box12112_17_gram185_run0 0 0 3 6 (-19427885268775) true = box12112_17_gram185_right := by decide +kernel

private def box12112_17_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram185_left.bind (run row12112Orientation.signs 5 0x72857532756372637632))).map Grid.toRows)
private def box12112_17_gram186_run0 : Option (Grid 12) := box12112_17_gram186_run0Rows.map Grid.ofRows
private theorem box12112_17_gram186_run0_eq : (box12112_17_gram185_left.bind (run row12112Orientation.signs 5 0x72857532756372637632)) = box12112_17_gram186_run0 := by decide +kernel

private theorem box12112_17_gram186_run : box12112_17_gram185_left.bind (run row12112Orientation.signs 5 0x72857532756372637632) = box12112_17_gram186_run0 :=
  box12112_17_gram186_run0_eq

private def box12112_17_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram186_run0 0 0 2 8 (-149506922515528) false).map Grid.toRows)
private def box12112_17_gram186_left : Option (Grid 12) := box12112_17_gram186_leftRows.map Grid.ofRows
private theorem box12112_17_gram186_left_eq : splitChild? row12112Orientation.signs box12112_17_gram186_run0 0 0 2 8 (-149506922515528) false = box12112_17_gram186_left := by decide +kernel

private def box12112_17_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram186_run0 0 0 2 8 (-149506922515528) true).map Grid.toRows)
private def box12112_17_gram186_right : Option (Grid 12) := box12112_17_gram186_rightRows.map Grid.ofRows
private theorem box12112_17_gram186_right_eq : splitChild? row12112Orientation.signs box12112_17_gram186_run0 0 0 2 8 (-149506922515528) true = box12112_17_gram186_right := by decide +kernel

private theorem box12112_17_gram187_run : box12112_17_gram186_left.bind (run row12112Orientation.signs 0 0x0) = box12112_17_gram186_left :=
  run_from_zero row12112Orientation.signs 0 box12112_17_gram186_left

private def box12112_17_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram186_left 0 0 2 3 (29646888894187) false).map Grid.toRows)
private def box12112_17_gram187_left : Option (Grid 12) := box12112_17_gram187_leftRows.map Grid.ofRows
private theorem box12112_17_gram187_left_eq : splitChild? row12112Orientation.signs box12112_17_gram186_left 0 0 2 3 (29646888894187) false = box12112_17_gram187_left := by decide +kernel

private def box12112_17_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram186_left 0 0 2 3 (29646888894187) true).map Grid.toRows)
private def box12112_17_gram187_right : Option (Grid 12) := box12112_17_gram187_rightRows.map Grid.ofRows
private theorem box12112_17_gram187_right_eq : splitChild? row12112Orientation.signs box12112_17_gram186_left 0 0 2 3 (29646888894187) true = box12112_17_gram187_right := by decide +kernel

private def box12112_17_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram187_left.bind (run row12112Orientation.signs 32 0xb194b983b972b372b832b432b13242b1b4514251431054ba51bab1a5b263b3729362b532b432b1324251405154bab563b263b372a194b263b3729172653271325132927142109286b276b165768372835163538286326532613250322130))).map Grid.toRows)
private def box12112_17_gram188_run0 : Option (Grid 12) := box12112_17_gram188_run0Rows.map Grid.ofRows
private theorem box12112_17_gram188_run0_eq : (box12112_17_gram187_left.bind (run row12112Orientation.signs 32 0xb194b983b972b372b832b432b13242b1b4514251431054ba51bab1a5b263b3729362b532b432b1324251405154bab563b263b372a194b263b3729172653271325132927142109286b276b165768372835163538286326532613250322130)) = box12112_17_gram188_run0 := by decide +kernel

private def box12112_17_gram188_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram188_run0.bind (run row12112Orientation.signs 15 0xb194b983b972b372b832b432b13242b1b4514251431054ba51bab1a5b263))).map Grid.toRows)
private def box12112_17_gram188_run32 : Option (Grid 12) := box12112_17_gram188_run32Rows.map Grid.ofRows
private theorem box12112_17_gram188_run32_eq : (box12112_17_gram188_run0.bind (run row12112Orientation.signs 15 0xb194b983b972b372b832b432b13242b1b4514251431054ba51bab1a5b263)) = box12112_17_gram188_run32 := by decide +kernel

private theorem box12112_17_gram188_run : box12112_17_gram187_left.bind (run row12112Orientation.signs 47 0xb194b983b972b372b832b432b13242b1b4514251431054ba51bab1a5b263b3729362b532b432b1324251405154bab563b263b372a194b263b3729172653271325132927142109286b276b165768372835163538286326532613250322130) = box12112_17_gram188_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0xb194b983b972b372b832b432b13242b1b4514251431054ba51bab1a5b263b3729362b532b432b1324251405154bab563b263b372a194b263b3729172653271325132927142109286b276b165768372835163538286326532613250322130 box12112_17_gram188_run0_eq (box12112_17_gram188_run32_eq)

def box12112_17_gram188 : Tree 12 := .close 47 0xb194b983b972b372b832b432b13242b1b4514251431054ba51bab1a5b263b3729362b532b432b1324251405154bab563b263b372a194b263b3729172653271325132927142109286b276b165768372835163538286326532613250322130
private theorem box12112_17_gram188_checked : box12112_17_gram188.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram187_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram188_run (by decide +kernel)

private def box12112_17_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram187_right.bind (run row12112Orientation.signs 25 0x6194648164808491408140314398918393628491927181969286728391839362815286328132713261325132603292712130))).map Grid.toRows)
private def box12112_17_gram189_run0 : Option (Grid 12) := box12112_17_gram189_run0Rows.map Grid.ofRows
private theorem box12112_17_gram189_run0_eq : (box12112_17_gram187_right.bind (run row12112Orientation.signs 25 0x6194648164808491408140314398918393628491927181969286728391839362815286328132713261325132603292712130)) = box12112_17_gram189_run0 := by decide +kernel

private theorem box12112_17_gram189_run : box12112_17_gram187_right.bind (run row12112Orientation.signs 25 0x6194648164808491408140314398918393628491927181969286728391839362815286328132713261325132603292712130) = box12112_17_gram189_run0 :=
  box12112_17_gram189_run0_eq

def box12112_17_gram189 : Tree 12 := .close 25 0x6194648164808491408140314398918393628491927181969286728391839362815286328132713261325132603292712130
private theorem box12112_17_gram189_checked : box12112_17_gram189.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram187_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram189_run (by decide +kernel)

def box12112_17_gram187 : Tree 12 := .split 0 0x0 2 3 (29646888894187) box12112_17_gram188 box12112_17_gram189
private theorem box12112_17_gram187_checked : box12112_17_gram187.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram186_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram187_run box12112_17_gram187_left_eq box12112_17_gram187_right_eq box12112_17_gram188_checked box12112_17_gram189_checked

private def box12112_17_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram186_right.bind (run row12112Orientation.signs 21 0xa2b8b873b263b372b832a8b5a285b873b563b263b372b832b263b372b276b16576837283816353828632))).map Grid.toRows)
private def box12112_17_gram190_run0 : Option (Grid 12) := box12112_17_gram190_run0Rows.map Grid.ofRows
private theorem box12112_17_gram190_run0_eq : (box12112_17_gram186_right.bind (run row12112Orientation.signs 21 0xa2b8b873b263b372b832a8b5a285b873b563b263b372b832b263b372b276b16576837283816353828632)) = box12112_17_gram190_run0 := by decide +kernel

private theorem box12112_17_gram190_run : box12112_17_gram186_right.bind (run row12112Orientation.signs 21 0xa2b8b873b263b372b832a8b5a285b873b563b263b372b832b263b372b276b16576837283816353828632) = box12112_17_gram190_run0 :=
  box12112_17_gram190_run0_eq

private def box12112_17_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram190_run0 0 0 2 3 (29646888894187) false).map Grid.toRows)
private def box12112_17_gram190_left : Option (Grid 12) := box12112_17_gram190_leftRows.map Grid.ofRows
private theorem box12112_17_gram190_left_eq : splitChild? row12112Orientation.signs box12112_17_gram190_run0 0 0 2 3 (29646888894187) false = box12112_17_gram190_left := by decide +kernel

private def box12112_17_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram190_run0 0 0 2 3 (29646888894187) true).map Grid.toRows)
private def box12112_17_gram190_right : Option (Grid 12) := box12112_17_gram190_rightRows.map Grid.ofRows
private theorem box12112_17_gram190_right_eq : splitChild? row12112Orientation.signs box12112_17_gram190_run0 0 0 2 3 (29646888894187) true = box12112_17_gram190_right := by decide +kernel

private def box12112_17_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram190_left.bind (run row12112Orientation.signs 16 0x51baa1b8a8b5b1a5b873b56351635382a182b372b8326532b132813261322130))).map Grid.toRows)
private def box12112_17_gram191_run0 : Option (Grid 12) := box12112_17_gram191_run0Rows.map Grid.ofRows
private theorem box12112_17_gram191_run0_eq : (box12112_17_gram190_left.bind (run row12112Orientation.signs 16 0x51baa1b8a8b5b1a5b873b56351635382a182b372b8326532b132813261322130)) = box12112_17_gram191_run0 := by decide +kernel

private theorem box12112_17_gram191_run : box12112_17_gram190_left.bind (run row12112Orientation.signs 16 0x51baa1b8a8b5b1a5b873b56351635382a182b372b8326532b132813261322130) = box12112_17_gram191_run0 :=
  box12112_17_gram191_run0_eq

def box12112_17_gram191 : Tree 12 := .close 16 0x51baa1b8a8b5b1a5b873b56351635382a182b372b8326532b132813261322130
private theorem box12112_17_gram191_checked : box12112_17_gram191.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram190_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram191_run (by decide +kernel)

private def box12112_17_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram190_right.bind (run row12112Orientation.signs 7 0xb1a5a182b532b132813251322130))).map Grid.toRows)
private def box12112_17_gram192_run0 : Option (Grid 12) := box12112_17_gram192_run0Rows.map Grid.ofRows
private theorem box12112_17_gram192_run0_eq : (box12112_17_gram190_right.bind (run row12112Orientation.signs 7 0xb1a5a182b532b132813251322130)) = box12112_17_gram192_run0 := by decide +kernel

private theorem box12112_17_gram192_run : box12112_17_gram190_right.bind (run row12112Orientation.signs 7 0xb1a5a182b532b132813251322130) = box12112_17_gram192_run0 :=
  box12112_17_gram192_run0_eq

def box12112_17_gram192 : Tree 12 := .close 7 0xb1a5a182b532b132813251322130
private theorem box12112_17_gram192_checked : box12112_17_gram192.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram190_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram192_run (by decide +kernel)

def box12112_17_gram190 : Tree 12 := .split 21 0xa2b8b873b263b372b832a8b5a285b873b563b263b372b832b263b372b276b16576837283816353828632 2 3 (29646888894187) box12112_17_gram191 box12112_17_gram192
private theorem box12112_17_gram190_checked : box12112_17_gram190.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram186_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram190_run box12112_17_gram190_left_eq box12112_17_gram190_right_eq box12112_17_gram191_checked box12112_17_gram192_checked

def box12112_17_gram186 : Tree 12 := .split 5 0x72857532756372637632 2 8 (-149506922515528) box12112_17_gram187 box12112_17_gram190
private theorem box12112_17_gram186_checked : box12112_17_gram186.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram185_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram186_run box12112_17_gram186_left_eq box12112_17_gram186_right_eq box12112_17_gram187_checked box12112_17_gram190_checked

private def box12112_17_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram185_right.bind (run row12112Orientation.signs 6 0x728575327285756365326132))).map Grid.toRows)
private def box12112_17_gram193_run0 : Option (Grid 12) := box12112_17_gram193_run0Rows.map Grid.ofRows
private theorem box12112_17_gram193_run0_eq : (box12112_17_gram185_right.bind (run row12112Orientation.signs 6 0x728575327285756365326132)) = box12112_17_gram193_run0 := by decide +kernel

private theorem box12112_17_gram193_run : box12112_17_gram185_right.bind (run row12112Orientation.signs 6 0x728575327285756365326132) = box12112_17_gram193_run0 :=
  box12112_17_gram193_run0_eq

private def box12112_17_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram193_run0 0 0 2 8 (-149506922515528) false).map Grid.toRows)
private def box12112_17_gram193_left : Option (Grid 12) := box12112_17_gram193_leftRows.map Grid.ofRows
private theorem box12112_17_gram193_left_eq : splitChild? row12112Orientation.signs box12112_17_gram193_run0 0 0 2 8 (-149506922515528) false = box12112_17_gram193_left := by decide +kernel

private def box12112_17_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram193_run0 0 0 2 8 (-149506922515528) true).map Grid.toRows)
private def box12112_17_gram193_right : Option (Grid 12) := box12112_17_gram193_rightRows.map Grid.ofRows
private theorem box12112_17_gram193_right_eq : splitChild? row12112Orientation.signs box12112_17_gram193_run0 0 0 2 8 (-149506922515528) true = box12112_17_gram193_right := by decide +kernel

private def box12112_17_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram193_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_17_gram194_run0 : Option (Grid 12) := box12112_17_gram194_run0Rows.map Grid.ofRows
private theorem box12112_17_gram194_run0_eq : (box12112_17_gram193_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_17_gram194_run0 := by decide +kernel

private theorem box12112_17_gram194_run : box12112_17_gram193_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_17_gram194_run0 :=
  box12112_17_gram194_run0_eq

private def box12112_17_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram194_run0 0 0 2 3 (29646888894187) false).map Grid.toRows)
private def box12112_17_gram194_left : Option (Grid 12) := box12112_17_gram194_leftRows.map Grid.ofRows
private theorem box12112_17_gram194_left_eq : splitChild? row12112Orientation.signs box12112_17_gram194_run0 0 0 2 3 (29646888894187) false = box12112_17_gram194_left := by decide +kernel

private def box12112_17_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram194_run0 0 0 2 3 (29646888894187) true).map Grid.toRows)
private def box12112_17_gram194_right : Option (Grid 12) := box12112_17_gram194_rightRows.map Grid.ofRows
private theorem box12112_17_gram194_right_eq : splitChild? row12112Orientation.signs box12112_17_gram194_run0 0 0 2 3 (29646888894187) true = box12112_17_gram194_right := by decide +kernel

private def box12112_17_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram194_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b194b983b972a172b832b432b1324251431054baa7b5a2859365b563b263b372b4324251405154bab563b263b163b372917275326532813271325132421095869286b27676837283816351635382863250322130))).map Grid.toRows)
private def box12112_17_gram195_run0 : Option (Grid 12) := box12112_17_gram195_run0Rows.map Grid.ofRows
private theorem box12112_17_gram195_run0_eq : (box12112_17_gram194_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b194b983b972a172b832b432b1324251431054baa7b5a2859365b563b263b372b4324251405154bab563b263b163b372917275326532813271325132421095869286b27676837283816351635382863250322130)) = box12112_17_gram195_run0 := by decide +kernel

private def box12112_17_gram195_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram195_run0.bind (run row12112Orientation.signs 13 0x51baa1b8a8b5b194b983b972a172b832b432b1324251431054ba))).map Grid.toRows)
private def box12112_17_gram195_run32 : Option (Grid 12) := box12112_17_gram195_run32Rows.map Grid.ofRows
private theorem box12112_17_gram195_run32_eq : (box12112_17_gram195_run0.bind (run row12112Orientation.signs 13 0x51baa1b8a8b5b194b983b972a172b832b432b1324251431054ba)) = box12112_17_gram195_run32 := by decide +kernel

private theorem box12112_17_gram195_run : box12112_17_gram194_left.bind (run row12112Orientation.signs 45 0x51baa1b8a8b5b194b983b972a172b832b432b1324251431054baa7b5a2859365b563b263b372b4324251405154bab563b263b163b372917275326532813271325132421095869286b27676837283816351635382863250322130) = box12112_17_gram195_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0x51baa1b8a8b5b194b983b972a172b832b432b1324251431054baa7b5a2859365b563b263b372b4324251405154bab563b263b163b372917275326532813271325132421095869286b27676837283816351635382863250322130 box12112_17_gram195_run0_eq (box12112_17_gram195_run32_eq)

def box12112_17_gram195 : Tree 12 := .close 45 0x51baa1b8a8b5b194b983b972a172b832b432b1324251431054baa7b5a2859365b563b263b372b4324251405154bab563b263b163b372917275326532813271325132421095869286b27676837283816351635382863250322130
private theorem box12112_17_gram195_checked : box12112_17_gram195.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram194_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram195_run (by decide +kernel)

private def box12112_17_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram194_right.bind (run row12112Orientation.signs 31 0x51baa1b7b1a5b563b372a172b132a251a721b263b163b372a172a251b263b372a1727132a251b276a1947283918393627632653281326132513292712130))).map Grid.toRows)
private def box12112_17_gram196_run0 : Option (Grid 12) := box12112_17_gram196_run0Rows.map Grid.ofRows
private theorem box12112_17_gram196_run0_eq : (box12112_17_gram194_right.bind (run row12112Orientation.signs 31 0x51baa1b7b1a5b563b372a172b132a251a721b263b163b372a172a251b263b372a1727132a251b276a1947283918393627632653281326132513292712130)) = box12112_17_gram196_run0 := by decide +kernel

private theorem box12112_17_gram196_run : box12112_17_gram194_right.bind (run row12112Orientation.signs 31 0x51baa1b7b1a5b563b372a172b132a251a721b263b163b372a172a251b263b372a1727132a251b276a1947283918393627632653281326132513292712130) = box12112_17_gram196_run0 :=
  box12112_17_gram196_run0_eq

def box12112_17_gram196 : Tree 12 := .close 31 0x51baa1b7b1a5b563b372a172b132a251a721b263b163b372a172a251b263b372a1727132a251b276a1947283918393627632653281326132513292712130
private theorem box12112_17_gram196_checked : box12112_17_gram196.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram194_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram196_run (by decide +kernel)

def box12112_17_gram194 : Tree 12 := .split 1 0x7283 2 3 (29646888894187) box12112_17_gram195 box12112_17_gram196
private theorem box12112_17_gram194_checked : box12112_17_gram194.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram193_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram194_run box12112_17_gram194_left_eq box12112_17_gram194_right_eq box12112_17_gram195_checked box12112_17_gram196_checked

private def box12112_17_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram193_right.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a4b873b372a152b832b432b132425154ba42a5b4325132425154baa2b85386a8b5b873b563b2635163b372b832b263b372b263b163b37265328132b27676837283816353828632))).map Grid.toRows)
private def box12112_17_gram197_run0 : Option (Grid 12) := box12112_17_gram197_run0Rows.map Grid.ofRows
private theorem box12112_17_gram197_run0_eq : (box12112_17_gram193_right.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a4b873b372a152b832b432b132425154ba42a5b4325132425154baa2b85386a8b5b873b563b2635163b372b832b263b372b263b163b37265328132b27676837283816353828632)) = box12112_17_gram197_run0 := by decide +kernel

private def box12112_17_gram197_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram197_run0.bind (run row12112Orientation.signs 7 0x51baa1b8a8b5b1a4b873b372a152))).map Grid.toRows)
private def box12112_17_gram197_run32 : Option (Grid 12) := box12112_17_gram197_run32Rows.map Grid.ofRows
private theorem box12112_17_gram197_run32_eq : (box12112_17_gram197_run0.bind (run row12112Orientation.signs 7 0x51baa1b8a8b5b1a4b873b372a152)) = box12112_17_gram197_run32 := by decide +kernel

private theorem box12112_17_gram197_run : box12112_17_gram193_right.bind (run row12112Orientation.signs 39 0x51baa1b8a8b5b1a4b873b372a152b832b432b132425154ba42a5b4325132425154baa2b85386a8b5b873b563b2635163b372b832b263b372b263b163b37265328132b27676837283816353828632) = box12112_17_gram197_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0x51baa1b8a8b5b1a4b873b372a152b832b432b132425154ba42a5b4325132425154baa2b85386a8b5b873b563b2635163b372b832b263b372b263b163b37265328132b27676837283816353828632 box12112_17_gram197_run0_eq (box12112_17_gram197_run32_eq)

def box12112_17_gram197 : Tree 12 := .close 39 0x51baa1b8a8b5b1a4b873b372a152b832b432b132425154ba42a5b4325132425154baa2b85386a8b5b873b563b2635163b372b832b263b372b263b163b37265328132b27676837283816353828632
private theorem box12112_17_gram197_checked : box12112_17_gram197.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram193_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram197_run (by decide +kernel)

def box12112_17_gram193 : Tree 12 := .split 6 0x728575327285756365326132 2 8 (-149506922515528) box12112_17_gram194 box12112_17_gram197
private theorem box12112_17_gram193_checked : box12112_17_gram193.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram185_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram193_run box12112_17_gram193_left_eq box12112_17_gram193_right_eq box12112_17_gram194_checked box12112_17_gram197_checked

def box12112_17_gram185 : Tree 12 := .split 7 0x4210768372838652863265322130 3 6 (-19427885268775) box12112_17_gram186 box12112_17_gram193
private theorem box12112_17_gram185_checked : box12112_17_gram185.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram184_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram185_run box12112_17_gram185_left_eq box12112_17_gram185_right_eq box12112_17_gram186_checked box12112_17_gram193_checked

private def box12112_17_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram184_right.bind (run row12112Orientation.signs 11 0x71329271728575327285753275217283726351322130))).map Grid.toRows)
private def box12112_17_gram198_run0 : Option (Grid 12) := box12112_17_gram198_run0Rows.map Grid.ofRows
private theorem box12112_17_gram198_run0_eq : (box12112_17_gram184_right.bind (run row12112Orientation.signs 11 0x71329271728575327285753275217283726351322130)) = box12112_17_gram198_run0 := by decide +kernel

private theorem box12112_17_gram198_run : box12112_17_gram184_right.bind (run row12112Orientation.signs 11 0x71329271728575327285753275217283726351322130) = box12112_17_gram198_run0 :=
  box12112_17_gram198_run0_eq

private def box12112_17_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram198_run0 0 0 3 6 (-19427885268775) false).map Grid.toRows)
private def box12112_17_gram198_left : Option (Grid 12) := box12112_17_gram198_leftRows.map Grid.ofRows
private theorem box12112_17_gram198_left_eq : splitChild? row12112Orientation.signs box12112_17_gram198_run0 0 0 3 6 (-19427885268775) false = box12112_17_gram198_left := by decide +kernel

private def box12112_17_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram198_run0 0 0 3 6 (-19427885268775) true).map Grid.toRows)
private def box12112_17_gram198_right : Option (Grid 12) := box12112_17_gram198_rightRows.map Grid.ofRows
private theorem box12112_17_gram198_right_eq : splitChild? row12112Orientation.signs box12112_17_gram198_run0 0 0 3 6 (-19427885268775) true = box12112_17_gram198_right := by decide +kernel

private def box12112_17_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram198_left.bind (run row12112Orientation.signs 6 0xb16586735063936261326032))).map Grid.toRows)
private def box12112_17_gram199_run0 : Option (Grid 12) := box12112_17_gram199_run0Rows.map Grid.ofRows
private theorem box12112_17_gram199_run0_eq : (box12112_17_gram198_left.bind (run row12112Orientation.signs 6 0xb16586735063936261326032)) = box12112_17_gram199_run0 := by decide +kernel

private theorem box12112_17_gram199_run : box12112_17_gram198_left.bind (run row12112Orientation.signs 6 0xb16586735063936261326032) = box12112_17_gram199_run0 :=
  box12112_17_gram199_run0_eq

private def box12112_17_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram199_run0 0 0 2 8 (-149506922515528) false).map Grid.toRows)
private def box12112_17_gram199_left : Option (Grid 12) := box12112_17_gram199_leftRows.map Grid.ofRows
private theorem box12112_17_gram199_left_eq : splitChild? row12112Orientation.signs box12112_17_gram199_run0 0 0 2 8 (-149506922515528) false = box12112_17_gram199_left := by decide +kernel

private def box12112_17_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram199_run0 0 0 2 8 (-149506922515528) true).map Grid.toRows)
private def box12112_17_gram199_right : Option (Grid 12) := box12112_17_gram199_rightRows.map Grid.ofRows
private theorem box12112_17_gram199_right_eq : splitChild? row12112Orientation.signs box12112_17_gram199_run0 0 0 2 8 (-149506922515528) true = box12112_17_gram199_right := by decide +kernel

private def box12112_17_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram199_left.bind (run row12112Orientation.signs 11 0x61988196816386929172927192867283918386328132))).map Grid.toRows)
private def box12112_17_gram200_run0 : Option (Grid 12) := box12112_17_gram200_run0Rows.map Grid.ofRows
private theorem box12112_17_gram200_run0_eq : (box12112_17_gram199_left.bind (run row12112Orientation.signs 11 0x61988196816386929172927192867283918386328132)) = box12112_17_gram200_run0 := by decide +kernel

private theorem box12112_17_gram200_run : box12112_17_gram199_left.bind (run row12112Orientation.signs 11 0x61988196816386929172927192867283918386328132) = box12112_17_gram200_run0 :=
  box12112_17_gram200_run0_eq

def box12112_17_gram200 : Tree 12 := .close 11 0x61988196816386929172927192867283918386328132
private theorem box12112_17_gram200_checked : box12112_17_gram200.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram199_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram200_run (by decide +kernel)

private def box12112_17_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram199_right.bind (run row12112Orientation.signs 7 0x9071906270329183508286528132))).map Grid.toRows)
private def box12112_17_gram201_run0 : Option (Grid 12) := box12112_17_gram201_run0Rows.map Grid.ofRows
private theorem box12112_17_gram201_run0_eq : (box12112_17_gram199_right.bind (run row12112Orientation.signs 7 0x9071906270329183508286528132)) = box12112_17_gram201_run0 := by decide +kernel

private theorem box12112_17_gram201_run : box12112_17_gram199_right.bind (run row12112Orientation.signs 7 0x9071906270329183508286528132) = box12112_17_gram201_run0 :=
  box12112_17_gram201_run0_eq

private def box12112_17_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram201_run0 0 0 2 3 (43392710307181) false).map Grid.toRows)
private def box12112_17_gram201_left : Option (Grid 12) := box12112_17_gram201_leftRows.map Grid.ofRows
private theorem box12112_17_gram201_left_eq : splitChild? row12112Orientation.signs box12112_17_gram201_run0 0 0 2 3 (43392710307181) false = box12112_17_gram201_left := by decide +kernel

private def box12112_17_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram201_run0 0 0 2 3 (43392710307181) true).map Grid.toRows)
private def box12112_17_gram201_right : Option (Grid 12) := box12112_17_gram201_rightRows.map Grid.ofRows
private theorem box12112_17_gram201_right_eq : splitChild? row12112Orientation.signs box12112_17_gram201_run0 0 0 2 3 (43392710307181) true = box12112_17_gram201_right := by decide +kernel

private def box12112_17_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram201_left.bind (run row12112Orientation.signs 17 0x21b7b1a5b563b263b37271325132b276a19476837283918353829362863265322130))).map Grid.toRows)
private def box12112_17_gram202_run0 : Option (Grid 12) := box12112_17_gram202_run0Rows.map Grid.ofRows
private theorem box12112_17_gram202_run0_eq : (box12112_17_gram201_left.bind (run row12112Orientation.signs 17 0x21b7b1a5b563b263b37271325132b276a19476837283918353829362863265322130)) = box12112_17_gram202_run0 := by decide +kernel

private theorem box12112_17_gram202_run : box12112_17_gram201_left.bind (run row12112Orientation.signs 17 0x21b7b1a5b563b263b37271325132b276a19476837283918353829362863265322130) = box12112_17_gram202_run0 :=
  box12112_17_gram202_run0_eq

def box12112_17_gram202 : Tree 12 := .close 17 0x21b7b1a5b563b263b37271325132b276a19476837283918353829362863265322130
private theorem box12112_17_gram202_checked : box12112_17_gram202.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram201_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram202_run (by decide +kernel)

private def box12112_17_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram201_right.bind (run row12112Orientation.signs 23 0x84918461869081206198829681969286906591839582936286528152805286326532813261326032503292712130))).map Grid.toRows)
private def box12112_17_gram203_run0 : Option (Grid 12) := box12112_17_gram203_run0Rows.map Grid.ofRows
private theorem box12112_17_gram203_run0_eq : (box12112_17_gram201_right.bind (run row12112Orientation.signs 23 0x84918461869081206198829681969286906591839582936286528152805286326532813261326032503292712130)) = box12112_17_gram203_run0 := by decide +kernel

private theorem box12112_17_gram203_run : box12112_17_gram201_right.bind (run row12112Orientation.signs 23 0x84918461869081206198829681969286906591839582936286528152805286326532813261326032503292712130) = box12112_17_gram203_run0 :=
  box12112_17_gram203_run0_eq

def box12112_17_gram203 : Tree 12 := .close 23 0x84918461869081206198829681969286906591839582936286528152805286326532813261326032503292712130
private theorem box12112_17_gram203_checked : box12112_17_gram203.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram201_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram203_run (by decide +kernel)

def box12112_17_gram201 : Tree 12 := .split 7 0x9071906270329183508286528132 2 3 (43392710307181) box12112_17_gram202 box12112_17_gram203
private theorem box12112_17_gram201_checked : box12112_17_gram201.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram199_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram201_run box12112_17_gram201_left_eq box12112_17_gram201_right_eq box12112_17_gram202_checked box12112_17_gram203_checked

def box12112_17_gram199 : Tree 12 := .split 6 0xb16586735063936261326032 2 8 (-149506922515528) box12112_17_gram200 box12112_17_gram201
private theorem box12112_17_gram199_checked : box12112_17_gram199.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram198_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram199_run box12112_17_gram199_left_eq box12112_17_gram199_right_eq box12112_17_gram200_checked box12112_17_gram201_checked

private def box12112_17_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram198_right.bind (run row12112Orientation.signs 6 0xb16593628652653261326032))).map Grid.toRows)
private def box12112_17_gram204_run0 : Option (Grid 12) := box12112_17_gram204_run0Rows.map Grid.ofRows
private theorem box12112_17_gram204_run0_eq : (box12112_17_gram198_right.bind (run row12112Orientation.signs 6 0xb16593628652653261326032)) = box12112_17_gram204_run0 := by decide +kernel

private theorem box12112_17_gram204_run : box12112_17_gram198_right.bind (run row12112Orientation.signs 6 0xb16593628652653261326032) = box12112_17_gram204_run0 :=
  box12112_17_gram204_run0_eq

private def box12112_17_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram204_run0 0 0 2 8 (-149506922515528) false).map Grid.toRows)
private def box12112_17_gram204_left : Option (Grid 12) := box12112_17_gram204_leftRows.map Grid.ofRows
private theorem box12112_17_gram204_left_eq : splitChild? row12112Orientation.signs box12112_17_gram204_run0 0 0 2 8 (-149506922515528) false = box12112_17_gram204_left := by decide +kernel

private def box12112_17_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram204_run0 0 0 2 8 (-149506922515528) true).map Grid.toRows)
private def box12112_17_gram204_right : Option (Grid 12) := box12112_17_gram204_rightRows.map Grid.ofRows
private theorem box12112_17_gram204_right_eq : splitChild? row12112Orientation.signs box12112_17_gram204_run0 0 0 2 8 (-149506922515528) true = box12112_17_gram204_right := by decide +kernel

private def box12112_17_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram204_left.bind (run row12112Orientation.signs 32 0x986292718641869064806198819690867183869284914081927190716198819692867285906591838692958293627032849192719071752192867285728391835082815286328132))).map Grid.toRows)
private def box12112_17_gram205_run0 : Option (Grid 12) := box12112_17_gram205_run0Rows.map Grid.ofRows
private theorem box12112_17_gram205_run0_eq : (box12112_17_gram204_left.bind (run row12112Orientation.signs 32 0x986292718641869064806198819690867183869284914081927190716198819692867285906591838692958293627032849192719071752192867285728391835082815286328132)) = box12112_17_gram205_run0 := by decide +kernel

private def box12112_17_gram205_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram205_run0.bind (run row12112Orientation.signs 4 0x9862927186418690))).map Grid.toRows)
private def box12112_17_gram205_run32 : Option (Grid 12) := box12112_17_gram205_run32Rows.map Grid.ofRows
private theorem box12112_17_gram205_run32_eq : (box12112_17_gram205_run0.bind (run row12112Orientation.signs 4 0x9862927186418690)) = box12112_17_gram205_run32 := by decide +kernel

private theorem box12112_17_gram205_run : box12112_17_gram204_left.bind (run row12112Orientation.signs 36 0x986292718641869064806198819690867183869284914081927190716198819692867285906591838692958293627032849192719071752192867285728391835082815286328132) = box12112_17_gram205_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x986292718641869064806198819690867183869284914081927190716198819692867285906591838692958293627032849192719071752192867285728391835082815286328132 box12112_17_gram205_run0_eq (box12112_17_gram205_run32_eq)

def box12112_17_gram205 : Tree 12 := .close 36 0x986292718641869064806198819690867183869284914081927190716198819692867285906591838692958293627032849192719071752192867285728391835082815286328132
private theorem box12112_17_gram205_checked : box12112_17_gram205.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram204_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram205_run (by decide +kernel)

private def box12112_17_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram204_right.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_17_gram206_run0 : Option (Grid 12) := box12112_17_gram206_run0Rows.map Grid.ofRows
private theorem box12112_17_gram206_run0_eq : (box12112_17_gram204_right.bind (run row12112Orientation.signs 1 0x8652)) = box12112_17_gram206_run0 := by decide +kernel

private theorem box12112_17_gram206_run : box12112_17_gram204_right.bind (run row12112Orientation.signs 1 0x8652) = box12112_17_gram206_run0 :=
  box12112_17_gram206_run0_eq

private def box12112_17_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram206_run0 0 0 2 3 (43392710307181) false).map Grid.toRows)
private def box12112_17_gram206_left : Option (Grid 12) := box12112_17_gram206_leftRows.map Grid.ofRows
private theorem box12112_17_gram206_left_eq : splitChild? row12112Orientation.signs box12112_17_gram206_run0 0 0 2 3 (43392710307181) false = box12112_17_gram206_left := by decide +kernel

private def box12112_17_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram206_run0 0 0 2 3 (43392710307181) true).map Grid.toRows)
private def box12112_17_gram206_right : Option (Grid 12) := box12112_17_gram206_rightRows.map Grid.ofRows
private theorem box12112_17_gram206_right_eq : splitChild? row12112Orientation.signs box12112_17_gram206_run0 0 0 2 3 (43392710307181) true = box12112_17_gram206_right := by decide +kernel

private def box12112_17_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram206_left.bind (run row12112Orientation.signs 19 0x71b6b1a5b563b372b172653271325132b276a194768372839183538293628632813261322130))).map Grid.toRows)
private def box12112_17_gram207_run0 : Option (Grid 12) := box12112_17_gram207_run0Rows.map Grid.ofRows
private theorem box12112_17_gram207_run0_eq : (box12112_17_gram206_left.bind (run row12112Orientation.signs 19 0x71b6b1a5b563b372b172653271325132b276a194768372839183538293628632813261322130)) = box12112_17_gram207_run0 := by decide +kernel

private theorem box12112_17_gram207_run : box12112_17_gram206_left.bind (run row12112Orientation.signs 19 0x71b6b1a5b563b372b172653271325132b276a194768372839183538293628632813261322130) = box12112_17_gram207_run0 :=
  box12112_17_gram207_run0_eq

def box12112_17_gram207 : Tree 12 := .close 19 0x71b6b1a5b563b372b172653271325132b276a194768372839183538293628632813261322130
private theorem box12112_17_gram207_checked : box12112_17_gram207.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram206_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram207_run (by decide +kernel)

private def box12112_17_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram206_right.bind (run row12112Orientation.signs 27 0x864186906198819690869065869295828491927190718031819692869065728391837063815286327632813261325132603250322130))).map Grid.toRows)
private def box12112_17_gram208_run0 : Option (Grid 12) := box12112_17_gram208_run0Rows.map Grid.ofRows
private theorem box12112_17_gram208_run0_eq : (box12112_17_gram206_right.bind (run row12112Orientation.signs 27 0x864186906198819690869065869295828491927190718031819692869065728391837063815286327632813261325132603250322130)) = box12112_17_gram208_run0 := by decide +kernel

private theorem box12112_17_gram208_run : box12112_17_gram206_right.bind (run row12112Orientation.signs 27 0x864186906198819690869065869295828491927190718031819692869065728391837063815286327632813261325132603250322130) = box12112_17_gram208_run0 :=
  box12112_17_gram208_run0_eq

def box12112_17_gram208 : Tree 12 := .close 27 0x864186906198819690869065869295828491927190718031819692869065728391837063815286327632813261325132603250322130
private theorem box12112_17_gram208_checked : box12112_17_gram208.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram206_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram208_run (by decide +kernel)

def box12112_17_gram206 : Tree 12 := .split 1 0x8652 2 3 (43392710307181) box12112_17_gram207 box12112_17_gram208
private theorem box12112_17_gram206_checked : box12112_17_gram206.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram204_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram206_run box12112_17_gram206_left_eq box12112_17_gram206_right_eq box12112_17_gram207_checked box12112_17_gram208_checked

def box12112_17_gram204 : Tree 12 := .split 6 0xb16593628652653261326032 2 8 (-149506922515528) box12112_17_gram205 box12112_17_gram206
private theorem box12112_17_gram204_checked : box12112_17_gram204.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram198_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram204_run box12112_17_gram204_left_eq box12112_17_gram204_right_eq box12112_17_gram205_checked box12112_17_gram206_checked

def box12112_17_gram198 : Tree 12 := .split 11 0x71329271728575327285753275217283726351322130 3 6 (-19427885268775) box12112_17_gram199 box12112_17_gram204
private theorem box12112_17_gram198_checked : box12112_17_gram198.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram184_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram198_run box12112_17_gram198_left_eq box12112_17_gram198_right_eq box12112_17_gram199_checked box12112_17_gram204_checked

def box12112_17_gram184 : Tree 12 := .split 0 0x0 2 3 (36519799600684) box12112_17_gram185 box12112_17_gram198
private theorem box12112_17_gram184_checked : box12112_17_gram184.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram183_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram184_run box12112_17_gram184_left_eq box12112_17_gram184_right_eq box12112_17_gram185_checked box12112_17_gram198_checked

private def box12112_17_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram183_right.bind (run row12112Orientation.signs 2 0x72638652))).map Grid.toRows)
private def box12112_17_gram209_run0 : Option (Grid 12) := box12112_17_gram209_run0Rows.map Grid.ofRows
private theorem box12112_17_gram209_run0_eq : (box12112_17_gram183_right.bind (run row12112Orientation.signs 2 0x72638652)) = box12112_17_gram209_run0 := by decide +kernel

private theorem box12112_17_gram209_run : box12112_17_gram183_right.bind (run row12112Orientation.signs 2 0x72638652) = box12112_17_gram209_run0 :=
  box12112_17_gram209_run0_eq

private def box12112_17_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram209_run0 0 0 2 3 (36519799600684) false).map Grid.toRows)
private def box12112_17_gram209_left : Option (Grid 12) := box12112_17_gram209_leftRows.map Grid.ofRows
private theorem box12112_17_gram209_left_eq : splitChild? row12112Orientation.signs box12112_17_gram209_run0 0 0 2 3 (36519799600684) false = box12112_17_gram209_left := by decide +kernel

private def box12112_17_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram209_run0 0 0 2 3 (36519799600684) true).map Grid.toRows)
private def box12112_17_gram209_right : Option (Grid 12) := box12112_17_gram209_rightRows.map Grid.ofRows
private theorem box12112_17_gram209_right_eq : splitChild? row12112Orientation.signs box12112_17_gram209_run0 0 0 2 3 (36519799600684) true = box12112_17_gram209_right := by decide +kernel

private def box12112_17_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram209_left.bind (run row12112Orientation.signs 32 0x51baa1b8a187a8b5b1a5b8735163b832b532b1325132a7b8b387a1875386a8b586b3b873b263b832b532a7b8b3875386a8b586b3b873b263b832b5326532b387b873b263b3875386b832b873b263b372b263b3728132b276b1657683728381638632653261322130))).map Grid.toRows)
private def box12112_17_gram210_run0 : Option (Grid 12) := box12112_17_gram210_run0Rows.map Grid.ofRows
private theorem box12112_17_gram210_run0_eq : (box12112_17_gram209_left.bind (run row12112Orientation.signs 32 0x51baa1b8a187a8b5b1a5b8735163b832b532b1325132a7b8b387a1875386a8b586b3b873b263b832b532a7b8b3875386a8b586b3b873b263b832b5326532b387b873b263b3875386b832b873b263b372b263b3728132b276b1657683728381638632653261322130)) = box12112_17_gram210_run0 := by decide +kernel

private def box12112_17_gram210_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram210_run0.bind (run row12112Orientation.signs 20 0x51baa1b8a187a8b5b1a5b8735163b832b532b1325132a7b8b387a1875386a8b586b3b873b263b832))).map Grid.toRows)
private def box12112_17_gram210_run32 : Option (Grid 12) := box12112_17_gram210_run32Rows.map Grid.ofRows
private theorem box12112_17_gram210_run32_eq : (box12112_17_gram210_run0.bind (run row12112Orientation.signs 20 0x51baa1b8a187a8b5b1a5b8735163b832b532b1325132a7b8b387a1875386a8b586b3b873b263b832)) = box12112_17_gram210_run32 := by decide +kernel

private theorem box12112_17_gram210_run : box12112_17_gram209_left.bind (run row12112Orientation.signs 52 0x51baa1b8a187a8b5b1a5b8735163b832b532b1325132a7b8b387a1875386a8b586b3b873b263b832b532a7b8b3875386a8b586b3b873b263b832b5326532b387b873b263b3875386b832b873b263b372b263b3728132b276b1657683728381638632653261322130) = box12112_17_gram210_run32 :=
  run_from_eq row12112Orientation.signs 32 20 0x51baa1b8a187a8b5b1a5b8735163b832b532b1325132a7b8b387a1875386a8b586b3b873b263b832b532a7b8b3875386a8b586b3b873b263b832b5326532b387b873b263b3875386b832b873b263b372b263b3728132b276b1657683728381638632653261322130 box12112_17_gram210_run0_eq (box12112_17_gram210_run32_eq)

def box12112_17_gram210 : Tree 12 := .close 52 0x51baa1b8a187a8b5b1a5b8735163b832b532b1325132a7b8b387a1875386a8b586b3b873b263b832b532a7b8b3875386a8b586b3b873b263b832b5326532b387b873b263b3875386b832b873b263b372b263b3728132b276b1657683728381638632653261322130
private theorem box12112_17_gram210_checked : box12112_17_gram210.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram209_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram210_run (by decide +kernel)

private def box12112_17_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram209_right.bind (run row12112Orientation.signs 8 0x92718132713272837263816386322130))).map Grid.toRows)
private def box12112_17_gram211_run0 : Option (Grid 12) := box12112_17_gram211_run0Rows.map Grid.ofRows
private theorem box12112_17_gram211_run0_eq : (box12112_17_gram209_right.bind (run row12112Orientation.signs 8 0x92718132713272837263816386322130)) = box12112_17_gram211_run0 := by decide +kernel

private theorem box12112_17_gram211_run : box12112_17_gram209_right.bind (run row12112Orientation.signs 8 0x92718132713272837263816386322130) = box12112_17_gram211_run0 :=
  box12112_17_gram211_run0_eq

private def box12112_17_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram211_run0 0 0 3 6 (-19427885268775) false).map Grid.toRows)
private def box12112_17_gram211_left : Option (Grid 12) := box12112_17_gram211_leftRows.map Grid.ofRows
private theorem box12112_17_gram211_left_eq : splitChild? row12112Orientation.signs box12112_17_gram211_run0 0 0 3 6 (-19427885268775) false = box12112_17_gram211_left := by decide +kernel

private def box12112_17_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram211_run0 0 0 3 6 (-19427885268775) true).map Grid.toRows)
private def box12112_17_gram211_right : Option (Grid 12) := box12112_17_gram211_rightRows.map Grid.ofRows
private theorem box12112_17_gram211_right_eq : splitChild? row12112Orientation.signs box12112_17_gram211_run0 0 0 3 6 (-19427885268775) true = box12112_17_gram211_right := by decide +kernel

private def box12112_17_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram211_left.bind (run row12112Orientation.signs 28 0xa8b5b873b563b263b372b832b532b263b372b263b372b263b372b263b372b263b372b263b1635032b3767683506393628632653261326032))).map Grid.toRows)
private def box12112_17_gram212_run0 : Option (Grid 12) := box12112_17_gram212_run0Rows.map Grid.ofRows
private theorem box12112_17_gram212_run0_eq : (box12112_17_gram211_left.bind (run row12112Orientation.signs 28 0xa8b5b873b563b263b372b832b532b263b372b263b372b263b372b263b372b263b372b263b1635032b3767683506393628632653261326032)) = box12112_17_gram212_run0 := by decide +kernel

private theorem box12112_17_gram212_run : box12112_17_gram211_left.bind (run row12112Orientation.signs 28 0xa8b5b873b563b263b372b832b532b263b372b263b372b263b372b263b372b263b372b263b1635032b3767683506393628632653261326032) = box12112_17_gram212_run0 :=
  box12112_17_gram212_run0_eq

private def box12112_17_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram212_run0 0 0 2 8 (-126464569001376) false).map Grid.toRows)
private def box12112_17_gram212_left : Option (Grid 12) := box12112_17_gram212_leftRows.map Grid.ofRows
private theorem box12112_17_gram212_left_eq : splitChild? row12112Orientation.signs box12112_17_gram212_run0 0 0 2 8 (-126464569001376) false = box12112_17_gram212_left := by decide +kernel

private def box12112_17_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram212_run0 0 0 2 8 (-126464569001376) true).map Grid.toRows)
private def box12112_17_gram212_right : Option (Grid 12) := box12112_17_gram212_rightRows.map Grid.ofRows
private theorem box12112_17_gram212_right_eq : splitChild? row12112Orientation.signs box12112_17_gram212_run0 0 0 2 8 (-126464569001376) true = box12112_17_gram212_right := by decide +kernel

private def box12112_17_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram212_left.bind (run row12112Orientation.signs 32 0xa0525032a2b132b1a0515321a15051baa0b821b7a8b5b1a5a1949183b873b563b263b063a182b37293626532b13271325132b032503292719286a8b5a28572839183b5638063658253825082b372a052b83286328132))).map Grid.toRows)
private def box12112_17_gram213_run0 : Option (Grid 12) := box12112_17_gram213_run0Rows.map Grid.ofRows
private theorem box12112_17_gram213_run0_eq : (box12112_17_gram212_left.bind (run row12112Orientation.signs 32 0xa0525032a2b132b1a0515321a15051baa0b821b7a8b5b1a5a1949183b873b563b263b063a182b37293626532b13271325132b032503292719286a8b5a28572839183b5638063658253825082b372a052b83286328132)) = box12112_17_gram213_run0 := by decide +kernel

private def box12112_17_gram213_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram213_run0.bind (run row12112Orientation.signs 11 0xa0525032a2b132b1a0515321a15051baa0b821b7a8b5))).map Grid.toRows)
private def box12112_17_gram213_run32 : Option (Grid 12) := box12112_17_gram213_run32Rows.map Grid.ofRows
private theorem box12112_17_gram213_run32_eq : (box12112_17_gram213_run0.bind (run row12112Orientation.signs 11 0xa0525032a2b132b1a0515321a15051baa0b821b7a8b5)) = box12112_17_gram213_run32 := by decide +kernel

private theorem box12112_17_gram213_run : box12112_17_gram212_left.bind (run row12112Orientation.signs 43 0xa0525032a2b132b1a0515321a15051baa0b821b7a8b5b1a5a1949183b873b563b263b063a182b37293626532b13271325132b032503292719286a8b5a28572839183b5638063658253825082b372a052b83286328132) = box12112_17_gram213_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0xa0525032a2b132b1a0515321a15051baa0b821b7a8b5b1a5a1949183b873b563b263b063a182b37293626532b13271325132b032503292719286a8b5a28572839183b5638063658253825082b372a052b83286328132 box12112_17_gram213_run0_eq (box12112_17_gram213_run32_eq)

def box12112_17_gram213 : Tree 12 := .close 43 0xa0525032a2b132b1a0515321a15051baa0b821b7a8b5b1a5a1949183b873b563b263b063a182b37293626532b13271325132b032503292719286a8b5a28572839183b5638063658253825082b372a052b83286328132
private theorem box12112_17_gram213_checked : box12112_17_gram213.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram212_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram213_run (by decide +kernel)

private def box12112_17_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram212_right.bind (run row12112Orientation.signs 18 0x21b7b1a5b563b263a182b372653271325132a8b5a2857283b56365825382b83286328132))).map Grid.toRows)
private def box12112_17_gram214_run0 : Option (Grid 12) := box12112_17_gram214_run0Rows.map Grid.ofRows
private theorem box12112_17_gram214_run0_eq : (box12112_17_gram212_right.bind (run row12112Orientation.signs 18 0x21b7b1a5b563b263a182b372653271325132a8b5a2857283b56365825382b83286328132)) = box12112_17_gram214_run0 := by decide +kernel

private theorem box12112_17_gram214_run : box12112_17_gram212_right.bind (run row12112Orientation.signs 18 0x21b7b1a5b563b263a182b372653271325132a8b5a2857283b56365825382b83286328132) = box12112_17_gram214_run0 :=
  box12112_17_gram214_run0_eq

def box12112_17_gram214 : Tree 12 := .close 18 0x21b7b1a5b563b263a182b372653271325132a8b5a2857283b56365825382b83286328132
private theorem box12112_17_gram214_checked : box12112_17_gram214.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram212_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram214_run (by decide +kernel)

def box12112_17_gram212 : Tree 12 := .split 28 0xa8b5b873b563b263b372b832b532b263b372b263b372b263b372b263b372b263b372b263b1635032b3767683506393628632653261326032 2 8 (-126464569001376) box12112_17_gram213 box12112_17_gram214
private theorem box12112_17_gram212_checked : box12112_17_gram212.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram211_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram212_run box12112_17_gram212_left_eq box12112_17_gram212_right_eq box12112_17_gram213_checked box12112_17_gram214_checked

private def box12112_17_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram211_right.bind (run row12112Orientation.signs 32 0x825151bab1a5b563b372a15265325132a2b15386b1a58673b563b26372636532b1325132a150a0b85386a8b576b3b873b563b372b83265325132b032503253868673b26372638063b372653276b38673b2637263b372a28576b3b263b063b372b263b372a052b263b163b3725386b27676835063863265326032))).map Grid.toRows)
private def box12112_17_gram215_run0 : Option (Grid 12) := box12112_17_gram215_run0Rows.map Grid.ofRows
private theorem box12112_17_gram215_run0_eq : (box12112_17_gram211_right.bind (run row12112Orientation.signs 32 0x825151bab1a5b563b372a15265325132a2b15386b1a58673b563b26372636532b1325132a150a0b85386a8b576b3b873b563b372b83265325132b032503253868673b26372638063b372653276b38673b2637263b372a28576b3b263b063b372b263b372a052b263b163b3725386b27676835063863265326032)) = box12112_17_gram215_run0 := by decide +kernel

private def box12112_17_gram215_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram215_run0.bind (run row12112Orientation.signs 29 0x825151bab1a5b563b372a15265325132a2b15386b1a58673b563b26372636532b1325132a150a0b85386a8b576b3b873b563b372b83265325132))).map Grid.toRows)
private def box12112_17_gram215_run32 : Option (Grid 12) := box12112_17_gram215_run32Rows.map Grid.ofRows
private theorem box12112_17_gram215_run32_eq : (box12112_17_gram215_run0.bind (run row12112Orientation.signs 29 0x825151bab1a5b563b372a15265325132a2b15386b1a58673b563b26372636532b1325132a150a0b85386a8b576b3b873b563b372b83265325132)) = box12112_17_gram215_run32 := by decide +kernel

private theorem box12112_17_gram215_run : box12112_17_gram211_right.bind (run row12112Orientation.signs 61 0x825151bab1a5b563b372a15265325132a2b15386b1a58673b563b26372636532b1325132a150a0b85386a8b576b3b873b563b372b83265325132b032503253868673b26372638063b372653276b38673b2637263b372a28576b3b263b063b372b263b372a052b263b163b3725386b27676835063863265326032) = box12112_17_gram215_run32 :=
  run_from_eq row12112Orientation.signs 32 29 0x825151bab1a5b563b372a15265325132a2b15386b1a58673b563b26372636532b1325132a150a0b85386a8b576b3b873b563b372b83265325132b032503253868673b26372638063b372653276b38673b2637263b372a28576b3b263b063b372b263b372a052b263b163b3725386b27676835063863265326032 box12112_17_gram215_run0_eq (box12112_17_gram215_run32_eq)

def box12112_17_gram215 : Tree 12 := .close 61 0x825151bab1a5b563b372a15265325132a2b15386b1a58673b563b26372636532b1325132a150a0b85386a8b576b3b873b563b372b83265325132b032503253868673b26372638063b372653276b38673b2637263b372a28576b3b263b063b372b263b372a052b263b163b3725386b27676835063863265326032
private theorem box12112_17_gram215_checked : box12112_17_gram215.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram211_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram215_run (by decide +kernel)

def box12112_17_gram211 : Tree 12 := .split 8 0x92718132713272837263816386322130 3 6 (-19427885268775) box12112_17_gram212 box12112_17_gram215
private theorem box12112_17_gram211_checked : box12112_17_gram211.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram209_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram211_run box12112_17_gram211_left_eq box12112_17_gram211_right_eq box12112_17_gram212_checked box12112_17_gram215_checked

def box12112_17_gram209 : Tree 12 := .split 2 0x72638652 2 3 (36519799600684) box12112_17_gram210 box12112_17_gram211
private theorem box12112_17_gram209_checked : box12112_17_gram209.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram183_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram209_run box12112_17_gram209_left_eq box12112_17_gram209_right_eq box12112_17_gram210_checked box12112_17_gram211_checked

def box12112_17_gram183 : Tree 12 := .split 4 0x5163516265326132 2 8 (-137985745758452) box12112_17_gram184 box12112_17_gram209
theorem box12112_17_gram183_checked : box12112_17_gram183.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram182_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram183_run box12112_17_gram183_left_eq box12112_17_gram183_right_eq box12112_17_gram184_checked box12112_17_gram209_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
