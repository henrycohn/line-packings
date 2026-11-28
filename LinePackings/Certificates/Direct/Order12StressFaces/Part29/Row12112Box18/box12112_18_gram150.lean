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
private theorem box12112_18_gram150_run : box12112_18_gram149_left.bind (run row12112Orientation.signs 0 0x0) = box12112_18_gram149_left :=
  run_from_zero row12112Orientation.signs 0 box12112_18_gram149_left

private def box12112_18_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram149_left 0 0 2 3 (47626772998085) false).map Grid.toRows)
private def box12112_18_gram150_left : Option (Grid 12) := box12112_18_gram150_leftRows.map Grid.ofRows
private theorem box12112_18_gram150_left_eq : splitChild? row12112Orientation.signs box12112_18_gram149_left 0 0 2 3 (47626772998085) false = box12112_18_gram150_left := by decide +kernel

private def box12112_18_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram149_left 0 0 2 3 (47626772998085) true).map Grid.toRows)
private def box12112_18_gram150_right : Option (Grid 12) := box12112_18_gram150_rightRows.map Grid.ofRows
private theorem box12112_18_gram150_right_eq : splitChild? row12112Orientation.signs box12112_18_gram149_left 0 0 2 3 (47626772998085) true = box12112_18_gram150_right := by decide +kernel

private def box12112_18_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram150_left.bind (run row12112Orientation.signs 2 0x72832130))).map Grid.toRows)
private def box12112_18_gram151_run0 : Option (Grid 12) := box12112_18_gram151_run0Rows.map Grid.ofRows
private theorem box12112_18_gram151_run0_eq : (box12112_18_gram150_left.bind (run row12112Orientation.signs 2 0x72832130)) = box12112_18_gram151_run0 := by decide +kernel

private theorem box12112_18_gram151_run : box12112_18_gram150_left.bind (run row12112Orientation.signs 2 0x72832130) = box12112_18_gram151_run0 :=
  box12112_18_gram151_run0_eq

private def box12112_18_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram151_run0 0 0 3 6 (-7061931244108) false).map Grid.toRows)
private def box12112_18_gram151_left : Option (Grid 12) := box12112_18_gram151_leftRows.map Grid.ofRows
private theorem box12112_18_gram151_left_eq : splitChild? row12112Orientation.signs box12112_18_gram151_run0 0 0 3 6 (-7061931244108) false = box12112_18_gram151_left := by decide +kernel

private def box12112_18_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram151_run0 0 0 3 6 (-7061931244108) true).map Grid.toRows)
private def box12112_18_gram151_right : Option (Grid 12) := box12112_18_gram151_rightRows.map Grid.ofRows
private theorem box12112_18_gram151_right_eq : splitChild? row12112Orientation.signs box12112_18_gram151_run0 0 0 3 6 (-7061931244108) true = box12112_18_gram151_right := by decide +kernel

private def box12112_18_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram151_left.bind (run row12112Orientation.signs 6 0x867375635162763265326132))).map Grid.toRows)
private def box12112_18_gram152_run0 : Option (Grid 12) := box12112_18_gram152_run0Rows.map Grid.ofRows
private theorem box12112_18_gram152_run0_eq : (box12112_18_gram151_left.bind (run row12112Orientation.signs 6 0x867375635162763265326132)) = box12112_18_gram152_run0 := by decide +kernel

private theorem box12112_18_gram152_run : box12112_18_gram151_left.bind (run row12112Orientation.signs 6 0x867375635162763265326132) = box12112_18_gram152_run0 :=
  box12112_18_gram152_run0_eq

private def box12112_18_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram152_run0 0 0 2 8 (-184300009580317) false).map Grid.toRows)
private def box12112_18_gram152_left : Option (Grid 12) := box12112_18_gram152_leftRows.map Grid.ofRows
private theorem box12112_18_gram152_left_eq : splitChild? row12112Orientation.signs box12112_18_gram152_run0 0 0 2 8 (-184300009580317) false = box12112_18_gram152_left := by decide +kernel

private def box12112_18_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram152_run0 0 0 2 8 (-184300009580317) true).map Grid.toRows)
private def box12112_18_gram152_right : Option (Grid 12) := box12112_18_gram152_rightRows.map Grid.ofRows
private theorem box12112_18_gram152_right_eq : splitChild? row12112Orientation.signs box12112_18_gram152_run0 0 0 2 8 (-184300009580317) true = box12112_18_gram152_right := by decide +kernel

private def box12112_18_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram152_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_18_gram153_run0 : Option (Grid 12) := box12112_18_gram153_run0Rows.map Grid.ofRows
private theorem box12112_18_gram153_run0_eq : (box12112_18_gram152_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_18_gram153_run0 := by decide +kernel

private theorem box12112_18_gram153_run : box12112_18_gram152_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_18_gram153_run0 :=
  box12112_18_gram153_run0_eq

def box12112_18_gram153 : Tree 12 := .close 1 0x8120
private theorem box12112_18_gram153_checked : box12112_18_gram153.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram152_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram153_run (by decide +kernel)

private theorem box12112_18_gram154_run : box12112_18_gram152_right.bind (run row12112Orientation.signs 0 0x0) = box12112_18_gram152_right :=
  run_from_zero row12112Orientation.signs 0 box12112_18_gram152_right

private def box12112_18_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram152_right 0 0 2 3 (35472089929999) false).map Grid.toRows)
private def box12112_18_gram154_left : Option (Grid 12) := box12112_18_gram154_leftRows.map Grid.ofRows
private theorem box12112_18_gram154_left_eq : splitChild? row12112Orientation.signs box12112_18_gram152_right 0 0 2 3 (35472089929999) false = box12112_18_gram154_left := by decide +kernel

private def box12112_18_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram152_right 0 0 2 3 (35472089929999) true).map Grid.toRows)
private def box12112_18_gram154_right : Option (Grid 12) := box12112_18_gram154_rightRows.map Grid.ofRows
private theorem box12112_18_gram154_right_eq : splitChild? row12112Orientation.signs box12112_18_gram152_right 0 0 2 3 (35472089929999) true = box12112_18_gram154_right := by decide +kernel

private def box12112_18_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram154_left.bind (run row12112Orientation.signs 3 0x728386322130))).map Grid.toRows)
private def box12112_18_gram155_run0 : Option (Grid 12) := box12112_18_gram155_run0Rows.map Grid.ofRows
private theorem box12112_18_gram155_run0_eq : (box12112_18_gram154_left.bind (run row12112Orientation.signs 3 0x728386322130)) = box12112_18_gram155_run0 := by decide +kernel

private theorem box12112_18_gram155_run : box12112_18_gram154_left.bind (run row12112Orientation.signs 3 0x728386322130) = box12112_18_gram155_run0 :=
  box12112_18_gram155_run0_eq

private def box12112_18_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram155_run0 0 0 3 6 (-18970789882913) false).map Grid.toRows)
private def box12112_18_gram155_left : Option (Grid 12) := box12112_18_gram155_leftRows.map Grid.ofRows
private theorem box12112_18_gram155_left_eq : splitChild? row12112Orientation.signs box12112_18_gram155_run0 0 0 3 6 (-18970789882913) false = box12112_18_gram155_left := by decide +kernel

private def box12112_18_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram155_run0 0 0 3 6 (-18970789882913) true).map Grid.toRows)
private def box12112_18_gram155_right : Option (Grid 12) := box12112_18_gram155_rightRows.map Grid.ofRows
private theorem box12112_18_gram155_right_eq : splitChild? row12112Orientation.signs box12112_18_gram155_run0 0 0 3 6 (-18970789882913) true = box12112_18_gram155_right := by decide +kernel

private def box12112_18_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram155_left.bind (run row12112Orientation.signs 1 0x8673))).map Grid.toRows)
private def box12112_18_gram156_run0 : Option (Grid 12) := box12112_18_gram156_run0Rows.map Grid.ofRows
private theorem box12112_18_gram156_run0_eq : (box12112_18_gram155_left.bind (run row12112Orientation.signs 1 0x8673)) = box12112_18_gram156_run0 := by decide +kernel

private theorem box12112_18_gram156_run : box12112_18_gram155_left.bind (run row12112Orientation.signs 1 0x8673) = box12112_18_gram156_run0 :=
  box12112_18_gram156_run0_eq

private def box12112_18_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram156_run0 0 0 2 8 (-172801252243288) false).map Grid.toRows)
private def box12112_18_gram156_left : Option (Grid 12) := box12112_18_gram156_leftRows.map Grid.ofRows
private theorem box12112_18_gram156_left_eq : splitChild? row12112Orientation.signs box12112_18_gram156_run0 0 0 2 8 (-172801252243288) false = box12112_18_gram156_left := by decide +kernel

private def box12112_18_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram156_run0 0 0 2 8 (-172801252243288) true).map Grid.toRows)
private def box12112_18_gram156_right : Option (Grid 12) := box12112_18_gram156_rightRows.map Grid.ofRows
private theorem box12112_18_gram156_right_eq : splitChild? row12112Orientation.signs box12112_18_gram156_run0 0 0 2 8 (-172801252243288) true = box12112_18_gram156_right := by decide +kernel

private def box12112_18_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram156_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_18_gram157_run0 : Option (Grid 12) := box12112_18_gram157_run0Rows.map Grid.ofRows
private theorem box12112_18_gram157_run0_eq : (box12112_18_gram156_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_18_gram157_run0 := by decide +kernel

private theorem box12112_18_gram157_run : box12112_18_gram156_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_18_gram157_run0 :=
  box12112_18_gram157_run0_eq

def box12112_18_gram157 : Tree 12 := .close 1 0x8120
private theorem box12112_18_gram157_checked : box12112_18_gram157.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram156_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram157_run (by decide +kernel)

private def box12112_18_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram156_right.bind (run row12112Orientation.signs 5 0x91729286a28572855082))).map Grid.toRows)
private def box12112_18_gram158_run0 : Option (Grid 12) := box12112_18_gram158_run0Rows.map Grid.ofRows
private theorem box12112_18_gram158_run0_eq : (box12112_18_gram156_right.bind (run row12112Orientation.signs 5 0x91729286a28572855082)) = box12112_18_gram158_run0 := by decide +kernel

private theorem box12112_18_gram158_run : box12112_18_gram156_right.bind (run row12112Orientation.signs 5 0x91729286a28572855082) = box12112_18_gram158_run0 :=
  box12112_18_gram158_run0_eq

private def box12112_18_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram158_run0 0 0 2 3 (29394748395956) false).map Grid.toRows)
private def box12112_18_gram158_left : Option (Grid 12) := box12112_18_gram158_leftRows.map Grid.ofRows
private theorem box12112_18_gram158_left_eq : splitChild? row12112Orientation.signs box12112_18_gram158_run0 0 0 2 3 (29394748395956) false = box12112_18_gram158_left := by decide +kernel

private def box12112_18_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram158_run0 0 0 2 3 (29394748395956) true).map Grid.toRows)
private def box12112_18_gram158_right : Option (Grid 12) := box12112_18_gram158_rightRows.map Grid.ofRows
private theorem box12112_18_gram158_right_eq : splitChild? row12112Orientation.signs box12112_18_gram158_run0 0 0 2 3 (29394748395956) true = box12112_18_gram158_right := by decide +kernel

private def box12112_18_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram158_left.bind (run row12112Orientation.signs 26 0xb376a194763291769783619791767285936595827632753271329271928672857283538286528632753265327132613280322130))).map Grid.toRows)
private def box12112_18_gram159_run0 : Option (Grid 12) := box12112_18_gram159_run0Rows.map Grid.ofRows
private theorem box12112_18_gram159_run0_eq : (box12112_18_gram158_left.bind (run row12112Orientation.signs 26 0xb376a194763291769783619791767285936595827632753271329271928672857283538286528632753265327132613280322130)) = box12112_18_gram159_run0 := by decide +kernel

private theorem box12112_18_gram159_run : box12112_18_gram158_left.bind (run row12112Orientation.signs 26 0xb376a194763291769783619791767285936595827632753271329271928672857283538286528632753265327132613280322130) = box12112_18_gram159_run0 :=
  box12112_18_gram159_run0_eq

private def box12112_18_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram159_run0 0 0 3 6 (-24925219202315) false).map Grid.toRows)
private def box12112_18_gram159_left : Option (Grid 12) := box12112_18_gram159_leftRows.map Grid.ofRows
private theorem box12112_18_gram159_left_eq : splitChild? row12112Orientation.signs box12112_18_gram159_run0 0 0 3 6 (-24925219202315) false = box12112_18_gram159_left := by decide +kernel

private def box12112_18_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram159_run0 0 0 3 6 (-24925219202315) true).map Grid.toRows)
private def box12112_18_gram159_right : Option (Grid 12) := box12112_18_gram159_rightRows.map Grid.ofRows
private theorem box12112_18_gram159_right_eq : splitChild? row12112Orientation.signs box12112_18_gram159_run0 0 0 3 6 (-24925219202315) true = box12112_18_gram159_right := by decide +kernel

private def box12112_18_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram159_left.bind (run row12112Orientation.signs 32 0x54bab5635463b372b43243616431423143214398429693656194b2639582b37264818490b263b37290628491408192719071403143989176728593657563b2638163958270328491439161979286b37691769065768381638632653261326032))).map Grid.toRows)
private def box12112_18_gram160_run0 : Option (Grid 12) := box12112_18_gram160_run0Rows.map Grid.ofRows
private theorem box12112_18_gram160_run0_eq : (box12112_18_gram159_left.bind (run row12112Orientation.signs 32 0x54bab5635463b372b43243616431423143214398429693656194b2639582b37264818490b263b37290628491408192719071403143989176728593657563b2638163958270328491439161979286b37691769065768381638632653261326032)) = box12112_18_gram160_run0 := by decide +kernel

private def box12112_18_gram160_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram160_run0.bind (run row12112Orientation.signs 16 0x54bab5635463b372b43243616431423143214398429693656194b2639582b372))).map Grid.toRows)
private def box12112_18_gram160_run32 : Option (Grid 12) := box12112_18_gram160_run32Rows.map Grid.ofRows
private theorem box12112_18_gram160_run32_eq : (box12112_18_gram160_run0.bind (run row12112Orientation.signs 16 0x54bab5635463b372b43243616431423143214398429693656194b2639582b372)) = box12112_18_gram160_run32 := by decide +kernel

private theorem box12112_18_gram160_run : box12112_18_gram159_left.bind (run row12112Orientation.signs 48 0x54bab5635463b372b43243616431423143214398429693656194b2639582b37264818490b263b37290628491408192719071403143989176728593657563b2638163958270328491439161979286b37691769065768381638632653261326032) = box12112_18_gram160_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0x54bab5635463b372b43243616431423143214398429693656194b2639582b37264818490b263b37290628491408192719071403143989176728593657563b2638163958270328491439161979286b37691769065768381638632653261326032 box12112_18_gram160_run0_eq (box12112_18_gram160_run32_eq)

def box12112_18_gram160 : Tree 12 := .close 48 0x54bab5635463b372b43243616431423143214398429693656194b2639582b37264818490b263b37290628491408192719071403143989176728593657563b2638163958270328491439161979286b37691769065768381638632653261326032
private theorem box12112_18_gram160_checked : box12112_18_gram160.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram159_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram160_run (by decide +kernel)

private def box12112_18_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram159_right.bind (run row12112Orientation.signs 32 0x51baa1b7b1a5a194b563b372a721a15051baa0b8a0b7a8b5b1a5a285b863b563b2635163b063b372b132b032a0516197a8b59783b863b563b2635163b3729365b263b1639582b3729271b263b372a172763271327032a721b263b372a1729176728576837563b263706350627632653261326032))).map Grid.toRows)
private def box12112_18_gram161_run0 : Option (Grid 12) := box12112_18_gram161_run0Rows.map Grid.ofRows
private theorem box12112_18_gram161_run0_eq : (box12112_18_gram159_right.bind (run row12112Orientation.signs 32 0x51baa1b7b1a5a194b563b372a721a15051baa0b8a0b7a8b5b1a5a285b863b563b2635163b063b372b132b032a0516197a8b59783b863b563b2635163b3729365b263b1639582b3729271b263b372a172763271327032a721b263b372a1729176728576837563b263706350627632653261326032)) = box12112_18_gram161_run0 := by decide +kernel

private def box12112_18_gram161_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram161_run0.bind (run row12112Orientation.signs 26 0x51baa1b7b1a5a194b563b372a721a15051baa0b8a0b7a8b5b1a5a285b863b563b2635163b063b372b132b032a0516197a8b59783))).map Grid.toRows)
private def box12112_18_gram161_run32 : Option (Grid 12) := box12112_18_gram161_run32Rows.map Grid.ofRows
private theorem box12112_18_gram161_run32_eq : (box12112_18_gram161_run0.bind (run row12112Orientation.signs 26 0x51baa1b7b1a5a194b563b372a721a15051baa0b8a0b7a8b5b1a5a285b863b563b2635163b063b372b132b032a0516197a8b59783)) = box12112_18_gram161_run32 := by decide +kernel

private theorem box12112_18_gram161_run : box12112_18_gram159_right.bind (run row12112Orientation.signs 58 0x51baa1b7b1a5a194b563b372a721a15051baa0b8a0b7a8b5b1a5a285b863b563b2635163b063b372b132b032a0516197a8b59783b863b563b2635163b3729365b263b1639582b3729271b263b372a172763271327032a721b263b372a1729176728576837563b263706350627632653261326032) = box12112_18_gram161_run32 :=
  run_from_eq row12112Orientation.signs 32 26 0x51baa1b7b1a5a194b563b372a721a15051baa0b8a0b7a8b5b1a5a285b863b563b2635163b063b372b132b032a0516197a8b59783b863b563b2635163b3729365b263b1639582b3729271b263b372a172763271327032a721b263b372a1729176728576837563b263706350627632653261326032 box12112_18_gram161_run0_eq (box12112_18_gram161_run32_eq)

def box12112_18_gram161 : Tree 12 := .close 58 0x51baa1b7b1a5a194b563b372a721a15051baa0b8a0b7a8b5b1a5a285b863b563b2635163b063b372b132b032a0516197a8b59783b863b563b2635163b3729365b263b1639582b3729271b263b372a172763271327032a721b263b372a1729176728576837563b263706350627632653261326032
private theorem box12112_18_gram161_checked : box12112_18_gram161.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram159_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram161_run (by decide +kernel)

def box12112_18_gram159 : Tree 12 := .split 26 0xb376a194763291769783619791767285936595827632753271329271928672857283538286528632753265327132613280322130 3 6 (-24925219202315) box12112_18_gram160 box12112_18_gram161
private theorem box12112_18_gram159_checked : box12112_18_gram159.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram158_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram159_run box12112_18_gram159_left_eq box12112_18_gram159_right_eq box12112_18_gram160_checked box12112_18_gram161_checked

private def box12112_18_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram158_right.bind (run row12112Orientation.signs 9 0x619881969183936286328132613292712130))).map Grid.toRows)
private def box12112_18_gram162_run0 : Option (Grid 12) := box12112_18_gram162_run0Rows.map Grid.ofRows
private theorem box12112_18_gram162_run0_eq : (box12112_18_gram158_right.bind (run row12112Orientation.signs 9 0x619881969183936286328132613292712130)) = box12112_18_gram162_run0 := by decide +kernel

private theorem box12112_18_gram162_run : box12112_18_gram158_right.bind (run row12112Orientation.signs 9 0x619881969183936286328132613292712130) = box12112_18_gram162_run0 :=
  box12112_18_gram162_run0_eq

def box12112_18_gram162 : Tree 12 := .close 9 0x619881969183936286328132613292712130
private theorem box12112_18_gram162_checked : box12112_18_gram162.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram158_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram162_run (by decide +kernel)

def box12112_18_gram158 : Tree 12 := .split 5 0x91729286a28572855082 2 3 (29394748395956) box12112_18_gram159 box12112_18_gram162
private theorem box12112_18_gram158_checked : box12112_18_gram158.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram156_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram158_run box12112_18_gram158_left_eq box12112_18_gram158_right_eq box12112_18_gram159_checked box12112_18_gram162_checked

def box12112_18_gram156 : Tree 12 := .split 1 0x8673 2 8 (-172801252243288) box12112_18_gram157 box12112_18_gram158
private theorem box12112_18_gram156_checked : box12112_18_gram156.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram155_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram156_run box12112_18_gram156_left_eq box12112_18_gram156_right_eq box12112_18_gram157_checked box12112_18_gram158_checked

private def box12112_18_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram155_right.bind (run row12112Orientation.signs 2 0x51636532))).map Grid.toRows)
private def box12112_18_gram163_run0 : Option (Grid 12) := box12112_18_gram163_run0Rows.map Grid.ofRows
private theorem box12112_18_gram163_run0_eq : (box12112_18_gram155_right.bind (run row12112Orientation.signs 2 0x51636532)) = box12112_18_gram163_run0 := by decide +kernel

private theorem box12112_18_gram163_run : box12112_18_gram155_right.bind (run row12112Orientation.signs 2 0x51636532) = box12112_18_gram163_run0 :=
  box12112_18_gram163_run0_eq

private def box12112_18_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram163_run0 0 0 2 8 (-172801252243288) false).map Grid.toRows)
private def box12112_18_gram163_left : Option (Grid 12) := box12112_18_gram163_leftRows.map Grid.ofRows
private theorem box12112_18_gram163_left_eq : splitChild? row12112Orientation.signs box12112_18_gram163_run0 0 0 2 8 (-172801252243288) false = box12112_18_gram163_left := by decide +kernel

private def box12112_18_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram163_run0 0 0 2 8 (-172801252243288) true).map Grid.toRows)
private def box12112_18_gram163_right : Option (Grid 12) := box12112_18_gram163_rightRows.map Grid.ofRows
private theorem box12112_18_gram163_right_eq : splitChild? row12112Orientation.signs box12112_18_gram163_run0 0 0 2 8 (-172801252243288) true = box12112_18_gram163_right := by decide +kernel

private def box12112_18_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram163_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_18_gram164_run0 : Option (Grid 12) := box12112_18_gram164_run0Rows.map Grid.ofRows
private theorem box12112_18_gram164_run0_eq : (box12112_18_gram163_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_18_gram164_run0 := by decide +kernel

private theorem box12112_18_gram164_run : box12112_18_gram163_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_18_gram164_run0 :=
  box12112_18_gram164_run0_eq

def box12112_18_gram164 : Tree 12 := .close 1 0x8120
private theorem box12112_18_gram164_checked : box12112_18_gram164.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram163_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram164_run (by decide +kernel)

private def box12112_18_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram163_right.bind (run row12112Orientation.signs 10 0x7285917275327132728575329286728550828652))).map Grid.toRows)
private def box12112_18_gram165_run0 : Option (Grid 12) := box12112_18_gram165_run0Rows.map Grid.ofRows
private theorem box12112_18_gram165_run0_eq : (box12112_18_gram163_right.bind (run row12112Orientation.signs 10 0x7285917275327132728575329286728550828652)) = box12112_18_gram165_run0 := by decide +kernel

private theorem box12112_18_gram165_run : box12112_18_gram163_right.bind (run row12112Orientation.signs 10 0x7285917275327132728575329286728550828652) = box12112_18_gram165_run0 :=
  box12112_18_gram165_run0_eq

private def box12112_18_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram165_run0 0 0 2 3 (29394748395956) false).map Grid.toRows)
private def box12112_18_gram165_left : Option (Grid 12) := box12112_18_gram165_leftRows.map Grid.ofRows
private theorem box12112_18_gram165_left_eq : splitChild? row12112Orientation.signs box12112_18_gram165_run0 0 0 2 3 (29394748395956) false = box12112_18_gram165_left := by decide +kernel

private def box12112_18_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram165_run0 0 0 2 3 (29394748395956) true).map Grid.toRows)
private def box12112_18_gram165_right : Option (Grid 12) := box12112_18_gram165_rightRows.map Grid.ofRows
private theorem box12112_18_gram165_right_eq : splitChild? row12112Orientation.signs box12112_18_gram165_run0 0 0 2 3 (29394748395956) true = box12112_18_gram165_right := by decide +kernel

private def box12112_18_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram165_left.bind (run row12112Orientation.signs 32 0x51baa1b7b1a4a154b432b1324231a721a150431054baa0b8a8b5a285b563b06343b2b372b832b432b0324251a0514051431054baa8b5b563b263b372a172b832b43242514051431054baa285a194b563b263b37291727132405154baa8b5b863b563b263b163b372b263b372b263b3727285b2635163a052753242109286b37672857283538250628652863276327532653261325132803260322130))).map Grid.toRows)
private def box12112_18_gram166_run0 : Option (Grid 12) := box12112_18_gram166_run0Rows.map Grid.ofRows
private theorem box12112_18_gram166_run0_eq : (box12112_18_gram165_left.bind (run row12112Orientation.signs 32 0x51baa1b7b1a4a154b432b1324231a721a150431054baa0b8a8b5a285b563b06343b2b372b832b432b0324251a0514051431054baa8b5b563b263b372a172b832b43242514051431054baa285a194b563b263b37291727132405154baa8b5b863b563b263b163b372b263b372b263b3727285b2635163a052753242109286b37672857283538250628652863276327532653261325132803260322130)) = box12112_18_gram166_run0 := by decide +kernel

private def box12112_18_gram166_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram166_run0.bind (run row12112Orientation.signs 32 0x51baa1b7b1a4a154b432b1324231a721a150431054baa0b8a8b5a285b563b06343b2b372b832b432b0324251a0514051431054baa8b5b563b263b372a172b832b43242514051431054baa285a194b563b263b37291727132405154ba))).map Grid.toRows)
private def box12112_18_gram166_run32 : Option (Grid 12) := box12112_18_gram166_run32Rows.map Grid.ofRows
private theorem box12112_18_gram166_run32_eq : (box12112_18_gram166_run0.bind (run row12112Orientation.signs 32 0x51baa1b7b1a4a154b432b1324231a721a150431054baa0b8a8b5a285b563b06343b2b372b832b432b0324251a0514051431054baa8b5b563b263b372a172b832b43242514051431054baa285a194b563b263b37291727132405154ba)) = box12112_18_gram166_run32 := by decide +kernel

private def box12112_18_gram166_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram166_run32.bind (run row12112Orientation.signs 14 0x51baa1b7b1a4a154b432b1324231a721a150431054baa0b8a8b5a285))).map Grid.toRows)
private def box12112_18_gram166_run64 : Option (Grid 12) := box12112_18_gram166_run64Rows.map Grid.ofRows
private theorem box12112_18_gram166_run64_eq : (box12112_18_gram166_run32.bind (run row12112Orientation.signs 14 0x51baa1b7b1a4a154b432b1324231a721a150431054baa0b8a8b5a285)) = box12112_18_gram166_run64 := by decide +kernel

private theorem box12112_18_gram166_run : box12112_18_gram165_left.bind (run row12112Orientation.signs 78 0x51baa1b7b1a4a154b432b1324231a721a150431054baa0b8a8b5a285b563b06343b2b372b832b432b0324251a0514051431054baa8b5b563b263b372a172b832b43242514051431054baa285a194b563b263b37291727132405154baa8b5b863b563b263b163b372b263b372b263b3727285b2635163a052753242109286b37672857283538250628652863276327532653261325132803260322130) = box12112_18_gram166_run64 :=
  run_from_eq row12112Orientation.signs 32 46 0x51baa1b7b1a4a154b432b1324231a721a150431054baa0b8a8b5a285b563b06343b2b372b832b432b0324251a0514051431054baa8b5b563b263b372a172b832b43242514051431054baa285a194b563b263b37291727132405154baa8b5b863b563b263b163b372b263b372b263b3727285b2635163a052753242109286b37672857283538250628652863276327532653261325132803260322130 box12112_18_gram166_run0_eq (run_from_eq row12112Orientation.signs 32 14 0x51baa1b7b1a4a154b432b1324231a721a150431054baa0b8a8b5a285b563b06343b2b372b832b432b0324251a0514051431054baa8b5b563b263b372a172b832b43242514051431054baa285a194b563b263b37291727132405154ba box12112_18_gram166_run32_eq (box12112_18_gram166_run64_eq))

def box12112_18_gram166 : Tree 12 := .close 78 0x51baa1b7b1a4a154b432b1324231a721a150431054baa0b8a8b5a285b563b06343b2b372b832b432b0324251a0514051431054baa8b5b563b263b372a172b832b43242514051431054baa285a194b563b263b37291727132405154baa8b5b863b563b263b163b372b263b372b263b3727285b2635163a052753242109286b37672857283538250628652863276327532653261325132803260322130
private theorem box12112_18_gram166_checked : box12112_18_gram166.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram165_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram166_run (by decide +kernel)

private def box12112_18_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram165_right.bind (run row12112Orientation.signs 13 0x8196869161988196918393628652863265328132613292712130))).map Grid.toRows)
private def box12112_18_gram167_run0 : Option (Grid 12) := box12112_18_gram167_run0Rows.map Grid.ofRows
private theorem box12112_18_gram167_run0_eq : (box12112_18_gram165_right.bind (run row12112Orientation.signs 13 0x8196869161988196918393628652863265328132613292712130)) = box12112_18_gram167_run0 := by decide +kernel

private theorem box12112_18_gram167_run : box12112_18_gram165_right.bind (run row12112Orientation.signs 13 0x8196869161988196918393628652863265328132613292712130) = box12112_18_gram167_run0 :=
  box12112_18_gram167_run0_eq

def box12112_18_gram167 : Tree 12 := .close 13 0x8196869161988196918393628652863265328132613292712130
private theorem box12112_18_gram167_checked : box12112_18_gram167.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram165_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram167_run (by decide +kernel)

def box12112_18_gram165 : Tree 12 := .split 10 0x7285917275327132728575329286728550828652 2 3 (29394748395956) box12112_18_gram166 box12112_18_gram167
private theorem box12112_18_gram165_checked : box12112_18_gram165.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram163_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram165_run box12112_18_gram165_left_eq box12112_18_gram165_right_eq box12112_18_gram166_checked box12112_18_gram167_checked

def box12112_18_gram163 : Tree 12 := .split 2 0x51636532 2 8 (-172801252243288) box12112_18_gram164 box12112_18_gram165
private theorem box12112_18_gram163_checked : box12112_18_gram163.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram155_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram163_run box12112_18_gram163_left_eq box12112_18_gram163_right_eq box12112_18_gram164_checked box12112_18_gram165_checked

def box12112_18_gram155 : Tree 12 := .split 3 0x728386322130 3 6 (-18970789882913) box12112_18_gram156 box12112_18_gram163
private theorem box12112_18_gram155_checked : box12112_18_gram155.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram154_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram155_run box12112_18_gram155_left_eq box12112_18_gram155_right_eq box12112_18_gram156_checked box12112_18_gram163_checked

private def box12112_18_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram154_right.bind (run row12112Orientation.signs 9 0x619881969183936286328132613292712130))).map Grid.toRows)
private def box12112_18_gram168_run0 : Option (Grid 12) := box12112_18_gram168_run0Rows.map Grid.ofRows
private theorem box12112_18_gram168_run0_eq : (box12112_18_gram154_right.bind (run row12112Orientation.signs 9 0x619881969183936286328132613292712130)) = box12112_18_gram168_run0 := by decide +kernel

private theorem box12112_18_gram168_run : box12112_18_gram154_right.bind (run row12112Orientation.signs 9 0x619881969183936286328132613292712130) = box12112_18_gram168_run0 :=
  box12112_18_gram168_run0_eq

def box12112_18_gram168 : Tree 12 := .close 9 0x619881969183936286328132613292712130
private theorem box12112_18_gram168_checked : box12112_18_gram168.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram154_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram168_run (by decide +kernel)

def box12112_18_gram154 : Tree 12 := .split 0 0x0 2 3 (35472089929999) box12112_18_gram155 box12112_18_gram168
private theorem box12112_18_gram154_checked : box12112_18_gram154.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram152_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram154_run box12112_18_gram154_left_eq box12112_18_gram154_right_eq box12112_18_gram155_checked box12112_18_gram168_checked

def box12112_18_gram152 : Tree 12 := .split 6 0x867375635162763265326132 2 8 (-184300009580317) box12112_18_gram153 box12112_18_gram154
private theorem box12112_18_gram152_checked : box12112_18_gram152.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram151_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram152_run box12112_18_gram152_left_eq box12112_18_gram152_right_eq box12112_18_gram153_checked box12112_18_gram154_checked

private def box12112_18_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram151_right.bind (run row12112Orientation.signs 5 0x72635163516265326132))).map Grid.toRows)
private def box12112_18_gram169_run0 : Option (Grid 12) := box12112_18_gram169_run0Rows.map Grid.ofRows
private theorem box12112_18_gram169_run0_eq : (box12112_18_gram151_right.bind (run row12112Orientation.signs 5 0x72635163516265326132)) = box12112_18_gram169_run0 := by decide +kernel

private theorem box12112_18_gram169_run : box12112_18_gram151_right.bind (run row12112Orientation.signs 5 0x72635163516265326132) = box12112_18_gram169_run0 :=
  box12112_18_gram169_run0_eq

private def box12112_18_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram169_run0 0 0 2 8 (-184300009580317) false).map Grid.toRows)
private def box12112_18_gram169_left : Option (Grid 12) := box12112_18_gram169_leftRows.map Grid.ofRows
private theorem box12112_18_gram169_left_eq : splitChild? row12112Orientation.signs box12112_18_gram169_run0 0 0 2 8 (-184300009580317) false = box12112_18_gram169_left := by decide +kernel

private def box12112_18_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram169_run0 0 0 2 8 (-184300009580317) true).map Grid.toRows)
private def box12112_18_gram169_right : Option (Grid 12) := box12112_18_gram169_rightRows.map Grid.ofRows
private theorem box12112_18_gram169_right_eq : splitChild? row12112Orientation.signs box12112_18_gram169_run0 0 0 2 8 (-184300009580317) true = box12112_18_gram169_right := by decide +kernel

private def box12112_18_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram169_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_18_gram170_run0 : Option (Grid 12) := box12112_18_gram170_run0Rows.map Grid.ofRows
private theorem box12112_18_gram170_run0_eq : (box12112_18_gram169_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_18_gram170_run0 := by decide +kernel

private theorem box12112_18_gram170_run : box12112_18_gram169_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_18_gram170_run0 :=
  box12112_18_gram170_run0_eq

def box12112_18_gram170 : Tree 12 := .close 1 0x8120
private theorem box12112_18_gram170_checked : box12112_18_gram170.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram169_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram170_run (by decide +kernel)

private theorem box12112_18_gram171_run : box12112_18_gram169_right.bind (run row12112Orientation.signs 0 0x0) = box12112_18_gram169_right :=
  run_from_zero row12112Orientation.signs 0 box12112_18_gram169_right

private def box12112_18_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram169_right 0 0 2 3 (35472089929999) false).map Grid.toRows)
private def box12112_18_gram171_left : Option (Grid 12) := box12112_18_gram171_leftRows.map Grid.ofRows
private theorem box12112_18_gram171_left_eq : splitChild? row12112Orientation.signs box12112_18_gram169_right 0 0 2 3 (35472089929999) false = box12112_18_gram171_left := by decide +kernel

private def box12112_18_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram169_right 0 0 2 3 (35472089929999) true).map Grid.toRows)
private def box12112_18_gram171_right : Option (Grid 12) := box12112_18_gram171_rightRows.map Grid.ofRows
private theorem box12112_18_gram171_right_eq : splitChild? row12112Orientation.signs box12112_18_gram169_right 0 0 2 3 (35472089929999) true = box12112_18_gram171_right := by decide +kernel

private def box12112_18_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram171_left.bind (run row12112Orientation.signs 5 0x42107283863251322130))).map Grid.toRows)
private def box12112_18_gram172_run0 : Option (Grid 12) := box12112_18_gram172_run0Rows.map Grid.ofRows
private theorem box12112_18_gram172_run0_eq : (box12112_18_gram171_left.bind (run row12112Orientation.signs 5 0x42107283863251322130)) = box12112_18_gram172_run0 := by decide +kernel

private theorem box12112_18_gram172_run : box12112_18_gram171_left.bind (run row12112Orientation.signs 5 0x42107283863251322130) = box12112_18_gram172_run0 :=
  box12112_18_gram172_run0_eq

private def box12112_18_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram172_run0 0 0 3 6 (4846927394696) false).map Grid.toRows)
private def box12112_18_gram172_left : Option (Grid 12) := box12112_18_gram172_leftRows.map Grid.ofRows
private theorem box12112_18_gram172_left_eq : splitChild? row12112Orientation.signs box12112_18_gram172_run0 0 0 3 6 (4846927394696) false = box12112_18_gram172_left := by decide +kernel

private def box12112_18_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram172_run0 0 0 3 6 (4846927394696) true).map Grid.toRows)
private def box12112_18_gram172_right : Option (Grid 12) := box12112_18_gram172_rightRows.map Grid.ofRows
private theorem box12112_18_gram172_right_eq : splitChild? row12112Orientation.signs box12112_18_gram172_run0 0 0 3 6 (4846927394696) true = box12112_18_gram172_right := by decide +kernel

private def box12112_18_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram172_left.bind (run row12112Orientation.signs 2 0x75637632))).map Grid.toRows)
private def box12112_18_gram173_run0 : Option (Grid 12) := box12112_18_gram173_run0Rows.map Grid.ofRows
private theorem box12112_18_gram173_run0_eq : (box12112_18_gram172_left.bind (run row12112Orientation.signs 2 0x75637632)) = box12112_18_gram173_run0 := by decide +kernel

private theorem box12112_18_gram173_run : box12112_18_gram172_left.bind (run row12112Orientation.signs 2 0x75637632) = box12112_18_gram173_run0 :=
  box12112_18_gram173_run0_eq

private def box12112_18_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram173_run0 0 0 2 8 (-172801252243288) false).map Grid.toRows)
private def box12112_18_gram173_left : Option (Grid 12) := box12112_18_gram173_leftRows.map Grid.ofRows
private theorem box12112_18_gram173_left_eq : splitChild? row12112Orientation.signs box12112_18_gram173_run0 0 0 2 8 (-172801252243288) false = box12112_18_gram173_left := by decide +kernel

private def box12112_18_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram173_run0 0 0 2 8 (-172801252243288) true).map Grid.toRows)
private def box12112_18_gram173_right : Option (Grid 12) := box12112_18_gram173_rightRows.map Grid.ofRows
private theorem box12112_18_gram173_right_eq : splitChild? row12112Orientation.signs box12112_18_gram173_run0 0 0 2 8 (-172801252243288) true = box12112_18_gram173_right := by decide +kernel

private def box12112_18_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram173_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_18_gram174_run0 : Option (Grid 12) := box12112_18_gram174_run0Rows.map Grid.ofRows
private theorem box12112_18_gram174_run0_eq : (box12112_18_gram173_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_18_gram174_run0 := by decide +kernel

private theorem box12112_18_gram174_run : box12112_18_gram173_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_18_gram174_run0 :=
  box12112_18_gram174_run0_eq

def box12112_18_gram174 : Tree 12 := .close 1 0x8120
private theorem box12112_18_gram174_checked : box12112_18_gram174.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram173_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram174_run (by decide +kernel)

private def box12112_18_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram173_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b372b263b3877285b165b8635082))).map Grid.toRows)
private def box12112_18_gram175_run0 : Option (Grid 12) := box12112_18_gram175_run0Rows.map Grid.ofRows
private theorem box12112_18_gram175_run0_eq : (box12112_18_gram173_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b372b263b3877285b165b8635082)) = box12112_18_gram175_run0 := by decide +kernel

private theorem box12112_18_gram175_run : box12112_18_gram173_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b372b263b3877285b165b8635082) = box12112_18_gram175_run0 :=
  box12112_18_gram175_run0_eq

private def box12112_18_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram175_run0 0 0 2 3 (29394748395956) false).map Grid.toRows)
private def box12112_18_gram175_left : Option (Grid 12) := box12112_18_gram175_leftRows.map Grid.ofRows
private theorem box12112_18_gram175_left_eq : splitChild? row12112Orientation.signs box12112_18_gram175_run0 0 0 2 3 (29394748395956) false = box12112_18_gram175_left := by decide +kernel

private def box12112_18_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram175_run0 0 0 2 3 (29394748395956) true).map Grid.toRows)
private def box12112_18_gram175_right : Option (Grid 12) := box12112_18_gram175_rightRows.map Grid.ofRows
private theorem box12112_18_gram175_right_eq : splitChild? row12112Orientation.signs box12112_18_gram175_run0 0 0 2 3 (29394748395956) true = box12112_18_gram175_right := by decide +kernel

private def box12112_18_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram175_left.bind (run row12112Orientation.signs 32 0x907490547483546374b243b290625062b43270326032927142314031432154ba8496429672857483b563b263645343b2b37291727532b43292714251431054ba6532b43242514051421054ba958692867283b563b26351635382b37291725062865286326532713261322130))).map Grid.toRows)
private def box12112_18_gram176_run0 : Option (Grid 12) := box12112_18_gram176_run0Rows.map Grid.ofRows
private theorem box12112_18_gram176_run0_eq : (box12112_18_gram175_left.bind (run row12112Orientation.signs 32 0x907490547483546374b243b290625062b43270326032927142314031432154ba8496429672857483b563b263645343b2b37291727532b43292714251431054ba6532b43242514051421054ba958692867283b563b26351635382b37291725062865286326532713261322130)) = box12112_18_gram176_run0 := by decide +kernel

private def box12112_18_gram176_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram176_run0.bind (run row12112Orientation.signs 22 0x907490547483546374b243b290625062b43270326032927142314031432154ba8496429672857483b563b263))).map Grid.toRows)
private def box12112_18_gram176_run32 : Option (Grid 12) := box12112_18_gram176_run32Rows.map Grid.ofRows
private theorem box12112_18_gram176_run32_eq : (box12112_18_gram176_run0.bind (run row12112Orientation.signs 22 0x907490547483546374b243b290625062b43270326032927142314031432154ba8496429672857483b563b263)) = box12112_18_gram176_run32 := by decide +kernel

private theorem box12112_18_gram176_run : box12112_18_gram175_left.bind (run row12112Orientation.signs 54 0x907490547483546374b243b290625062b43270326032927142314031432154ba8496429672857483b563b263645343b2b37291727532b43292714251431054ba6532b43242514051421054ba958692867283b563b26351635382b37291725062865286326532713261322130) = box12112_18_gram176_run32 :=
  run_from_eq row12112Orientation.signs 32 22 0x907490547483546374b243b290625062b43270326032927142314031432154ba8496429672857483b563b263645343b2b37291727532b43292714251431054ba6532b43242514051421054ba958692867283b563b26351635382b37291725062865286326532713261322130 box12112_18_gram176_run0_eq (box12112_18_gram176_run32_eq)

def box12112_18_gram176 : Tree 12 := .close 54 0x907490547483546374b243b290625062b43270326032927142314031432154ba8496429672857483b563b263645343b2b37291727532b43292714251431054ba6532b43242514051421054ba958692867283b563b26351635382b37291725062865286326532713261322130
private theorem box12112_18_gram176_checked : box12112_18_gram176.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram175_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram176_run (by decide +kernel)

private def box12112_18_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram175_right.bind (run row12112Orientation.signs 14 0xb1a5a1949183b5635163538293626532b13281326132513292712130))).map Grid.toRows)
private def box12112_18_gram177_run0 : Option (Grid 12) := box12112_18_gram177_run0Rows.map Grid.ofRows
private theorem box12112_18_gram177_run0_eq : (box12112_18_gram175_right.bind (run row12112Orientation.signs 14 0xb1a5a1949183b5635163538293626532b13281326132513292712130)) = box12112_18_gram177_run0 := by decide +kernel

private theorem box12112_18_gram177_run : box12112_18_gram175_right.bind (run row12112Orientation.signs 14 0xb1a5a1949183b5635163538293626532b13281326132513292712130) = box12112_18_gram177_run0 :=
  box12112_18_gram177_run0_eq

def box12112_18_gram177 : Tree 12 := .close 14 0xb1a5a1949183b5635163538293626532b13281326132513292712130
private theorem box12112_18_gram177_checked : box12112_18_gram177.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram175_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram177_run (by decide +kernel)

def box12112_18_gram175 : Tree 12 := .split 16 0xb263b372b263b372b263b372b263b372b263b372b263b3877285b165b8635082 2 3 (29394748395956) box12112_18_gram176 box12112_18_gram177
private theorem box12112_18_gram175_checked : box12112_18_gram175.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram173_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram175_run box12112_18_gram175_left_eq box12112_18_gram175_right_eq box12112_18_gram176_checked box12112_18_gram177_checked

def box12112_18_gram173 : Tree 12 := .split 2 0x75637632 2 8 (-172801252243288) box12112_18_gram174 box12112_18_gram175
private theorem box12112_18_gram173_checked : box12112_18_gram173.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram172_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram173_run box12112_18_gram173_left_eq box12112_18_gram173_right_eq box12112_18_gram174_checked box12112_18_gram175_checked

private def box12112_18_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram172_right.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372b263b37272857563b26351635062763265326132))).map Grid.toRows)
private def box12112_18_gram178_run0 : Option (Grid 12) := box12112_18_gram178_run0Rows.map Grid.ofRows
private theorem box12112_18_gram178_run0_eq : (box12112_18_gram172_right.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372b263b37272857563b26351635062763265326132)) = box12112_18_gram178_run0 := by decide +kernel

private theorem box12112_18_gram178_run : box12112_18_gram172_right.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372b263b37272857563b26351635062763265326132) = box12112_18_gram178_run0 :=
  box12112_18_gram178_run0_eq

private def box12112_18_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram178_run0 0 0 2 8 (-172801252243288) false).map Grid.toRows)
private def box12112_18_gram178_left : Option (Grid 12) := box12112_18_gram178_leftRows.map Grid.ofRows
private theorem box12112_18_gram178_left_eq : splitChild? row12112Orientation.signs box12112_18_gram178_run0 0 0 2 8 (-172801252243288) false = box12112_18_gram178_left := by decide +kernel

private def box12112_18_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram178_run0 0 0 2 8 (-172801252243288) true).map Grid.toRows)
private def box12112_18_gram178_right : Option (Grid 12) := box12112_18_gram178_rightRows.map Grid.ofRows
private theorem box12112_18_gram178_right_eq : splitChild? row12112Orientation.signs box12112_18_gram178_run0 0 0 2 8 (-172801252243288) true = box12112_18_gram178_right := by decide +kernel

private def box12112_18_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram178_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_18_gram179_run0 : Option (Grid 12) := box12112_18_gram179_run0Rows.map Grid.ofRows
private theorem box12112_18_gram179_run0_eq : (box12112_18_gram178_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_18_gram179_run0 := by decide +kernel

private theorem box12112_18_gram179_run : box12112_18_gram178_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_18_gram179_run0 :=
  box12112_18_gram179_run0_eq

def box12112_18_gram179 : Tree 12 := .close 1 0x8120
private theorem box12112_18_gram179_checked : box12112_18_gram179.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram178_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram179_run (by decide +kernel)

private def box12112_18_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram178_right.bind (run row12112Orientation.signs 32 0x319881966194917474b2b43274327431423143104296436564534031431054ba43b2b372b43242514051431054bab43242514051431054bab432713242514051431054bab563b263b372405154ba7285b563b263b3727532b263b372917272859265b263b37293627532958672859265b26381635082b3728652))).map Grid.toRows)
private def box12112_18_gram180_run0 : Option (Grid 12) := box12112_18_gram180_run0Rows.map Grid.ofRows
private theorem box12112_18_gram180_run0_eq : (box12112_18_gram178_right.bind (run row12112Orientation.signs 32 0x319881966194917474b2b43274327431423143104296436564534031431054ba43b2b372b43242514051431054bab43242514051431054bab432713242514051431054bab563b263b372405154ba7285b563b263b3727532b263b372917272859265b263b37293627532958672859265b26381635082b3728652)) = box12112_18_gram180_run0 := by decide +kernel

private def box12112_18_gram180_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram180_run0.bind (run row12112Orientation.signs 29 0x319881966194917474b2b43274327431423143104296436564534031431054ba43b2b372b43242514051431054bab43242514051431054bab432))).map Grid.toRows)
private def box12112_18_gram180_run32 : Option (Grid 12) := box12112_18_gram180_run32Rows.map Grid.ofRows
private theorem box12112_18_gram180_run32_eq : (box12112_18_gram180_run0.bind (run row12112Orientation.signs 29 0x319881966194917474b2b43274327431423143104296436564534031431054ba43b2b372b43242514051431054bab43242514051431054bab432)) = box12112_18_gram180_run32 := by decide +kernel

private theorem box12112_18_gram180_run : box12112_18_gram178_right.bind (run row12112Orientation.signs 61 0x319881966194917474b2b43274327431423143104296436564534031431054ba43b2b372b43242514051431054bab43242514051431054bab432713242514051431054bab563b263b372405154ba7285b563b263b3727532b263b372917272859265b263b37293627532958672859265b26381635082b3728652) = box12112_18_gram180_run32 :=
  run_from_eq row12112Orientation.signs 32 29 0x319881966194917474b2b43274327431423143104296436564534031431054ba43b2b372b43242514051431054bab43242514051431054bab432713242514051431054bab563b263b372405154ba7285b563b263b3727532b263b372917272859265b263b37293627532958672859265b26381635082b3728652 box12112_18_gram180_run0_eq (box12112_18_gram180_run32_eq)

def box12112_18_gram180 : Tree 12 := .close 61 0x319881966194917474b2b43274327431423143104296436564534031431054ba43b2b372b43242514051431054bab43242514051431054bab432713242514051431054bab563b263b372405154ba7285b563b263b3727532b263b372917272859265b263b37293627532958672859265b26381635082b3728652
private theorem box12112_18_gram180_checked : box12112_18_gram180.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram178_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram180_run (by decide +kernel)

def box12112_18_gram178 : Tree 12 := .split 18 0xb263b372b263b372b263b372b263b372b263b37272857563b26351635062763265326132 2 8 (-172801252243288) box12112_18_gram179 box12112_18_gram180
private theorem box12112_18_gram178_checked : box12112_18_gram178.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram172_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram178_run box12112_18_gram178_left_eq box12112_18_gram178_right_eq box12112_18_gram179_checked box12112_18_gram180_checked

def box12112_18_gram172 : Tree 12 := .split 5 0x42107283863251322130 3 6 (4846927394696) box12112_18_gram173 box12112_18_gram178
private theorem box12112_18_gram172_checked : box12112_18_gram172.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram171_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram172_run box12112_18_gram172_left_eq box12112_18_gram172_right_eq box12112_18_gram173_checked box12112_18_gram178_checked

private def box12112_18_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram171_right.bind (run row12112Orientation.signs 18 0x306160316321619881969183865353829362815286326532813261325132603292712130))).map Grid.toRows)
private def box12112_18_gram181_run0 : Option (Grid 12) := box12112_18_gram181_run0Rows.map Grid.ofRows
private theorem box12112_18_gram181_run0_eq : (box12112_18_gram171_right.bind (run row12112Orientation.signs 18 0x306160316321619881969183865353829362815286326532813261325132603292712130)) = box12112_18_gram181_run0 := by decide +kernel

private theorem box12112_18_gram181_run : box12112_18_gram171_right.bind (run row12112Orientation.signs 18 0x306160316321619881969183865353829362815286326532813261325132603292712130) = box12112_18_gram181_run0 :=
  box12112_18_gram181_run0_eq

def box12112_18_gram181 : Tree 12 := .close 18 0x306160316321619881969183865353829362815286326532813261325132603292712130
private theorem box12112_18_gram181_checked : box12112_18_gram181.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram171_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram181_run (by decide +kernel)

def box12112_18_gram171 : Tree 12 := .split 0 0x0 2 3 (35472089929999) box12112_18_gram172 box12112_18_gram181
private theorem box12112_18_gram171_checked : box12112_18_gram171.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram169_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram171_run box12112_18_gram171_left_eq box12112_18_gram171_right_eq box12112_18_gram172_checked box12112_18_gram181_checked

def box12112_18_gram169 : Tree 12 := .split 5 0x72635163516265326132 2 8 (-184300009580317) box12112_18_gram170 box12112_18_gram171
private theorem box12112_18_gram169_checked : box12112_18_gram169.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram151_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram169_run box12112_18_gram169_left_eq box12112_18_gram169_right_eq box12112_18_gram170_checked box12112_18_gram171_checked

def box12112_18_gram151 : Tree 12 := .split 2 0x72832130 3 6 (-7061931244108) box12112_18_gram152 box12112_18_gram169
private theorem box12112_18_gram151_checked : box12112_18_gram151.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram150_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram151_run box12112_18_gram151_left_eq box12112_18_gram151_right_eq box12112_18_gram152_checked box12112_18_gram169_checked

private def box12112_18_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram150_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_18_gram182_run0 : Option (Grid 12) := box12112_18_gram182_run0Rows.map Grid.ofRows
private theorem box12112_18_gram182_run0_eq : (box12112_18_gram150_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_18_gram182_run0 := by decide +kernel

private theorem box12112_18_gram182_run : box12112_18_gram150_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_18_gram182_run0 :=
  box12112_18_gram182_run0_eq

def box12112_18_gram182 : Tree 12 := .close 1 0x8032
private theorem box12112_18_gram182_checked : box12112_18_gram182.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram150_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram182_run (by decide +kernel)

def box12112_18_gram150 : Tree 12 := .split 0 0x0 2 3 (47626772998085) box12112_18_gram151 box12112_18_gram182
theorem box12112_18_gram150_checked : box12112_18_gram150.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram149_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram150_run box12112_18_gram150_left_eq box12112_18_gram150_right_eq box12112_18_gram151_checked box12112_18_gram182_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
