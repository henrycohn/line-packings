module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box16.Bounds

/-! # Gram checks for row 12112 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_16_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram180_left.bind (run row12112Orientation.signs 4 0x5163516265326132))).map Grid.toRows)
private def box12112_16_gram181_run0 : Option (Grid 12) := box12112_16_gram181_run0Rows.map Grid.ofRows
private theorem box12112_16_gram181_run0_eq : (box12112_16_gram180_left.bind (run row12112Orientation.signs 4 0x5163516265326132)) = box12112_16_gram181_run0 := by decide +kernel

private theorem box12112_16_gram181_run : box12112_16_gram180_left.bind (run row12112Orientation.signs 4 0x5163516265326132) = box12112_16_gram181_run0 :=
  box12112_16_gram181_run0_eq

private def box12112_16_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram181_run0 0 0 2 8 (-137666693116436) false).map Grid.toRows)
private def box12112_16_gram181_left : Option (Grid 12) := box12112_16_gram181_leftRows.map Grid.ofRows
private theorem box12112_16_gram181_left_eq : splitChild? row12112Orientation.signs box12112_16_gram181_run0 0 0 2 8 (-137666693116436) false = box12112_16_gram181_left := by decide +kernel

private def box12112_16_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram181_run0 0 0 2 8 (-137666693116436) true).map Grid.toRows)
private def box12112_16_gram181_right : Option (Grid 12) := box12112_16_gram181_rightRows.map Grid.ofRows
private theorem box12112_16_gram181_right_eq : splitChild? row12112Orientation.signs box12112_16_gram181_run0 0 0 2 8 (-137666693116436) true = box12112_16_gram181_right := by decide +kernel

private theorem box12112_16_gram182_run : box12112_16_gram181_left.bind (run row12112Orientation.signs 0 0x0) = box12112_16_gram181_left :=
  run_from_zero row12112Orientation.signs 0 box12112_16_gram181_left

private def box12112_16_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram181_left 0 0 2 3 (36109087950165) false).map Grid.toRows)
private def box12112_16_gram182_left : Option (Grid 12) := box12112_16_gram182_leftRows.map Grid.ofRows
private theorem box12112_16_gram182_left_eq : splitChild? row12112Orientation.signs box12112_16_gram181_left 0 0 2 3 (36109087950165) false = box12112_16_gram182_left := by decide +kernel

private def box12112_16_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram181_left 0 0 2 3 (36109087950165) true).map Grid.toRows)
private def box12112_16_gram182_right : Option (Grid 12) := box12112_16_gram182_rightRows.map Grid.ofRows
private theorem box12112_16_gram182_right_eq : splitChild? row12112Orientation.signs box12112_16_gram181_left 0 0 2 3 (36109087950165) true = box12112_16_gram182_right := by decide +kernel

private def box12112_16_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram182_left.bind (run row12112Orientation.signs 6 0x768372838652863265322130))).map Grid.toRows)
private def box12112_16_gram183_run0 : Option (Grid 12) := box12112_16_gram183_run0Rows.map Grid.ofRows
private theorem box12112_16_gram183_run0_eq : (box12112_16_gram182_left.bind (run row12112Orientation.signs 6 0x768372838652863265322130)) = box12112_16_gram183_run0 := by decide +kernel

private theorem box12112_16_gram183_run : box12112_16_gram182_left.bind (run row12112Orientation.signs 6 0x768372838652863265322130) = box12112_16_gram183_run0 :=
  box12112_16_gram183_run0_eq

private def box12112_16_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram183_run0 0 0 3 6 (-19883711533846) false).map Grid.toRows)
private def box12112_16_gram183_left : Option (Grid 12) := box12112_16_gram183_leftRows.map Grid.ofRows
private theorem box12112_16_gram183_left_eq : splitChild? row12112Orientation.signs box12112_16_gram183_run0 0 0 3 6 (-19883711533846) false = box12112_16_gram183_left := by decide +kernel

private def box12112_16_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram183_run0 0 0 3 6 (-19883711533846) true).map Grid.toRows)
private def box12112_16_gram183_right : Option (Grid 12) := box12112_16_gram183_rightRows.map Grid.ofRows
private theorem box12112_16_gram183_right_eq : splitChild? row12112Orientation.signs box12112_16_gram183_run0 0 0 3 6 (-19883711533846) true = box12112_16_gram183_right := by decide +kernel

private def box12112_16_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram183_left.bind (run row12112Orientation.signs 5 0x72857532756372637632))).map Grid.toRows)
private def box12112_16_gram184_run0 : Option (Grid 12) := box12112_16_gram184_run0Rows.map Grid.ofRows
private theorem box12112_16_gram184_run0_eq : (box12112_16_gram183_left.bind (run row12112Orientation.signs 5 0x72857532756372637632)) = box12112_16_gram184_run0 := by decide +kernel

private theorem box12112_16_gram184_run : box12112_16_gram183_left.bind (run row12112Orientation.signs 5 0x72857532756372637632) = box12112_16_gram184_run0 :=
  box12112_16_gram184_run0_eq

private def box12112_16_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram184_run0 0 0 2 8 (-149210258988271) false).map Grid.toRows)
private def box12112_16_gram184_left : Option (Grid 12) := box12112_16_gram184_leftRows.map Grid.ofRows
private theorem box12112_16_gram184_left_eq : splitChild? row12112Orientation.signs box12112_16_gram184_run0 0 0 2 8 (-149210258988271) false = box12112_16_gram184_left := by decide +kernel

private def box12112_16_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram184_run0 0 0 2 8 (-149210258988271) true).map Grid.toRows)
private def box12112_16_gram184_right : Option (Grid 12) := box12112_16_gram184_rightRows.map Grid.ofRows
private theorem box12112_16_gram184_right_eq : splitChild? row12112Orientation.signs box12112_16_gram184_run0 0 0 2 8 (-149210258988271) true = box12112_16_gram184_right := by decide +kernel

private theorem box12112_16_gram185_run : box12112_16_gram184_left.bind (run row12112Orientation.signs 0 0x0) = box12112_16_gram184_left :=
  run_from_zero row12112Orientation.signs 0 box12112_16_gram184_left

private def box12112_16_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram184_left 0 0 2 3 (29170061174128) false).map Grid.toRows)
private def box12112_16_gram185_left : Option (Grid 12) := box12112_16_gram185_leftRows.map Grid.ofRows
private theorem box12112_16_gram185_left_eq : splitChild? row12112Orientation.signs box12112_16_gram184_left 0 0 2 3 (29170061174128) false = box12112_16_gram185_left := by decide +kernel

private def box12112_16_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram184_left 0 0 2 3 (29170061174128) true).map Grid.toRows)
private def box12112_16_gram185_right : Option (Grid 12) := box12112_16_gram185_rightRows.map Grid.ofRows
private theorem box12112_16_gram185_right_eq : splitChild? row12112Orientation.signs box12112_16_gram184_left 0 0 2 3 (29170061174128) true = box12112_16_gram185_right := by decide +kernel

private def box12112_16_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram185_left.bind (run row12112Orientation.signs 25 0xb1a5b13251bab1a5b563b263b372b172a194b263b1635163b37291726532713251329286b276768372835382863261322130))).map Grid.toRows)
private def box12112_16_gram186_run0 : Option (Grid 12) := box12112_16_gram186_run0Rows.map Grid.ofRows
private theorem box12112_16_gram186_run0_eq : (box12112_16_gram185_left.bind (run row12112Orientation.signs 25 0xb1a5b13251bab1a5b563b263b372b172a194b263b1635163b37291726532713251329286b276768372835382863261322130)) = box12112_16_gram186_run0 := by decide +kernel

private theorem box12112_16_gram186_run : box12112_16_gram185_left.bind (run row12112Orientation.signs 25 0xb1a5b13251bab1a5b563b263b372b172a194b263b1635163b37291726532713251329286b276768372835382863261322130) = box12112_16_gram186_run0 :=
  box12112_16_gram186_run0_eq

def box12112_16_gram186 : Tree 12 := .close 25 0xb1a5b13251bab1a5b563b263b372b172a194b263b1635163b37291726532713251329286b276768372835382863261322130
private theorem box12112_16_gram186_checked : box12112_16_gram186.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram185_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram186_run (by decide +kernel)

private def box12112_16_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram185_right.bind (run row12112Orientation.signs 32 0x42b3b2634263b37243614231648042104398b263b37284914391408140314398b263b3729172936271328491927181969286b276768372839183816393628632813271326132603292712130))).map Grid.toRows)
private def box12112_16_gram187_run0 : Option (Grid 12) := box12112_16_gram187_run0Rows.map Grid.ofRows
private theorem box12112_16_gram187_run0_eq : (box12112_16_gram185_right.bind (run row12112Orientation.signs 32 0x42b3b2634263b37243614231648042104398b263b37284914391408140314398b263b3729172936271328491927181969286b276768372839183816393628632813271326132603292712130)) = box12112_16_gram187_run0 := by decide +kernel

private def box12112_16_gram187_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram187_run0.bind (run row12112Orientation.signs 6 0x42b3b2634263b37243614231))).map Grid.toRows)
private def box12112_16_gram187_run32 : Option (Grid 12) := box12112_16_gram187_run32Rows.map Grid.ofRows
private theorem box12112_16_gram187_run32_eq : (box12112_16_gram187_run0.bind (run row12112Orientation.signs 6 0x42b3b2634263b37243614231)) = box12112_16_gram187_run32 := by decide +kernel

private theorem box12112_16_gram187_run : box12112_16_gram185_right.bind (run row12112Orientation.signs 38 0x42b3b2634263b37243614231648042104398b263b37284914391408140314398b263b3729172936271328491927181969286b276768372839183816393628632813271326132603292712130) = box12112_16_gram187_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0x42b3b2634263b37243614231648042104398b263b37284914391408140314398b263b3729172936271328491927181969286b276768372839183816393628632813271326132603292712130 box12112_16_gram187_run0_eq (box12112_16_gram187_run32_eq)

def box12112_16_gram187 : Tree 12 := .close 38 0x42b3b2634263b37243614231648042104398b263b37284914391408140314398b263b3729172936271328491927181969286b276768372839183816393628632813271326132603292712130
private theorem box12112_16_gram187_checked : box12112_16_gram187.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram185_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram187_run (by decide +kernel)

def box12112_16_gram185 : Tree 12 := .split 0 0x0 2 3 (29170061174128) box12112_16_gram186 box12112_16_gram187
private theorem box12112_16_gram185_checked : box12112_16_gram185.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram184_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram185_run box12112_16_gram185_left_eq box12112_16_gram185_right_eq box12112_16_gram186_checked box12112_16_gram187_checked

private def box12112_16_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram184_right.bind (run row12112Orientation.signs 15 0xa2b8a8b5b873b832b532b263b372b263b372b276b1657683728353828632))).map Grid.toRows)
private def box12112_16_gram188_run0 : Option (Grid 12) := box12112_16_gram188_run0Rows.map Grid.ofRows
private theorem box12112_16_gram188_run0_eq : (box12112_16_gram184_right.bind (run row12112Orientation.signs 15 0xa2b8a8b5b873b832b532b263b372b263b372b276b1657683728353828632)) = box12112_16_gram188_run0 := by decide +kernel

private theorem box12112_16_gram188_run : box12112_16_gram184_right.bind (run row12112Orientation.signs 15 0xa2b8a8b5b873b832b532b263b372b263b372b276b1657683728353828632) = box12112_16_gram188_run0 :=
  box12112_16_gram188_run0_eq

private def box12112_16_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram188_run0 0 0 2 3 (29170061174128) false).map Grid.toRows)
private def box12112_16_gram188_left : Option (Grid 12) := box12112_16_gram188_leftRows.map Grid.ofRows
private theorem box12112_16_gram188_left_eq : splitChild? row12112Orientation.signs box12112_16_gram188_run0 0 0 2 3 (29170061174128) false = box12112_16_gram188_left := by decide +kernel

private def box12112_16_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram188_run0 0 0 2 3 (29170061174128) true).map Grid.toRows)
private def box12112_16_gram188_right : Option (Grid 12) := box12112_16_gram188_rightRows.map Grid.ofRows
private theorem box12112_16_gram188_right_eq : splitChild? row12112Orientation.signs box12112_16_gram188_run0 0 0 2 3 (29170061174128) true = box12112_16_gram188_right := by decide +kernel

private def box12112_16_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram188_left.bind (run row12112Orientation.signs 16 0x51baa1b8b1a5b873b563816351635382b372a15286326532b132613251322130))).map Grid.toRows)
private def box12112_16_gram189_run0 : Option (Grid 12) := box12112_16_gram189_run0Rows.map Grid.ofRows
private theorem box12112_16_gram189_run0_eq : (box12112_16_gram188_left.bind (run row12112Orientation.signs 16 0x51baa1b8b1a5b873b563816351635382b372a15286326532b132613251322130)) = box12112_16_gram189_run0 := by decide +kernel

private theorem box12112_16_gram189_run : box12112_16_gram188_left.bind (run row12112Orientation.signs 16 0x51baa1b8b1a5b873b563816351635382b372a15286326532b132613251322130) = box12112_16_gram189_run0 :=
  box12112_16_gram189_run0_eq

def box12112_16_gram189 : Tree 12 := .close 16 0x51baa1b8b1a5b873b563816351635382b372a15286326532b132613251322130
private theorem box12112_16_gram189_checked : box12112_16_gram189.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram188_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram189_run (by decide +kernel)

private def box12112_16_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram188_right.bind (run row12112Orientation.signs 5 0xb1a5a152b13251322130))).map Grid.toRows)
private def box12112_16_gram190_run0 : Option (Grid 12) := box12112_16_gram190_run0Rows.map Grid.ofRows
private theorem box12112_16_gram190_run0_eq : (box12112_16_gram188_right.bind (run row12112Orientation.signs 5 0xb1a5a152b13251322130)) = box12112_16_gram190_run0 := by decide +kernel

private theorem box12112_16_gram190_run : box12112_16_gram188_right.bind (run row12112Orientation.signs 5 0xb1a5a152b13251322130) = box12112_16_gram190_run0 :=
  box12112_16_gram190_run0_eq

def box12112_16_gram190 : Tree 12 := .close 5 0xb1a5a152b13251322130
private theorem box12112_16_gram190_checked : box12112_16_gram190.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram188_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram190_run (by decide +kernel)

def box12112_16_gram188 : Tree 12 := .split 15 0xa2b8a8b5b873b832b532b263b372b263b372b276b1657683728353828632 2 3 (29170061174128) box12112_16_gram189 box12112_16_gram190
private theorem box12112_16_gram188_checked : box12112_16_gram188.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram184_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram188_run box12112_16_gram188_left_eq box12112_16_gram188_right_eq box12112_16_gram189_checked box12112_16_gram190_checked

def box12112_16_gram184 : Tree 12 := .split 5 0x72857532756372637632 2 8 (-149210258988271) box12112_16_gram185 box12112_16_gram188
private theorem box12112_16_gram184_checked : box12112_16_gram184.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram183_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram184_run box12112_16_gram184_left_eq box12112_16_gram184_right_eq box12112_16_gram185_checked box12112_16_gram188_checked

private def box12112_16_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram183_right.bind (run row12112Orientation.signs 7 0x7632728372857532728575636132))).map Grid.toRows)
private def box12112_16_gram191_run0 : Option (Grid 12) := box12112_16_gram191_run0Rows.map Grid.ofRows
private theorem box12112_16_gram191_run0_eq : (box12112_16_gram183_right.bind (run row12112Orientation.signs 7 0x7632728372857532728575636132)) = box12112_16_gram191_run0 := by decide +kernel

private theorem box12112_16_gram191_run : box12112_16_gram183_right.bind (run row12112Orientation.signs 7 0x7632728372857532728575636132) = box12112_16_gram191_run0 :=
  box12112_16_gram191_run0_eq

private def box12112_16_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram191_run0 0 0 2 8 (-149210258988271) false).map Grid.toRows)
private def box12112_16_gram191_left : Option (Grid 12) := box12112_16_gram191_leftRows.map Grid.ofRows
private theorem box12112_16_gram191_left_eq : splitChild? row12112Orientation.signs box12112_16_gram191_run0 0 0 2 8 (-149210258988271) false = box12112_16_gram191_left := by decide +kernel

private def box12112_16_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram191_run0 0 0 2 8 (-149210258988271) true).map Grid.toRows)
private def box12112_16_gram191_right : Option (Grid 12) := box12112_16_gram191_rightRows.map Grid.ofRows
private theorem box12112_16_gram191_right_eq : splitChild? row12112Orientation.signs box12112_16_gram191_run0 0 0 2 8 (-149210258988271) true = box12112_16_gram191_right := by decide +kernel

private def box12112_16_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram191_left.bind (run row12112Orientation.signs 13 0xb372b263b163b372b263b372b263b372b263b376768372838632))).map Grid.toRows)
private def box12112_16_gram192_run0 : Option (Grid 12) := box12112_16_gram192_run0Rows.map Grid.ofRows
private theorem box12112_16_gram192_run0_eq : (box12112_16_gram191_left.bind (run row12112Orientation.signs 13 0xb372b263b163b372b263b372b263b372b263b376768372838632)) = box12112_16_gram192_run0 := by decide +kernel

private theorem box12112_16_gram192_run : box12112_16_gram191_left.bind (run row12112Orientation.signs 13 0xb372b263b163b372b263b372b263b372b263b376768372838632) = box12112_16_gram192_run0 :=
  box12112_16_gram192_run0_eq

private def box12112_16_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram192_run0 0 0 2 3 (29170061174128) false).map Grid.toRows)
private def box12112_16_gram192_left : Option (Grid 12) := box12112_16_gram192_leftRows.map Grid.ofRows
private theorem box12112_16_gram192_left_eq : splitChild? row12112Orientation.signs box12112_16_gram192_run0 0 0 2 3 (29170061174128) false = box12112_16_gram192_left := by decide +kernel

private def box12112_16_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram192_run0 0 0 2 3 (29170061174128) true).map Grid.toRows)
private def box12112_16_gram192_right : Option (Grid 12) := box12112_16_gram192_rightRows.map Grid.ofRows
private theorem box12112_16_gram192_right_eq : splitChild? row12112Orientation.signs box12112_16_gram192_run0 0 0 2 3 (29170061174128) true = box12112_16_gram192_right := by decide +kernel

private def box12112_16_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram192_left.bind (run row12112Orientation.signs 27 0xb194b983b832b432b13242314310b26343b2b972b372917242514051421054ba92867283b563b2635163538286326532613250322130))).map Grid.toRows)
private def box12112_16_gram193_run0 : Option (Grid 12) := box12112_16_gram193_run0Rows.map Grid.ofRows
private theorem box12112_16_gram193_run0_eq : (box12112_16_gram192_left.bind (run row12112Orientation.signs 27 0xb194b983b832b432b13242314310b26343b2b972b372917242514051421054ba92867283b563b2635163538286326532613250322130)) = box12112_16_gram193_run0 := by decide +kernel

private theorem box12112_16_gram193_run : box12112_16_gram192_left.bind (run row12112Orientation.signs 27 0xb194b983b832b432b13242314310b26343b2b972b372917242514051421054ba92867283b563b2635163538286326532613250322130) = box12112_16_gram193_run0 :=
  box12112_16_gram193_run0_eq

def box12112_16_gram193 : Tree 12 := .close 27 0xb194b983b832b432b13242314310b26343b2b972b372917242514051421054ba92867283b563b2635163538286326532613250322130
private theorem box12112_16_gram193_checked : box12112_16_gram193.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram192_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram193_run (by decide +kernel)

private def box12112_16_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram192_right.bind (run row12112Orientation.signs 10 0xb1a5a19491839362b532b1328132513292712130))).map Grid.toRows)
private def box12112_16_gram194_run0 : Option (Grid 12) := box12112_16_gram194_run0Rows.map Grid.ofRows
private theorem box12112_16_gram194_run0_eq : (box12112_16_gram192_right.bind (run row12112Orientation.signs 10 0xb1a5a19491839362b532b1328132513292712130)) = box12112_16_gram194_run0 := by decide +kernel

private theorem box12112_16_gram194_run : box12112_16_gram192_right.bind (run row12112Orientation.signs 10 0xb1a5a19491839362b532b1328132513292712130) = box12112_16_gram194_run0 :=
  box12112_16_gram194_run0_eq

def box12112_16_gram194 : Tree 12 := .close 10 0xb1a5a19491839362b532b1328132513292712130
private theorem box12112_16_gram194_checked : box12112_16_gram194.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram192_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram194_run (by decide +kernel)

def box12112_16_gram192 : Tree 12 := .split 13 0xb372b263b163b372b263b372b263b372b263b376768372838632 2 3 (29170061174128) box12112_16_gram193 box12112_16_gram194
private theorem box12112_16_gram192_checked : box12112_16_gram192.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram191_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram192_run box12112_16_gram192_left_eq box12112_16_gram192_right_eq box12112_16_gram193_checked box12112_16_gram194_checked

private def box12112_16_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram191_right.bind (run row12112Orientation.signs 27 0x51baa1b8b1a5a1525132a2b85386a8b5b873b563b2635163b372b8326532b132b263b372b263b163b372b27676837283816353828632))).map Grid.toRows)
private def box12112_16_gram195_run0 : Option (Grid 12) := box12112_16_gram195_run0Rows.map Grid.ofRows
private theorem box12112_16_gram195_run0_eq : (box12112_16_gram191_right.bind (run row12112Orientation.signs 27 0x51baa1b8b1a5a1525132a2b85386a8b5b873b563b2635163b372b8326532b132b263b372b263b163b372b27676837283816353828632)) = box12112_16_gram195_run0 := by decide +kernel

private theorem box12112_16_gram195_run : box12112_16_gram191_right.bind (run row12112Orientation.signs 27 0x51baa1b8b1a5a1525132a2b85386a8b5b873b563b2635163b372b8326532b132b263b372b263b163b372b27676837283816353828632) = box12112_16_gram195_run0 :=
  box12112_16_gram195_run0_eq

def box12112_16_gram195 : Tree 12 := .close 27 0x51baa1b8b1a5a1525132a2b85386a8b5b873b563b2635163b372b8326532b132b263b372b263b163b372b27676837283816353828632
private theorem box12112_16_gram195_checked : box12112_16_gram195.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram191_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram195_run (by decide +kernel)

def box12112_16_gram191 : Tree 12 := .split 7 0x7632728372857532728575636132 2 8 (-149210258988271) box12112_16_gram192 box12112_16_gram195
private theorem box12112_16_gram191_checked : box12112_16_gram191.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram183_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram191_run box12112_16_gram191_left_eq box12112_16_gram191_right_eq box12112_16_gram192_checked box12112_16_gram195_checked

def box12112_16_gram183 : Tree 12 := .split 6 0x768372838652863265322130 3 6 (-19883711533846) box12112_16_gram184 box12112_16_gram191
private theorem box12112_16_gram183_checked : box12112_16_gram183.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram182_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram183_run box12112_16_gram183_left_eq box12112_16_gram183_right_eq box12112_16_gram184_checked box12112_16_gram191_checked

private def box12112_16_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram182_right.bind (run row12112Orientation.signs 12 0x713292717285753272857532728575217283726351322130))).map Grid.toRows)
private def box12112_16_gram196_run0 : Option (Grid 12) := box12112_16_gram196_run0Rows.map Grid.ofRows
private theorem box12112_16_gram196_run0_eq : (box12112_16_gram182_right.bind (run row12112Orientation.signs 12 0x713292717285753272857532728575217283726351322130)) = box12112_16_gram196_run0 := by decide +kernel

private theorem box12112_16_gram196_run : box12112_16_gram182_right.bind (run row12112Orientation.signs 12 0x713292717285753272857532728575217283726351322130) = box12112_16_gram196_run0 :=
  box12112_16_gram196_run0_eq

private def box12112_16_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram196_run0 0 0 3 6 (-19883711533846) false).map Grid.toRows)
private def box12112_16_gram196_left : Option (Grid 12) := box12112_16_gram196_leftRows.map Grid.ofRows
private theorem box12112_16_gram196_left_eq : splitChild? row12112Orientation.signs box12112_16_gram196_run0 0 0 3 6 (-19883711533846) false = box12112_16_gram196_left := by decide +kernel

private def box12112_16_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram196_run0 0 0 3 6 (-19883711533846) true).map Grid.toRows)
private def box12112_16_gram196_right : Option (Grid 12) := box12112_16_gram196_rightRows.map Grid.ofRows
private theorem box12112_16_gram196_right_eq : splitChild? row12112Orientation.signs box12112_16_gram196_run0 0 0 3 6 (-19883711533846) true = box12112_16_gram196_right := by decide +kernel

private def box12112_16_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram196_left.bind (run row12112Orientation.signs 7 0xb165867393629062506261326032))).map Grid.toRows)
private def box12112_16_gram197_run0 : Option (Grid 12) := box12112_16_gram197_run0Rows.map Grid.ofRows
private theorem box12112_16_gram197_run0_eq : (box12112_16_gram196_left.bind (run row12112Orientation.signs 7 0xb165867393629062506261326032)) = box12112_16_gram197_run0 := by decide +kernel

private theorem box12112_16_gram197_run : box12112_16_gram196_left.bind (run row12112Orientation.signs 7 0xb165867393629062506261326032) = box12112_16_gram197_run0 :=
  box12112_16_gram197_run0_eq

private def box12112_16_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram197_run0 0 0 2 8 (-149210258988271) false).map Grid.toRows)
private def box12112_16_gram197_left : Option (Grid 12) := box12112_16_gram197_leftRows.map Grid.ofRows
private theorem box12112_16_gram197_left_eq : splitChild? row12112Orientation.signs box12112_16_gram197_run0 0 0 2 8 (-149210258988271) false = box12112_16_gram197_left := by decide +kernel

private def box12112_16_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram197_run0 0 0 2 8 (-149210258988271) true).map Grid.toRows)
private def box12112_16_gram197_right : Option (Grid 12) := box12112_16_gram197_rightRows.map Grid.ofRows
private theorem box12112_16_gram197_right_eq : splitChild? row12112Orientation.signs box12112_16_gram197_run0 0 0 2 8 (-149210258988271) true = box12112_16_gram197_right := by decide +kernel

private def box12112_16_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram197_left.bind (run row12112Orientation.signs 11 0x63216198819681638692927192867283918386328132))).map Grid.toRows)
private def box12112_16_gram198_run0 : Option (Grid 12) := box12112_16_gram198_run0Rows.map Grid.ofRows
private theorem box12112_16_gram198_run0_eq : (box12112_16_gram197_left.bind (run row12112Orientation.signs 11 0x63216198819681638692927192867283918386328132)) = box12112_16_gram198_run0 := by decide +kernel

private theorem box12112_16_gram198_run : box12112_16_gram197_left.bind (run row12112Orientation.signs 11 0x63216198819681638692927192867283918386328132) = box12112_16_gram198_run0 :=
  box12112_16_gram198_run0_eq

def box12112_16_gram198 : Tree 12 := .close 11 0x63216198819681638692927192867283918386328132
private theorem box12112_16_gram198_checked : box12112_16_gram198.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram197_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram198_run (by decide +kernel)

private def box12112_16_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram197_right.bind (run row12112Orientation.signs 6 0x907170327283918386528132))).map Grid.toRows)
private def box12112_16_gram199_run0 : Option (Grid 12) := box12112_16_gram199_run0Rows.map Grid.ofRows
private theorem box12112_16_gram199_run0_eq : (box12112_16_gram197_right.bind (run row12112Orientation.signs 6 0x907170327283918386528132)) = box12112_16_gram199_run0 := by decide +kernel

private theorem box12112_16_gram199_run : box12112_16_gram197_right.bind (run row12112Orientation.signs 6 0x907170327283918386528132) = box12112_16_gram199_run0 :=
  box12112_16_gram199_run0_eq

private def box12112_16_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram199_run0 0 0 2 3 (43048114726202) false).map Grid.toRows)
private def box12112_16_gram199_left : Option (Grid 12) := box12112_16_gram199_leftRows.map Grid.ofRows
private theorem box12112_16_gram199_left_eq : splitChild? row12112Orientation.signs box12112_16_gram199_run0 0 0 2 3 (43048114726202) false = box12112_16_gram199_left := by decide +kernel

private def box12112_16_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram199_run0 0 0 2 3 (43048114726202) true).map Grid.toRows)
private def box12112_16_gram199_right : Option (Grid 12) := box12112_16_gram199_rightRows.map Grid.ofRows
private theorem box12112_16_gram199_right_eq : splitChild? row12112Orientation.signs box12112_16_gram199_run0 0 0 2 3 (43048114726202) true = box12112_16_gram199_right := by decide +kernel

private def box12112_16_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram199_left.bind (run row12112Orientation.signs 16 0x21b7b1a5b563b263b372653271325132b276a194768372839183538293628632))).map Grid.toRows)
private def box12112_16_gram200_run0 : Option (Grid 12) := box12112_16_gram200_run0Rows.map Grid.ofRows
private theorem box12112_16_gram200_run0_eq : (box12112_16_gram199_left.bind (run row12112Orientation.signs 16 0x21b7b1a5b563b263b372653271325132b276a194768372839183538293628632)) = box12112_16_gram200_run0 := by decide +kernel

private theorem box12112_16_gram200_run : box12112_16_gram199_left.bind (run row12112Orientation.signs 16 0x21b7b1a5b563b263b372653271325132b276a194768372839183538293628632) = box12112_16_gram200_run0 :=
  box12112_16_gram200_run0_eq

def box12112_16_gram200 : Tree 12 := .close 16 0x21b7b1a5b563b263b372653271325132b276a194768372839183538293628632
private theorem box12112_16_gram200_checked : box12112_16_gram200.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram199_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram200_run (by decide +kernel)

private def box12112_16_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram199_right.bind (run row12112Orientation.signs 18 0x849184618690619881969065918395828652815280528632653281326132603250322130))).map Grid.toRows)
private def box12112_16_gram201_run0 : Option (Grid 12) := box12112_16_gram201_run0Rows.map Grid.ofRows
private theorem box12112_16_gram201_run0_eq : (box12112_16_gram199_right.bind (run row12112Orientation.signs 18 0x849184618690619881969065918395828652815280528632653281326132603250322130)) = box12112_16_gram201_run0 := by decide +kernel

private theorem box12112_16_gram201_run : box12112_16_gram199_right.bind (run row12112Orientation.signs 18 0x849184618690619881969065918395828652815280528632653281326132603250322130) = box12112_16_gram201_run0 :=
  box12112_16_gram201_run0_eq

def box12112_16_gram201 : Tree 12 := .close 18 0x849184618690619881969065918395828652815280528632653281326132603250322130
private theorem box12112_16_gram201_checked : box12112_16_gram201.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram199_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram201_run (by decide +kernel)

def box12112_16_gram199 : Tree 12 := .split 6 0x907170327283918386528132 2 3 (43048114726202) box12112_16_gram200 box12112_16_gram201
private theorem box12112_16_gram199_checked : box12112_16_gram199.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram197_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram199_run box12112_16_gram199_left_eq box12112_16_gram199_right_eq box12112_16_gram200_checked box12112_16_gram201_checked

def box12112_16_gram197 : Tree 12 := .split 7 0xb165867393629062506261326032 2 8 (-149210258988271) box12112_16_gram198 box12112_16_gram199
private theorem box12112_16_gram197_checked : box12112_16_gram197.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram196_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram197_run box12112_16_gram197_left_eq box12112_16_gram197_right_eq box12112_16_gram198_checked box12112_16_gram199_checked

private def box12112_16_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram196_right.bind (run row12112Orientation.signs 8 0x5032b165506393628652653261326032))).map Grid.toRows)
private def box12112_16_gram202_run0 : Option (Grid 12) := box12112_16_gram202_run0Rows.map Grid.ofRows
private theorem box12112_16_gram202_run0_eq : (box12112_16_gram196_right.bind (run row12112Orientation.signs 8 0x5032b165506393628652653261326032)) = box12112_16_gram202_run0 := by decide +kernel

private theorem box12112_16_gram202_run : box12112_16_gram196_right.bind (run row12112Orientation.signs 8 0x5032b165506393628652653261326032) = box12112_16_gram202_run0 :=
  box12112_16_gram202_run0_eq

private def box12112_16_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram202_run0 0 0 2 8 (-149210258988271) false).map Grid.toRows)
private def box12112_16_gram202_left : Option (Grid 12) := box12112_16_gram202_leftRows.map Grid.ofRows
private theorem box12112_16_gram202_left_eq : splitChild? row12112Orientation.signs box12112_16_gram202_run0 0 0 2 8 (-149210258988271) false = box12112_16_gram202_left := by decide +kernel

private def box12112_16_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram202_run0 0 0 2 8 (-149210258988271) true).map Grid.toRows)
private def box12112_16_gram202_right : Option (Grid 12) := box12112_16_gram202_rightRows.map Grid.ofRows
private theorem box12112_16_gram202_right_eq : splitChild? row12112Orientation.signs box12112_16_gram202_run0 0 0 2 8 (-149210258988271) true = box12112_16_gram202_right := by decide +kernel

private def box12112_16_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram202_left.bind (run row12112Orientation.signs 32 0x9862927186418690849064806198819692869065718386929582849140819271907140316198819692867285906591838692936275327132703284914391927192867285728391838152805286328132))).map Grid.toRows)
private def box12112_16_gram203_run0 : Option (Grid 12) := box12112_16_gram203_run0Rows.map Grid.ofRows
private theorem box12112_16_gram203_run0_eq : (box12112_16_gram202_left.bind (run row12112Orientation.signs 32 0x9862927186418690849064806198819692869065718386929582849140819271907140316198819692867285906591838692936275327132703284914391927192867285728391838152805286328132)) = box12112_16_gram203_run0 := by decide +kernel

private def box12112_16_gram203_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram203_run0.bind (run row12112Orientation.signs 8 0x98629271864186908490648061988196))).map Grid.toRows)
private def box12112_16_gram203_run32 : Option (Grid 12) := box12112_16_gram203_run32Rows.map Grid.ofRows
private theorem box12112_16_gram203_run32_eq : (box12112_16_gram203_run0.bind (run row12112Orientation.signs 8 0x98629271864186908490648061988196)) = box12112_16_gram203_run32 := by decide +kernel

private theorem box12112_16_gram203_run : box12112_16_gram202_left.bind (run row12112Orientation.signs 40 0x9862927186418690849064806198819692869065718386929582849140819271907140316198819692867285906591838692936275327132703284914391927192867285728391838152805286328132) = box12112_16_gram203_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0x9862927186418690849064806198819692869065718386929582849140819271907140316198819692867285906591838692936275327132703284914391927192867285728391838152805286328132 box12112_16_gram203_run0_eq (box12112_16_gram203_run32_eq)

def box12112_16_gram203 : Tree 12 := .close 40 0x9862927186418690849064806198819692869065718386929582849140819271907140316198819692867285906591838692936275327132703284914391927192867285728391838152805286328132
private theorem box12112_16_gram203_checked : box12112_16_gram203.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram202_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram203_run (by decide +kernel)

private def box12112_16_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram202_right.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_16_gram204_run0 : Option (Grid 12) := box12112_16_gram204_run0Rows.map Grid.ofRows
private theorem box12112_16_gram204_run0_eq : (box12112_16_gram202_right.bind (run row12112Orientation.signs 1 0x8652)) = box12112_16_gram204_run0 := by decide +kernel

private theorem box12112_16_gram204_run : box12112_16_gram202_right.bind (run row12112Orientation.signs 1 0x8652) = box12112_16_gram204_run0 :=
  box12112_16_gram204_run0_eq

private def box12112_16_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram204_run0 0 0 2 3 (43048114726202) false).map Grid.toRows)
private def box12112_16_gram204_left : Option (Grid 12) := box12112_16_gram204_leftRows.map Grid.ofRows
private theorem box12112_16_gram204_left_eq : splitChild? row12112Orientation.signs box12112_16_gram204_run0 0 0 2 3 (43048114726202) false = box12112_16_gram204_left := by decide +kernel

private def box12112_16_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram204_run0 0 0 2 3 (43048114726202) true).map Grid.toRows)
private def box12112_16_gram204_right : Option (Grid 12) := box12112_16_gram204_rightRows.map Grid.ofRows
private theorem box12112_16_gram204_right_eq : splitChild? row12112Orientation.signs box12112_16_gram204_run0 0 0 2 3 (43048114726202) true = box12112_16_gram204_right := by decide +kernel

private def box12112_16_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram204_left.bind (run row12112Orientation.signs 17 0xb1a5b563b372b172653271325132b276a19476837283918353829362863281322130))).map Grid.toRows)
private def box12112_16_gram205_run0 : Option (Grid 12) := box12112_16_gram205_run0Rows.map Grid.ofRows
private theorem box12112_16_gram205_run0_eq : (box12112_16_gram204_left.bind (run row12112Orientation.signs 17 0xb1a5b563b372b172653271325132b276a19476837283918353829362863281322130)) = box12112_16_gram205_run0 := by decide +kernel

private theorem box12112_16_gram205_run : box12112_16_gram204_left.bind (run row12112Orientation.signs 17 0xb1a5b563b372b172653271325132b276a19476837283918353829362863281322130) = box12112_16_gram205_run0 :=
  box12112_16_gram205_run0_eq

def box12112_16_gram205 : Tree 12 := .close 17 0xb1a5b563b372b172653271325132b276a19476837283918353829362863281322130
private theorem box12112_16_gram205_checked : box12112_16_gram205.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram204_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram205_run (by decide +kernel)

private def box12112_16_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram204_right.bind (run row12112Orientation.signs 29 0x86418690619881969086906586929582917284919271907180318196928690657283918370638652815286327632653281326132513260322130))).map Grid.toRows)
private def box12112_16_gram206_run0 : Option (Grid 12) := box12112_16_gram206_run0Rows.map Grid.ofRows
private theorem box12112_16_gram206_run0_eq : (box12112_16_gram204_right.bind (run row12112Orientation.signs 29 0x86418690619881969086906586929582917284919271907180318196928690657283918370638652815286327632653281326132513260322130)) = box12112_16_gram206_run0 := by decide +kernel

private theorem box12112_16_gram206_run : box12112_16_gram204_right.bind (run row12112Orientation.signs 29 0x86418690619881969086906586929582917284919271907180318196928690657283918370638652815286327632653281326132513260322130) = box12112_16_gram206_run0 :=
  box12112_16_gram206_run0_eq

def box12112_16_gram206 : Tree 12 := .close 29 0x86418690619881969086906586929582917284919271907180318196928690657283918370638652815286327632653281326132513260322130
private theorem box12112_16_gram206_checked : box12112_16_gram206.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram204_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram206_run (by decide +kernel)

def box12112_16_gram204 : Tree 12 := .split 1 0x8652 2 3 (43048114726202) box12112_16_gram205 box12112_16_gram206
private theorem box12112_16_gram204_checked : box12112_16_gram204.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram202_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram204_run box12112_16_gram204_left_eq box12112_16_gram204_right_eq box12112_16_gram205_checked box12112_16_gram206_checked

def box12112_16_gram202 : Tree 12 := .split 8 0x5032b165506393628652653261326032 2 8 (-149210258988271) box12112_16_gram203 box12112_16_gram204
private theorem box12112_16_gram202_checked : box12112_16_gram202.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram196_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram202_run box12112_16_gram202_left_eq box12112_16_gram202_right_eq box12112_16_gram203_checked box12112_16_gram204_checked

def box12112_16_gram196 : Tree 12 := .split 12 0x713292717285753272857532728575217283726351322130 3 6 (-19883711533846) box12112_16_gram197 box12112_16_gram202
private theorem box12112_16_gram196_checked : box12112_16_gram196.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram182_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram196_run box12112_16_gram196_left_eq box12112_16_gram196_right_eq box12112_16_gram197_checked box12112_16_gram202_checked

def box12112_16_gram182 : Tree 12 := .split 0 0x0 2 3 (36109087950165) box12112_16_gram183 box12112_16_gram196
private theorem box12112_16_gram182_checked : box12112_16_gram182.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram181_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram182_run box12112_16_gram182_left_eq box12112_16_gram182_right_eq box12112_16_gram183_checked box12112_16_gram196_checked

private def box12112_16_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram181_right.bind (run row12112Orientation.signs 2 0x72638652))).map Grid.toRows)
private def box12112_16_gram207_run0 : Option (Grid 12) := box12112_16_gram207_run0Rows.map Grid.ofRows
private theorem box12112_16_gram207_run0_eq : (box12112_16_gram181_right.bind (run row12112Orientation.signs 2 0x72638652)) = box12112_16_gram207_run0 := by decide +kernel

private theorem box12112_16_gram207_run : box12112_16_gram181_right.bind (run row12112Orientation.signs 2 0x72638652) = box12112_16_gram207_run0 :=
  box12112_16_gram207_run0_eq

private def box12112_16_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram207_run0 0 0 2 3 (36109087950165) false).map Grid.toRows)
private def box12112_16_gram207_left : Option (Grid 12) := box12112_16_gram207_leftRows.map Grid.ofRows
private theorem box12112_16_gram207_left_eq : splitChild? row12112Orientation.signs box12112_16_gram207_run0 0 0 2 3 (36109087950165) false = box12112_16_gram207_left := by decide +kernel

private def box12112_16_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram207_run0 0 0 2 3 (36109087950165) true).map Grid.toRows)
private def box12112_16_gram207_right : Option (Grid 12) := box12112_16_gram207_rightRows.map Grid.ofRows
private theorem box12112_16_gram207_right_eq : splitChild? row12112Orientation.signs box12112_16_gram207_run0 0 0 2 3 (36109087950165) true = box12112_16_gram207_right := by decide +kernel

private def box12112_16_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram207_left.bind (run row12112Orientation.signs 32 0x51baa1b8a187a8b5b8735163b532b1325132a7b8b3875386a8b586b3b873b263b832b5326532b3875386b873b263b387b832b873b263b372b263b3728132b276b165768372838163863261322130))).map Grid.toRows)
private def box12112_16_gram208_run0 : Option (Grid 12) := box12112_16_gram208_run0Rows.map Grid.ofRows
private theorem box12112_16_gram208_run0_eq : (box12112_16_gram207_left.bind (run row12112Orientation.signs 32 0x51baa1b8a187a8b5b8735163b532b1325132a7b8b3875386a8b586b3b873b263b832b5326532b3875386b873b263b387b832b873b263b372b263b3728132b276b165768372838163863261322130)) = box12112_16_gram208_run0 := by decide +kernel

private def box12112_16_gram208_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram208_run0.bind (run row12112Orientation.signs 7 0x51baa1b8a187a8b5b8735163b532))).map Grid.toRows)
private def box12112_16_gram208_run32 : Option (Grid 12) := box12112_16_gram208_run32Rows.map Grid.ofRows
private theorem box12112_16_gram208_run32_eq : (box12112_16_gram208_run0.bind (run row12112Orientation.signs 7 0x51baa1b8a187a8b5b8735163b532)) = box12112_16_gram208_run32 := by decide +kernel

private theorem box12112_16_gram208_run : box12112_16_gram207_left.bind (run row12112Orientation.signs 39 0x51baa1b8a187a8b5b8735163b532b1325132a7b8b3875386a8b586b3b873b263b832b5326532b3875386b873b263b387b832b873b263b372b263b3728132b276b165768372838163863261322130) = box12112_16_gram208_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0x51baa1b8a187a8b5b8735163b532b1325132a7b8b3875386a8b586b3b873b263b832b5326532b3875386b873b263b387b832b873b263b372b263b3728132b276b165768372838163863261322130 box12112_16_gram208_run0_eq (box12112_16_gram208_run32_eq)

def box12112_16_gram208 : Tree 12 := .close 39 0x51baa1b8a187a8b5b8735163b532b1325132a7b8b3875386a8b586b3b873b263b832b5326532b3875386b873b263b387b832b873b263b372b263b3728132b276b165768372838163863261322130
private theorem box12112_16_gram208_checked : box12112_16_gram208.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram207_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram208_run (by decide +kernel)

private def box12112_16_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram207_right.bind (run row12112Orientation.signs 7 0x8132713272837263816386322130))).map Grid.toRows)
private def box12112_16_gram209_run0 : Option (Grid 12) := box12112_16_gram209_run0Rows.map Grid.ofRows
private theorem box12112_16_gram209_run0_eq : (box12112_16_gram207_right.bind (run row12112Orientation.signs 7 0x8132713272837263816386322130)) = box12112_16_gram209_run0 := by decide +kernel

private theorem box12112_16_gram209_run : box12112_16_gram207_right.bind (run row12112Orientation.signs 7 0x8132713272837263816386322130) = box12112_16_gram209_run0 :=
  box12112_16_gram209_run0_eq

private def box12112_16_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram209_run0 0 0 3 6 (-19883711533846) false).map Grid.toRows)
private def box12112_16_gram209_left : Option (Grid 12) := box12112_16_gram209_leftRows.map Grid.ofRows
private theorem box12112_16_gram209_left_eq : splitChild? row12112Orientation.signs box12112_16_gram209_run0 0 0 3 6 (-19883711533846) false = box12112_16_gram209_left := by decide +kernel

private def box12112_16_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram209_run0 0 0 3 6 (-19883711533846) true).map Grid.toRows)
private def box12112_16_gram209_right : Option (Grid 12) := box12112_16_gram209_rightRows.map Grid.ofRows
private theorem box12112_16_gram209_right_eq : splitChild? row12112Orientation.signs box12112_16_gram209_run0 0 0 3 6 (-19883711533846) true = box12112_16_gram209_right := by decide +kernel

private def box12112_16_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram209_left.bind (run row12112Orientation.signs 10 0xb263b372b263b372b263b372b276b16576836532))).map Grid.toRows)
private def box12112_16_gram210_run0 : Option (Grid 12) := box12112_16_gram210_run0Rows.map Grid.ofRows
private theorem box12112_16_gram210_run0_eq : (box12112_16_gram209_left.bind (run row12112Orientation.signs 10 0xb263b372b263b372b263b372b276b16576836532)) = box12112_16_gram210_run0 := by decide +kernel

private theorem box12112_16_gram210_run : box12112_16_gram209_left.bind (run row12112Orientation.signs 10 0xb263b372b263b372b263b372b276b16576836532) = box12112_16_gram210_run0 :=
  box12112_16_gram210_run0_eq

private def box12112_16_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram210_run0 0 0 2 8 (-126123127244602) false).map Grid.toRows)
private def box12112_16_gram210_left : Option (Grid 12) := box12112_16_gram210_leftRows.map Grid.ofRows
private theorem box12112_16_gram210_left_eq : splitChild? row12112Orientation.signs box12112_16_gram210_run0 0 0 2 8 (-126123127244602) false = box12112_16_gram210_left := by decide +kernel

private def box12112_16_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram210_run0 0 0 2 8 (-126123127244602) true).map Grid.toRows)
private def box12112_16_gram210_right : Option (Grid 12) := box12112_16_gram210_rightRows.map Grid.ofRows
private theorem box12112_16_gram210_right_eq : splitChild? row12112Orientation.signs box12112_16_gram210_run0 0 0 2 8 (-126123127244602) true = box12112_16_gram210_right := by decide +kernel

private def box12112_16_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram210_left.bind (run row12112Orientation.signs 26 0x21b7b1a5a1949183b563b263a182b372936265327132513292719286a8b5a2857283b873b563658253829182b372b83286328132))).map Grid.toRows)
private def box12112_16_gram211_run0 : Option (Grid 12) := box12112_16_gram211_run0Rows.map Grid.ofRows
private theorem box12112_16_gram211_run0_eq : (box12112_16_gram210_left.bind (run row12112Orientation.signs 26 0x21b7b1a5a1949183b563b263a182b372936265327132513292719286a8b5a2857283b873b563658253829182b372b83286328132)) = box12112_16_gram211_run0 := by decide +kernel

private theorem box12112_16_gram211_run : box12112_16_gram210_left.bind (run row12112Orientation.signs 26 0x21b7b1a5a1949183b563b263a182b372936265327132513292719286a8b5a2857283b873b563658253829182b372b83286328132) = box12112_16_gram211_run0 :=
  box12112_16_gram211_run0_eq

def box12112_16_gram211 : Tree 12 := .close 26 0x21b7b1a5a1949183b563b263a182b372936265327132513292719286a8b5a2857283b873b563658253829182b372b83286328132
private theorem box12112_16_gram211_checked : box12112_16_gram211.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram210_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram211_run (by decide +kernel)

private def box12112_16_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram210_right.bind (run row12112Orientation.signs 19 0x21b7b1a5b563b263a182b372653271325132a8b5a2857283b873b56365825382b83286328132))).map Grid.toRows)
private def box12112_16_gram212_run0 : Option (Grid 12) := box12112_16_gram212_run0Rows.map Grid.ofRows
private theorem box12112_16_gram212_run0_eq : (box12112_16_gram210_right.bind (run row12112Orientation.signs 19 0x21b7b1a5b563b263a182b372653271325132a8b5a2857283b873b56365825382b83286328132)) = box12112_16_gram212_run0 := by decide +kernel

private theorem box12112_16_gram212_run : box12112_16_gram210_right.bind (run row12112Orientation.signs 19 0x21b7b1a5b563b263a182b372653271325132a8b5a2857283b873b56365825382b83286328132) = box12112_16_gram212_run0 :=
  box12112_16_gram212_run0_eq

def box12112_16_gram212 : Tree 12 := .close 19 0x21b7b1a5b563b263a182b372653271325132a8b5a2857283b873b56365825382b83286328132
private theorem box12112_16_gram212_checked : box12112_16_gram212.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram210_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram212_run (by decide +kernel)

def box12112_16_gram210 : Tree 12 := .split 10 0xb263b372b263b372b263b372b276b16576836532 2 8 (-126123127244602) box12112_16_gram211 box12112_16_gram212
private theorem box12112_16_gram210_checked : box12112_16_gram210.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram209_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram210_run box12112_16_gram210_left_eq box12112_16_gram210_right_eq box12112_16_gram211_checked box12112_16_gram212_checked

private def box12112_16_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram209_right.bind (run row12112Orientation.signs 32 0x825151bab1a5b563b372a1526532b1325132a2b1a150a0b85386a8b5b1a5b8738673b563b26372638063a182b372b8326532b1325132b03250325386a8b5a28576b3b8738673b563b2637263b063b372b83265325386a8b576b3b873b863b563b263b372a052b263b163b37265325386b2767683b2635063863265326032))).map Grid.toRows)
private def box12112_16_gram213_run0 : Option (Grid 12) := box12112_16_gram213_run0Rows.map Grid.ofRows
private theorem box12112_16_gram213_run0_eq : (box12112_16_gram209_right.bind (run row12112Orientation.signs 32 0x825151bab1a5b563b372a1526532b1325132a2b1a150a0b85386a8b5b1a5b8738673b563b26372638063a182b372b8326532b1325132b03250325386a8b5a28576b3b8738673b563b2637263b063b372b83265325386a8b576b3b873b863b563b263b372a052b263b163b37265325386b2767683b2635063863265326032)) = box12112_16_gram213_run0 := by decide +kernel

private def box12112_16_gram213_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram213_run0.bind (run row12112Orientation.signs 31 0x825151bab1a5b563b372a1526532b1325132a2b1a150a0b85386a8b5b1a5b8738673b563b26372638063a182b372b8326532b1325132b03250325386a8b5))).map Grid.toRows)
private def box12112_16_gram213_run32 : Option (Grid 12) := box12112_16_gram213_run32Rows.map Grid.ofRows
private theorem box12112_16_gram213_run32_eq : (box12112_16_gram213_run0.bind (run row12112Orientation.signs 31 0x825151bab1a5b563b372a1526532b1325132a2b1a150a0b85386a8b5b1a5b8738673b563b26372638063a182b372b8326532b1325132b03250325386a8b5)) = box12112_16_gram213_run32 := by decide +kernel

private theorem box12112_16_gram213_run : box12112_16_gram209_right.bind (run row12112Orientation.signs 63 0x825151bab1a5b563b372a1526532b1325132a2b1a150a0b85386a8b5b1a5b8738673b563b26372638063a182b372b8326532b1325132b03250325386a8b5a28576b3b8738673b563b2637263b063b372b83265325386a8b576b3b873b863b563b263b372a052b263b163b37265325386b2767683b2635063863265326032) = box12112_16_gram213_run32 :=
  run_from_eq row12112Orientation.signs 32 31 0x825151bab1a5b563b372a1526532b1325132a2b1a150a0b85386a8b5b1a5b8738673b563b26372638063a182b372b8326532b1325132b03250325386a8b5a28576b3b8738673b563b2637263b063b372b83265325386a8b576b3b873b863b563b263b372a052b263b163b37265325386b2767683b2635063863265326032 box12112_16_gram213_run0_eq (box12112_16_gram213_run32_eq)

def box12112_16_gram213 : Tree 12 := .close 63 0x825151bab1a5b563b372a1526532b1325132a2b1a150a0b85386a8b5b1a5b8738673b563b26372638063a182b372b8326532b1325132b03250325386a8b5a28576b3b8738673b563b2637263b063b372b83265325386a8b576b3b873b863b563b263b372a052b263b163b37265325386b2767683b2635063863265326032
private theorem box12112_16_gram213_checked : box12112_16_gram213.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram209_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram213_run (by decide +kernel)

def box12112_16_gram209 : Tree 12 := .split 7 0x8132713272837263816386322130 3 6 (-19883711533846) box12112_16_gram210 box12112_16_gram213
private theorem box12112_16_gram209_checked : box12112_16_gram209.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram207_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram209_run box12112_16_gram209_left_eq box12112_16_gram209_right_eq box12112_16_gram210_checked box12112_16_gram213_checked

def box12112_16_gram207 : Tree 12 := .split 2 0x72638652 2 3 (36109087950165) box12112_16_gram208 box12112_16_gram209
private theorem box12112_16_gram207_checked : box12112_16_gram207.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram181_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram207_run box12112_16_gram207_left_eq box12112_16_gram207_right_eq box12112_16_gram208_checked box12112_16_gram209_checked

def box12112_16_gram181 : Tree 12 := .split 4 0x5163516265326132 2 8 (-137666693116436) box12112_16_gram182 box12112_16_gram207
theorem box12112_16_gram181_checked : box12112_16_gram181.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram180_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram181_run box12112_16_gram181_left_eq box12112_16_gram181_right_eq box12112_16_gram182_checked box12112_16_gram207_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
