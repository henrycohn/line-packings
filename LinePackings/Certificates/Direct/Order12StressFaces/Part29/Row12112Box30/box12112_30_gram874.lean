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
private def box12112_30_gram874_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram873_left.bind (run row12112Orientation.signs 4 0x7683516265326132))).map Grid.toRows)
private def box12112_30_gram874_run0 : Option (Grid 12) := box12112_30_gram874_run0Rows.map Grid.ofRows
private theorem box12112_30_gram874_run0_eq : (box12112_30_gram873_left.bind (run row12112Orientation.signs 4 0x7683516265326132)) = box12112_30_gram874_run0 := by decide +kernel

private theorem box12112_30_gram874_run : box12112_30_gram873_left.bind (run row12112Orientation.signs 4 0x7683516265326132) = box12112_30_gram874_run0 :=
  box12112_30_gram874_run0_eq

private def box12112_30_gram874_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram874_run0 0 0 2 8 (-142149976792584) false).map Grid.toRows)
private def box12112_30_gram874_left : Option (Grid 12) := box12112_30_gram874_leftRows.map Grid.ofRows
private theorem box12112_30_gram874_left_eq : splitChild? row12112Orientation.signs box12112_30_gram874_run0 0 0 2 8 (-142149976792584) false = box12112_30_gram874_left := by decide +kernel

private def box12112_30_gram874_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram874_run0 0 0 2 8 (-142149976792584) true).map Grid.toRows)
private def box12112_30_gram874_right : Option (Grid 12) := box12112_30_gram874_rightRows.map Grid.ofRows
private theorem box12112_30_gram874_right_eq : splitChild? row12112Orientation.signs box12112_30_gram874_run0 0 0 2 8 (-142149976792584) true = box12112_30_gram874_right := by decide +kernel

private def box12112_30_gram875_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram874_left.bind (run row12112Orientation.signs 1 0xb162))).map Grid.toRows)
private def box12112_30_gram875_run0 : Option (Grid 12) := box12112_30_gram875_run0Rows.map Grid.ofRows
private theorem box12112_30_gram875_run0_eq : (box12112_30_gram874_left.bind (run row12112Orientation.signs 1 0xb162)) = box12112_30_gram875_run0 := by decide +kernel

private theorem box12112_30_gram875_run : box12112_30_gram874_left.bind (run row12112Orientation.signs 1 0xb162) = box12112_30_gram875_run0 :=
  box12112_30_gram875_run0_eq

private def box12112_30_gram875_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram875_run0 0 0 2 3 (65741698045356) false).map Grid.toRows)
private def box12112_30_gram875_left : Option (Grid 12) := box12112_30_gram875_leftRows.map Grid.ofRows
private theorem box12112_30_gram875_left_eq : splitChild? row12112Orientation.signs box12112_30_gram875_run0 0 0 2 3 (65741698045356) false = box12112_30_gram875_left := by decide +kernel

private def box12112_30_gram875_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram875_run0 0 0 2 3 (65741698045356) true).map Grid.toRows)
private def box12112_30_gram875_right : Option (Grid 12) := box12112_30_gram875_rightRows.map Grid.ofRows
private theorem box12112_30_gram875_right_eq : splitChild? row12112Orientation.signs box12112_30_gram875_run0 0 0 2 3 (65741698045356) true = box12112_30_gram875_right := by decide +kernel

private def box12112_30_gram876_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram875_left.bind (run row12112Orientation.signs 9 0x72859271823175217283b832813251322130))).map Grid.toRows)
private def box12112_30_gram876_run0 : Option (Grid 12) := box12112_30_gram876_run0Rows.map Grid.ofRows
private theorem box12112_30_gram876_run0_eq : (box12112_30_gram875_left.bind (run row12112Orientation.signs 9 0x72859271823175217283b832813251322130)) = box12112_30_gram876_run0 := by decide +kernel

private theorem box12112_30_gram876_run : box12112_30_gram875_left.bind (run row12112Orientation.signs 9 0x72859271823175217283b832813251322130) = box12112_30_gram876_run0 :=
  box12112_30_gram876_run0_eq

private def box12112_30_gram876_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram876_run0 0 0 3 6 (80466550703160) false).map Grid.toRows)
private def box12112_30_gram876_left : Option (Grid 12) := box12112_30_gram876_leftRows.map Grid.ofRows
private theorem box12112_30_gram876_left_eq : splitChild? row12112Orientation.signs box12112_30_gram876_run0 0 0 3 6 (80466550703160) false = box12112_30_gram876_left := by decide +kernel

private def box12112_30_gram876_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram876_run0 0 0 3 6 (80466550703160) true).map Grid.toRows)
private def box12112_30_gram876_right : Option (Grid 12) := box12112_30_gram876_rightRows.map Grid.ofRows
private theorem box12112_30_gram876_right_eq : splitChild? row12112Orientation.signs box12112_30_gram876_run0 0 0 3 6 (80466550703160) true = box12112_30_gram876_right := by decide +kernel

private theorem box12112_30_gram877_run : box12112_30_gram876_left.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram876_left :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram876_left

private def box12112_30_gram877_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram876_left 0 0 2 8 (-152555317239041) false).map Grid.toRows)
private def box12112_30_gram877_left : Option (Grid 12) := box12112_30_gram877_leftRows.map Grid.ofRows
private theorem box12112_30_gram877_left_eq : splitChild? row12112Orientation.signs box12112_30_gram876_left 0 0 2 8 (-152555317239041) false = box12112_30_gram877_left := by decide +kernel

private def box12112_30_gram877_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram876_left 0 0 2 8 (-152555317239041) true).map Grid.toRows)
private def box12112_30_gram877_right : Option (Grid 12) := box12112_30_gram877_rightRows.map Grid.ofRows
private theorem box12112_30_gram877_right_eq : splitChild? row12112Orientation.signs box12112_30_gram876_left 0 0 2 8 (-152555317239041) true = box12112_30_gram877_right := by decide +kernel

private def box12112_30_gram878_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram877_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_30_gram878_run0 : Option (Grid 12) := box12112_30_gram878_run0Rows.map Grid.ofRows
private theorem box12112_30_gram878_run0_eq : (box12112_30_gram877_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_30_gram878_run0 := by decide +kernel

private theorem box12112_30_gram878_run : box12112_30_gram877_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_30_gram878_run0 :=
  box12112_30_gram878_run0_eq

def box12112_30_gram878 : Tree 12 := .close 1 0x8032
private theorem box12112_30_gram878_checked : box12112_30_gram878.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram877_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram878_run (by decide +kernel)

private def box12112_30_gram879_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram877_right.bind (run row12112Orientation.signs 15 0xa2b8a8b5b872b372b563b263b372b263b372b263b37265327285b2635382))).map Grid.toRows)
private def box12112_30_gram879_run0 : Option (Grid 12) := box12112_30_gram879_run0Rows.map Grid.ofRows
private theorem box12112_30_gram879_run0_eq : (box12112_30_gram877_right.bind (run row12112Orientation.signs 15 0xa2b8a8b5b872b372b563b263b372b263b372b263b37265327285b2635382)) = box12112_30_gram879_run0 := by decide +kernel

private theorem box12112_30_gram879_run : box12112_30_gram877_right.bind (run row12112Orientation.signs 15 0xa2b8a8b5b872b372b563b263b372b263b372b263b37265327285b2635382) = box12112_30_gram879_run0 :=
  box12112_30_gram879_run0_eq

private def box12112_30_gram879_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram879_run0 0 0 2 3 (59764143696730) false).map Grid.toRows)
private def box12112_30_gram879_left : Option (Grid 12) := box12112_30_gram879_leftRows.map Grid.ofRows
private theorem box12112_30_gram879_left_eq : splitChild? row12112Orientation.signs box12112_30_gram879_run0 0 0 2 3 (59764143696730) false = box12112_30_gram879_left := by decide +kernel

private def box12112_30_gram879_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram879_run0 0 0 2 3 (59764143696730) true).map Grid.toRows)
private def box12112_30_gram879_right : Option (Grid 12) := box12112_30_gram879_rightRows.map Grid.ofRows
private theorem box12112_30_gram879_right_eq : splitChild? row12112Orientation.signs box12112_30_gram879_run0 0 0 2 3 (59764143696730) true = box12112_30_gram879_right := by decide +kernel

private def box12112_30_gram880_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram879_left.bind (run row12112Orientation.signs 16 0x8032325151bab1a5a194b5635382b3729162a1526532b1326132513292712130))).map Grid.toRows)
private def box12112_30_gram880_run0 : Option (Grid 12) := box12112_30_gram880_run0Rows.map Grid.ofRows
private theorem box12112_30_gram880_run0_eq : (box12112_30_gram879_left.bind (run row12112Orientation.signs 16 0x8032325151bab1a5a194b5635382b3729162a1526532b1326132513292712130)) = box12112_30_gram880_run0 := by decide +kernel

private theorem box12112_30_gram880_run : box12112_30_gram879_left.bind (run row12112Orientation.signs 16 0x8032325151bab1a5a194b5635382b3729162a1526532b1326132513292712130) = box12112_30_gram880_run0 :=
  box12112_30_gram880_run0_eq

def box12112_30_gram880 : Tree 12 := .close 16 0x8032325151bab1a5a194b5635382b3729162a1526532b1326132513292712130
private theorem box12112_30_gram880_checked : box12112_30_gram880.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram879_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram880_run (by decide +kernel)

private def box12112_30_gram881_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram879_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_30_gram881_run0 : Option (Grid 12) := box12112_30_gram881_run0Rows.map Grid.ofRows
private theorem box12112_30_gram881_run0_eq : (box12112_30_gram879_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_30_gram881_run0 := by decide +kernel

private theorem box12112_30_gram881_run : box12112_30_gram879_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_30_gram881_run0 :=
  box12112_30_gram881_run0_eq

def box12112_30_gram881 : Tree 12 := .close 1 0x8032
private theorem box12112_30_gram881_checked : box12112_30_gram881.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram879_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram881_run (by decide +kernel)

def box12112_30_gram879 : Tree 12 := .split 15 0xa2b8a8b5b872b372b563b263b372b263b372b263b37265327285b2635382 2 3 (59764143696730) box12112_30_gram880 box12112_30_gram881
private theorem box12112_30_gram879_checked : box12112_30_gram879.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram877_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram879_run box12112_30_gram879_left_eq box12112_30_gram879_right_eq box12112_30_gram880_checked box12112_30_gram881_checked

def box12112_30_gram877 : Tree 12 := .split 0 0x0 2 8 (-152555317239041) box12112_30_gram878 box12112_30_gram879
private theorem box12112_30_gram877_checked : box12112_30_gram877.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram876_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram877_run box12112_30_gram877_left_eq box12112_30_gram877_right_eq box12112_30_gram878_checked box12112_30_gram879_checked

private def box12112_30_gram882_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram876_right.bind (run row12112Orientation.signs 22 0xb263b372b362b263b372b362b263b372b362b263b372b263b372b263b37280628673b263b062906276326032))).map Grid.toRows)
private def box12112_30_gram882_run0 : Option (Grid 12) := box12112_30_gram882_run0Rows.map Grid.ofRows
private theorem box12112_30_gram882_run0_eq : (box12112_30_gram876_right.bind (run row12112Orientation.signs 22 0xb263b372b362b263b372b362b263b372b362b263b372b263b372b263b37280628673b263b062906276326032)) = box12112_30_gram882_run0 := by decide +kernel

private theorem box12112_30_gram882_run : box12112_30_gram876_right.bind (run row12112Orientation.signs 22 0xb263b372b362b263b372b362b263b372b362b263b372b263b372b263b37280628673b263b062906276326032) = box12112_30_gram882_run0 :=
  box12112_30_gram882_run0_eq

private def box12112_30_gram882_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram882_run0 0 0 2 8 (-152555317239041) false).map Grid.toRows)
private def box12112_30_gram882_left : Option (Grid 12) := box12112_30_gram882_leftRows.map Grid.ofRows
private theorem box12112_30_gram882_left_eq : splitChild? row12112Orientation.signs box12112_30_gram882_run0 0 0 2 8 (-152555317239041) false = box12112_30_gram882_left := by decide +kernel

private def box12112_30_gram882_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram882_run0 0 0 2 8 (-152555317239041) true).map Grid.toRows)
private def box12112_30_gram882_right : Option (Grid 12) := box12112_30_gram882_rightRows.map Grid.ofRows
private theorem box12112_30_gram882_right_eq : splitChild? row12112Orientation.signs box12112_30_gram882_run0 0 0 2 8 (-152555317239041) true = box12112_30_gram882_right := by decide +kernel

private def box12112_30_gram883_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram882_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_30_gram883_run0 : Option (Grid 12) := box12112_30_gram883_run0Rows.map Grid.ofRows
private theorem box12112_30_gram883_run0_eq : (box12112_30_gram882_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_30_gram883_run0 := by decide +kernel

private theorem box12112_30_gram883_run : box12112_30_gram882_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_30_gram883_run0 :=
  box12112_30_gram883_run0_eq

def box12112_30_gram883 : Tree 12 := .close 1 0x8032
private theorem box12112_30_gram883_checked : box12112_30_gram883.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram882_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram883_run (by decide +kernel)

private def box12112_30_gram884_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram882_right.bind (run row12112Orientation.signs 32 0xb1a4a152b432b1324321421043914251403151baa2b893b6a8b5a194b873b563b263b3729172b3629362a152b13243919271b980a2b8a8b5b873b563b263b063b372917293626532713251329271907172857183b263706376b25382b372b362))).map Grid.toRows)
private def box12112_30_gram884_run0 : Option (Grid 12) := box12112_30_gram884_run0Rows.map Grid.ofRows
private theorem box12112_30_gram884_run0_eq : (box12112_30_gram882_right.bind (run row12112Orientation.signs 32 0xb1a4a152b432b1324321421043914251403151baa2b893b6a8b5a194b873b563b263b3729172b3629362a152b13243919271b980a2b8a8b5b873b563b263b063b372917293626532713251329271907172857183b263706376b25382b372b362)) = box12112_30_gram884_run0 := by decide +kernel

private def box12112_30_gram884_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram884_run0.bind (run row12112Orientation.signs 16 0xb1a4a152b432b1324321421043914251403151baa2b893b6a8b5a194b873b563))).map Grid.toRows)
private def box12112_30_gram884_run32 : Option (Grid 12) := box12112_30_gram884_run32Rows.map Grid.ofRows
private theorem box12112_30_gram884_run32_eq : (box12112_30_gram884_run0.bind (run row12112Orientation.signs 16 0xb1a4a152b432b1324321421043914251403151baa2b893b6a8b5a194b873b563)) = box12112_30_gram884_run32 := by decide +kernel

private theorem box12112_30_gram884_run : box12112_30_gram882_right.bind (run row12112Orientation.signs 48 0xb1a4a152b432b1324321421043914251403151baa2b893b6a8b5a194b873b563b263b3729172b3629362a152b13243919271b980a2b8a8b5b873b563b263b063b372917293626532713251329271907172857183b263706376b25382b372b362) = box12112_30_gram884_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0xb1a4a152b432b1324321421043914251403151baa2b893b6a8b5a194b873b563b263b3729172b3629362a152b13243919271b980a2b8a8b5b873b563b263b063b372917293626532713251329271907172857183b263706376b25382b372b362 box12112_30_gram884_run0_eq (box12112_30_gram884_run32_eq)

def box12112_30_gram884 : Tree 12 := .close 48 0xb1a4a152b432b1324321421043914251403151baa2b893b6a8b5a194b873b563b263b3729172b3629362a152b13243919271b980a2b8a8b5b873b563b263b063b372917293626532713251329271907172857183b263706376b25382b372b362
private theorem box12112_30_gram884_checked : box12112_30_gram884.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram882_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram884_run (by decide +kernel)

def box12112_30_gram882 : Tree 12 := .split 22 0xb263b372b362b263b372b362b263b372b362b263b372b263b372b263b37280628673b263b062906276326032 2 8 (-152555317239041) box12112_30_gram883 box12112_30_gram884
private theorem box12112_30_gram882_checked : box12112_30_gram882.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram876_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram882_run box12112_30_gram882_left_eq box12112_30_gram882_right_eq box12112_30_gram883_checked box12112_30_gram884_checked

def box12112_30_gram876 : Tree 12 := .split 9 0x72859271823175217283b832813251322130 3 6 (80466550703160) box12112_30_gram877 box12112_30_gram882
private theorem box12112_30_gram876_checked : box12112_30_gram876.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram875_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram876_run box12112_30_gram876_left_eq box12112_30_gram876_right_eq box12112_30_gram877_checked box12112_30_gram882_checked

private def box12112_30_gram885_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram875_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_30_gram885_run0 : Option (Grid 12) := box12112_30_gram885_run0Rows.map Grid.ofRows
private theorem box12112_30_gram885_run0_eq : (box12112_30_gram875_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_30_gram885_run0 := by decide +kernel

private theorem box12112_30_gram885_run : box12112_30_gram875_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_30_gram885_run0 :=
  box12112_30_gram885_run0_eq

def box12112_30_gram885 : Tree 12 := .close 1 0x8032
private theorem box12112_30_gram885_checked : box12112_30_gram885.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram875_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram885_run (by decide +kernel)

def box12112_30_gram875 : Tree 12 := .split 1 0xb162 2 3 (65741698045356) box12112_30_gram876 box12112_30_gram885
private theorem box12112_30_gram875_checked : box12112_30_gram875.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram874_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram875_run box12112_30_gram875_left_eq box12112_30_gram875_right_eq box12112_30_gram876_checked box12112_30_gram885_checked

private theorem box12112_30_gram886_run : box12112_30_gram874_right.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram874_right :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram874_right

private def box12112_30_gram886_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram874_right 0 0 2 3 (65741698045356) false).map Grid.toRows)
private def box12112_30_gram886_left : Option (Grid 12) := box12112_30_gram886_leftRows.map Grid.ofRows
private theorem box12112_30_gram886_left_eq : splitChild? row12112Orientation.signs box12112_30_gram874_right 0 0 2 3 (65741698045356) false = box12112_30_gram886_left := by decide +kernel

private def box12112_30_gram886_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram874_right 0 0 2 3 (65741698045356) true).map Grid.toRows)
private def box12112_30_gram886_right : Option (Grid 12) := box12112_30_gram886_rightRows.map Grid.ofRows
private theorem box12112_30_gram886_right_eq : splitChild? row12112Orientation.signs box12112_30_gram874_right 0 0 2 3 (65741698045356) true = box12112_30_gram886_right := by decide +kernel

private def box12112_30_gram887_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram886_left.bind (run row12112Orientation.signs 12 0x927191629271b160728575637263b0636132513260322130))).map Grid.toRows)
private def box12112_30_gram887_run0 : Option (Grid 12) := box12112_30_gram887_run0Rows.map Grid.ofRows
private theorem box12112_30_gram887_run0_eq : (box12112_30_gram886_left.bind (run row12112Orientation.signs 12 0x927191629271b160728575637263b0636132513260322130)) = box12112_30_gram887_run0 := by decide +kernel

private theorem box12112_30_gram887_run : box12112_30_gram886_left.bind (run row12112Orientation.signs 12 0x927191629271b160728575637263b0636132513260322130) = box12112_30_gram887_run0 :=
  box12112_30_gram887_run0_eq

private def box12112_30_gram887_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram887_run0 0 0 3 6 (80466550703160) false).map Grid.toRows)
private def box12112_30_gram887_left : Option (Grid 12) := box12112_30_gram887_leftRows.map Grid.ofRows
private theorem box12112_30_gram887_left_eq : splitChild? row12112Orientation.signs box12112_30_gram887_run0 0 0 3 6 (80466550703160) false = box12112_30_gram887_left := by decide +kernel

private def box12112_30_gram887_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram887_run0 0 0 3 6 (80466550703160) true).map Grid.toRows)
private def box12112_30_gram887_right : Option (Grid 12) := box12112_30_gram887_rightRows.map Grid.ofRows
private theorem box12112_30_gram887_right_eq : splitChild? row12112Orientation.signs box12112_30_gram887_run0 0 0 3 6 (80466550703160) true = box12112_30_gram887_right := by decide +kernel

private def box12112_30_gram888_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram887_left.bind (run row12112Orientation.signs 4 0x7285756376836532))).map Grid.toRows)
private def box12112_30_gram888_run0 : Option (Grid 12) := box12112_30_gram888_run0Rows.map Grid.ofRows
private theorem box12112_30_gram888_run0_eq : (box12112_30_gram887_left.bind (run row12112Orientation.signs 4 0x7285756376836532)) = box12112_30_gram888_run0 := by decide +kernel

private theorem box12112_30_gram888_run : box12112_30_gram887_left.bind (run row12112Orientation.signs 4 0x7285756376836532) = box12112_30_gram888_run0 :=
  box12112_30_gram888_run0_eq

private def box12112_30_gram888_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram888_run0 0 0 2 8 (-130922616308686) false).map Grid.toRows)
private def box12112_30_gram888_left : Option (Grid 12) := box12112_30_gram888_leftRows.map Grid.ofRows
private theorem box12112_30_gram888_left_eq : splitChild? row12112Orientation.signs box12112_30_gram888_run0 0 0 2 8 (-130922616308686) false = box12112_30_gram888_left := by decide +kernel

private def box12112_30_gram888_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram888_run0 0 0 2 8 (-130922616308686) true).map Grid.toRows)
private def box12112_30_gram888_right : Option (Grid 12) := box12112_30_gram888_rightRows.map Grid.ofRows
private theorem box12112_30_gram888_right_eq : splitChild? row12112Orientation.signs box12112_30_gram888_run0 0 0 2 8 (-130922616308686) true = box12112_30_gram888_right := by decide +kernel

private def box12112_30_gram889_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram888_left.bind (run row12112Orientation.signs 16 0xb372b263b372b362b263b372b263b372b263b372b263b372713272857283b263))).map Grid.toRows)
private def box12112_30_gram889_run0 : Option (Grid 12) := box12112_30_gram889_run0Rows.map Grid.ofRows
private theorem box12112_30_gram889_run0_eq : (box12112_30_gram888_left.bind (run row12112Orientation.signs 16 0xb372b263b372b362b263b372b263b372b263b372b263b372713272857283b263)) = box12112_30_gram889_run0 := by decide +kernel

private theorem box12112_30_gram889_run : box12112_30_gram888_left.bind (run row12112Orientation.signs 16 0xb372b263b372b362b263b372b263b372b263b372b263b372713272857283b263) = box12112_30_gram889_run0 :=
  box12112_30_gram889_run0_eq

private def box12112_30_gram889_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram889_run0 0 0 2 3 (59764143696730) false).map Grid.toRows)
private def box12112_30_gram889_left : Option (Grid 12) := box12112_30_gram889_leftRows.map Grid.ofRows
private theorem box12112_30_gram889_left_eq : splitChild? row12112Orientation.signs box12112_30_gram889_run0 0 0 2 3 (59764143696730) false = box12112_30_gram889_left := by decide +kernel

private def box12112_30_gram889_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram889_run0 0 0 2 3 (59764143696730) true).map Grid.toRows)
private def box12112_30_gram889_right : Option (Grid 12) := box12112_30_gram889_rightRows.map Grid.ofRows
private theorem box12112_30_gram889_right_eq : splitChild? row12112Orientation.signs box12112_30_gram889_run0 0 0 2 3 (59764143696730) true = box12112_30_gram889_right := by decide +kernel

private def box12112_30_gram890_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram889_left.bind (run row12112Orientation.signs 15 0x51baa152a2b1b1a5a194b563b263b372b36291626532b132613251322130))).map Grid.toRows)
private def box12112_30_gram890_run0 : Option (Grid 12) := box12112_30_gram890_run0Rows.map Grid.ofRows
private theorem box12112_30_gram890_run0_eq : (box12112_30_gram889_left.bind (run row12112Orientation.signs 15 0x51baa152a2b1b1a5a194b563b263b372b36291626532b132613251322130)) = box12112_30_gram890_run0 := by decide +kernel

private theorem box12112_30_gram890_run : box12112_30_gram889_left.bind (run row12112Orientation.signs 15 0x51baa152a2b1b1a5a194b563b263b372b36291626532b132613251322130) = box12112_30_gram890_run0 :=
  box12112_30_gram890_run0_eq

def box12112_30_gram890 : Tree 12 := .close 15 0x51baa152a2b1b1a5a194b563b263b372b36291626532b132613251322130
private theorem box12112_30_gram890_checked : box12112_30_gram890.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram889_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram890_run (by decide +kernel)

private def box12112_30_gram891_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram889_right.bind (run row12112Orientation.signs 28 0x54b1b451b52154ba51bab1a4b563b372a152b432b132a2b143914210b1a5a194b563b2634253b362936291626532b1326132513292712130))).map Grid.toRows)
private def box12112_30_gram891_run0 : Option (Grid 12) := box12112_30_gram891_run0Rows.map Grid.ofRows
private theorem box12112_30_gram891_run0_eq : (box12112_30_gram889_right.bind (run row12112Orientation.signs 28 0x54b1b451b52154ba51bab1a4b563b372a152b432b132a2b143914210b1a5a194b563b2634253b362936291626532b1326132513292712130)) = box12112_30_gram891_run0 := by decide +kernel

private theorem box12112_30_gram891_run : box12112_30_gram889_right.bind (run row12112Orientation.signs 28 0x54b1b451b52154ba51bab1a4b563b372a152b432b132a2b143914210b1a5a194b563b2634253b362936291626532b1326132513292712130) = box12112_30_gram891_run0 :=
  box12112_30_gram891_run0_eq

def box12112_30_gram891 : Tree 12 := .close 28 0x54b1b451b52154ba51bab1a4b563b372a152b432b132a2b143914210b1a5a194b563b2634253b362936291626532b1326132513292712130
private theorem box12112_30_gram891_checked : box12112_30_gram891.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram889_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram891_run (by decide +kernel)

def box12112_30_gram889 : Tree 12 := .split 16 0xb372b263b372b362b263b372b263b372b263b372b263b372713272857283b263 2 3 (59764143696730) box12112_30_gram890 box12112_30_gram891
private theorem box12112_30_gram889_checked : box12112_30_gram889.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram888_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram889_run box12112_30_gram889_left_eq box12112_30_gram889_right_eq box12112_30_gram890_checked box12112_30_gram891_checked

private def box12112_30_gram892_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram888_right.bind (run row12112Orientation.signs 17 0xa2b8a8b5b873b563b372b263b372b362b263b372b362b263b37265327283b2635382))).map Grid.toRows)
private def box12112_30_gram892_run0 : Option (Grid 12) := box12112_30_gram892_run0Rows.map Grid.ofRows
private theorem box12112_30_gram892_run0_eq : (box12112_30_gram888_right.bind (run row12112Orientation.signs 17 0xa2b8a8b5b873b563b372b263b372b362b263b372b362b263b37265327283b2635382)) = box12112_30_gram892_run0 := by decide +kernel

private theorem box12112_30_gram892_run : box12112_30_gram888_right.bind (run row12112Orientation.signs 17 0xa2b8a8b5b873b563b372b263b372b362b263b372b362b263b37265327283b2635382) = box12112_30_gram892_run0 :=
  box12112_30_gram892_run0_eq

private def box12112_30_gram892_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram892_run0 0 0 2 3 (59764143696730) false).map Grid.toRows)
private def box12112_30_gram892_left : Option (Grid 12) := box12112_30_gram892_leftRows.map Grid.ofRows
private theorem box12112_30_gram892_left_eq : splitChild? row12112Orientation.signs box12112_30_gram892_run0 0 0 2 3 (59764143696730) false = box12112_30_gram892_left := by decide +kernel

private def box12112_30_gram892_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram892_run0 0 0 2 3 (59764143696730) true).map Grid.toRows)
private def box12112_30_gram892_right : Option (Grid 12) := box12112_30_gram892_rightRows.map Grid.ofRows
private theorem box12112_30_gram892_right_eq : splitChild? row12112Orientation.signs box12112_30_gram892_run0 0 0 2 3 (59764143696730) true = box12112_30_gram892_right := by decide +kernel

private def box12112_30_gram893_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram892_left.bind (run row12112Orientation.signs 11 0xb1a5a194b5635382b36291626532b132613251322130))).map Grid.toRows)
private def box12112_30_gram893_run0 : Option (Grid 12) := box12112_30_gram893_run0Rows.map Grid.ofRows
private theorem box12112_30_gram893_run0_eq : (box12112_30_gram892_left.bind (run row12112Orientation.signs 11 0xb1a5a194b5635382b36291626532b132613251322130)) = box12112_30_gram893_run0 := by decide +kernel

private theorem box12112_30_gram893_run : box12112_30_gram892_left.bind (run row12112Orientation.signs 11 0xb1a5a194b5635382b36291626532b132613251322130) = box12112_30_gram893_run0 :=
  box12112_30_gram893_run0_eq

def box12112_30_gram893 : Tree 12 := .close 11 0xb1a5a194b5635382b36291626532b132613251322130
private theorem box12112_30_gram893_checked : box12112_30_gram893.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram892_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram893_run (by decide +kernel)

private def box12112_30_gram894_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram892_right.bind (run row12112Orientation.signs 14 0x51bab1a5a194b5635382b3629162a152b5326532b132613251322130))).map Grid.toRows)
private def box12112_30_gram894_run0 : Option (Grid 12) := box12112_30_gram894_run0Rows.map Grid.ofRows
private theorem box12112_30_gram894_run0_eq : (box12112_30_gram892_right.bind (run row12112Orientation.signs 14 0x51bab1a5a194b5635382b3629162a152b5326532b132613251322130)) = box12112_30_gram894_run0 := by decide +kernel

private theorem box12112_30_gram894_run : box12112_30_gram892_right.bind (run row12112Orientation.signs 14 0x51bab1a5a194b5635382b3629162a152b5326532b132613251322130) = box12112_30_gram894_run0 :=
  box12112_30_gram894_run0_eq

def box12112_30_gram894 : Tree 12 := .close 14 0x51bab1a5a194b5635382b3629162a152b5326532b132613251322130
private theorem box12112_30_gram894_checked : box12112_30_gram894.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram892_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram894_run (by decide +kernel)

def box12112_30_gram892 : Tree 12 := .split 17 0xa2b8a8b5b873b563b372b263b372b362b263b372b362b263b37265327283b2635382 2 3 (59764143696730) box12112_30_gram893 box12112_30_gram894
private theorem box12112_30_gram892_checked : box12112_30_gram892.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram888_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram892_run box12112_30_gram892_left_eq box12112_30_gram892_right_eq box12112_30_gram893_checked box12112_30_gram894_checked

def box12112_30_gram888 : Tree 12 := .split 4 0x7285756376836532 2 8 (-130922616308686) box12112_30_gram889 box12112_30_gram892
private theorem box12112_30_gram888_checked : box12112_30_gram888.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram887_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram888_run box12112_30_gram888_left_eq box12112_30_gram888_right_eq box12112_30_gram889_checked box12112_30_gram892_checked

private def box12112_30_gram895_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram887_right.bind (run row12112Orientation.signs 32 0xa2b8a8b572b3b8738673b563b263b372b3627632b263b372b263b372b362b263b372b362b263b372b263b063b372b36272857563b2637263b372a1947683b2639162906265326132))).map Grid.toRows)
private def box12112_30_gram895_run0 : Option (Grid 12) := box12112_30_gram895_run0Rows.map Grid.ofRows
private theorem box12112_30_gram895_run0_eq : (box12112_30_gram887_right.bind (run row12112Orientation.signs 32 0xa2b8a8b572b3b8738673b563b263b372b3627632b263b372b263b372b362b263b372b362b263b372b263b063b372b36272857563b2637263b372a1947683b2639162906265326132)) = box12112_30_gram895_run0 := by decide +kernel

private def box12112_30_gram895_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram895_run0.bind (run row12112Orientation.signs 4 0xa2b8a8b572b3b873))).map Grid.toRows)
private def box12112_30_gram895_run32 : Option (Grid 12) := box12112_30_gram895_run32Rows.map Grid.ofRows
private theorem box12112_30_gram895_run32_eq : (box12112_30_gram895_run0.bind (run row12112Orientation.signs 4 0xa2b8a8b572b3b873)) = box12112_30_gram895_run32 := by decide +kernel

private theorem box12112_30_gram895_run : box12112_30_gram887_right.bind (run row12112Orientation.signs 36 0xa2b8a8b572b3b8738673b563b263b372b3627632b263b372b263b372b362b263b372b362b263b372b263b063b372b36272857563b2637263b372a1947683b2639162906265326132) = box12112_30_gram895_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0xa2b8a8b572b3b8738673b563b263b372b3627632b263b372b263b372b362b263b372b362b263b372b263b063b372b36272857563b2637263b372a1947683b2639162906265326132 box12112_30_gram895_run0_eq (box12112_30_gram895_run32_eq)

private def box12112_30_gram895_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram895_run32 0 0 2 8 (-130922616308686) false).map Grid.toRows)
private def box12112_30_gram895_left : Option (Grid 12) := box12112_30_gram895_leftRows.map Grid.ofRows
private theorem box12112_30_gram895_left_eq : splitChild? row12112Orientation.signs box12112_30_gram895_run32 0 0 2 8 (-130922616308686) false = box12112_30_gram895_left := by decide +kernel

private def box12112_30_gram895_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram895_run32 0 0 2 8 (-130922616308686) true).map Grid.toRows)
private def box12112_30_gram895_right : Option (Grid 12) := box12112_30_gram895_rightRows.map Grid.ofRows
private theorem box12112_30_gram895_right_eq : splitChild? row12112Orientation.signs box12112_30_gram895_run32 0 0 2 8 (-130922616308686) true = box12112_30_gram895_right := by decide +kernel

private def box12112_30_gram896_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram895_left.bind (run row12112Orientation.signs 28 0xb1a4a152b432b1324321421042a54391a2b893b6a8b5b873b563b263b582b37293629271b980728572b3b873b263b372b36280627132b032))).map Grid.toRows)
private def box12112_30_gram896_run0 : Option (Grid 12) := box12112_30_gram896_run0Rows.map Grid.ofRows
private theorem box12112_30_gram896_run0_eq : (box12112_30_gram895_left.bind (run row12112Orientation.signs 28 0xb1a4a152b432b1324321421042a54391a2b893b6a8b5b873b563b263b582b37293629271b980728572b3b873b263b372b36280627132b032)) = box12112_30_gram896_run0 := by decide +kernel

private theorem box12112_30_gram896_run : box12112_30_gram895_left.bind (run row12112Orientation.signs 28 0xb1a4a152b432b1324321421042a54391a2b893b6a8b5b873b563b263b582b37293629271b980728572b3b873b263b372b36280627132b032) = box12112_30_gram896_run0 :=
  box12112_30_gram896_run0_eq

def box12112_30_gram896 : Tree 12 := .close 28 0xb1a4a152b432b1324321421042a54391a2b893b6a8b5b873b563b263b582b37293629271b980728572b3b873b263b372b36280627132b032
private theorem box12112_30_gram896_checked : box12112_30_gram896.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram895_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram896_run (by decide +kernel)

private def box12112_30_gram897_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram895_right.bind (run row12112Orientation.signs 32 0x543254b142b14251b431b52153214321213051ba429732b654969586928642a574658673b563b263b372b172a15276326532b13271325132532151baa2b8b387a8b572b37283b873b563b263b5825382b372b362a152b832b132))).map Grid.toRows)
private def box12112_30_gram897_run0 : Option (Grid 12) := box12112_30_gram897_run0Rows.map Grid.ofRows
private theorem box12112_30_gram897_run0_eq : (box12112_30_gram895_right.bind (run row12112Orientation.signs 32 0x543254b142b14251b431b52153214321213051ba429732b654969586928642a574658673b563b263b372b172a15276326532b13271325132532151baa2b8b387a8b572b37283b873b563b263b5825382b372b362a152b832b132)) = box12112_30_gram897_run0 := by decide +kernel

private def box12112_30_gram897_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram897_run0.bind (run row12112Orientation.signs 13 0x543254b142b14251b431b52153214321213051ba429732b65496))).map Grid.toRows)
private def box12112_30_gram897_run32 : Option (Grid 12) := box12112_30_gram897_run32Rows.map Grid.ofRows
private theorem box12112_30_gram897_run32_eq : (box12112_30_gram897_run0.bind (run row12112Orientation.signs 13 0x543254b142b14251b431b52153214321213051ba429732b65496)) = box12112_30_gram897_run32 := by decide +kernel

private theorem box12112_30_gram897_run : box12112_30_gram895_right.bind (run row12112Orientation.signs 45 0x543254b142b14251b431b52153214321213051ba429732b654969586928642a574658673b563b263b372b172a15276326532b13271325132532151baa2b8b387a8b572b37283b873b563b263b5825382b372b362a152b832b132) = box12112_30_gram897_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0x543254b142b14251b431b52153214321213051ba429732b654969586928642a574658673b563b263b372b172a15276326532b13271325132532151baa2b8b387a8b572b37283b873b563b263b5825382b372b362a152b832b132 box12112_30_gram897_run0_eq (box12112_30_gram897_run32_eq)

def box12112_30_gram897 : Tree 12 := .close 45 0x543254b142b14251b431b52153214321213051ba429732b654969586928642a574658673b563b263b372b172a15276326532b13271325132532151baa2b8b387a8b572b37283b873b563b263b5825382b372b362a152b832b132
private theorem box12112_30_gram897_checked : box12112_30_gram897.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram895_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram897_run (by decide +kernel)

def box12112_30_gram895 : Tree 12 := .split 36 0xa2b8a8b572b3b8738673b563b263b372b3627632b263b372b263b372b362b263b372b362b263b372b263b063b372b36272857563b2637263b372a1947683b2639162906265326132 2 8 (-130922616308686) box12112_30_gram896 box12112_30_gram897
private theorem box12112_30_gram895_checked : box12112_30_gram895.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram887_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram895_run box12112_30_gram895_left_eq box12112_30_gram895_right_eq box12112_30_gram896_checked box12112_30_gram897_checked

def box12112_30_gram887 : Tree 12 := .split 12 0x927191629271b160728575637263b0636132513260322130 3 6 (80466550703160) box12112_30_gram888 box12112_30_gram895
private theorem box12112_30_gram887_checked : box12112_30_gram887.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram886_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram887_run box12112_30_gram887_left_eq box12112_30_gram887_right_eq box12112_30_gram888_checked box12112_30_gram895_checked

private def box12112_30_gram898_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram886_right.bind (run row12112Orientation.signs 13 0x7521728592717521b160728572837563b0634253513260322130))).map Grid.toRows)
private def box12112_30_gram898_run0 : Option (Grid 12) := box12112_30_gram898_run0Rows.map Grid.ofRows
private theorem box12112_30_gram898_run0_eq : (box12112_30_gram886_right.bind (run row12112Orientation.signs 13 0x7521728592717521b160728572837563b0634253513260322130)) = box12112_30_gram898_run0 := by decide +kernel

private theorem box12112_30_gram898_run : box12112_30_gram886_right.bind (run row12112Orientation.signs 13 0x7521728592717521b160728572837563b0634253513260322130) = box12112_30_gram898_run0 :=
  box12112_30_gram898_run0_eq

private def box12112_30_gram898_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram898_run0 0 0 3 6 (80466550703160) false).map Grid.toRows)
private def box12112_30_gram898_left : Option (Grid 12) := box12112_30_gram898_leftRows.map Grid.ofRows
private theorem box12112_30_gram898_left_eq : splitChild? row12112Orientation.signs box12112_30_gram898_run0 0 0 3 6 (80466550703160) false = box12112_30_gram898_left := by decide +kernel

private def box12112_30_gram898_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram898_run0 0 0 3 6 (80466550703160) true).map Grid.toRows)
private def box12112_30_gram898_right : Option (Grid 12) := box12112_30_gram898_rightRows.map Grid.ofRows
private theorem box12112_30_gram898_right_eq : splitChild? row12112Orientation.signs box12112_30_gram898_run0 0 0 3 6 (80466550703160) true = box12112_30_gram898_right := by decide +kernel

private def box12112_30_gram899_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram898_left.bind (run row12112Orientation.signs 2 0x91626132))).map Grid.toRows)
private def box12112_30_gram899_run0 : Option (Grid 12) := box12112_30_gram899_run0Rows.map Grid.ofRows
private theorem box12112_30_gram899_run0_eq : (box12112_30_gram898_left.bind (run row12112Orientation.signs 2 0x91626132)) = box12112_30_gram899_run0 := by decide +kernel

private theorem box12112_30_gram899_run : box12112_30_gram898_left.bind (run row12112Orientation.signs 2 0x91626132) = box12112_30_gram899_run0 :=
  box12112_30_gram899_run0_eq

private def box12112_30_gram899_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram899_run0 0 0 2 8 (-130922616308686) false).map Grid.toRows)
private def box12112_30_gram899_left : Option (Grid 12) := box12112_30_gram899_leftRows.map Grid.ofRows
private theorem box12112_30_gram899_left_eq : splitChild? row12112Orientation.signs box12112_30_gram899_run0 0 0 2 8 (-130922616308686) false = box12112_30_gram899_left := by decide +kernel

private def box12112_30_gram899_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram899_run0 0 0 2 8 (-130922616308686) true).map Grid.toRows)
private def box12112_30_gram899_right : Option (Grid 12) := box12112_30_gram899_rightRows.map Grid.ofRows
private theorem box12112_30_gram899_right_eq : splitChild? row12112Orientation.signs box12112_30_gram899_run0 0 0 2 8 (-130922616308686) true = box12112_30_gram899_right := by decide +kernel

private def box12112_30_gram900_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram899_left.bind (run row12112Orientation.signs 29 0xb263b372b263b372b263b372b263b3724210b263b3724031b263b3724391b263b3729172936271329271728572837183b2634253538281528132))).map Grid.toRows)
private def box12112_30_gram900_run0 : Option (Grid 12) := box12112_30_gram900_run0Rows.map Grid.ofRows
private theorem box12112_30_gram900_run0_eq : (box12112_30_gram899_left.bind (run row12112Orientation.signs 29 0xb263b372b263b372b263b372b263b3724210b263b3724031b263b3724391b263b3729172936271329271728572837183b2634253538281528132)) = box12112_30_gram900_run0 := by decide +kernel

private theorem box12112_30_gram900_run : box12112_30_gram899_left.bind (run row12112Orientation.signs 29 0xb263b372b263b372b263b372b263b3724210b263b3724031b263b3724391b263b3729172936271329271728572837183b2634253538281528132) = box12112_30_gram900_run0 :=
  box12112_30_gram900_run0_eq

private def box12112_30_gram900_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram900_run0 0 0 2 3 (71719252393982) false).map Grid.toRows)
private def box12112_30_gram900_left : Option (Grid 12) := box12112_30_gram900_leftRows.map Grid.ofRows
private theorem box12112_30_gram900_left_eq : splitChild? row12112Orientation.signs box12112_30_gram900_run0 0 0 2 3 (71719252393982) false = box12112_30_gram900_left := by decide +kernel

private def box12112_30_gram900_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram900_run0 0 0 2 3 (71719252393982) true).map Grid.toRows)
private def box12112_30_gram900_right : Option (Grid 12) := box12112_30_gram900_rightRows.map Grid.ofRows
private theorem box12112_30_gram900_right_eq : splitChild? row12112Orientation.signs box12112_30_gram900_run0 0 0 2 3 (71719252393982) true = box12112_30_gram900_right := by decide +kernel

private def box12112_30_gram901_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram900_left.bind (run row12112Orientation.signs 32 0x51ba51b4b1a4a1949164a954b5639582b372b172a142b432a2b142b19271b45164514351425154baa1947183b563b263425353825182b372b172916281526532b432813271326132513243212130))).map Grid.toRows)
private def box12112_30_gram901_run0 : Option (Grid 12) := box12112_30_gram901_run0Rows.map Grid.ofRows
private theorem box12112_30_gram901_run0_eq : (box12112_30_gram900_left.bind (run row12112Orientation.signs 32 0x51ba51b4b1a4a1949164a954b5639582b372b172a142b432a2b142b19271b45164514351425154baa1947183b563b263425353825182b372b172916281526532b432813271326132513243212130)) = box12112_30_gram901_run0 := by decide +kernel

private def box12112_30_gram901_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram901_run0.bind (run row12112Orientation.signs 7 0x51ba51b4b1a4a1949164a954b563))).map Grid.toRows)
private def box12112_30_gram901_run32 : Option (Grid 12) := box12112_30_gram901_run32Rows.map Grid.ofRows
private theorem box12112_30_gram901_run32_eq : (box12112_30_gram901_run0.bind (run row12112Orientation.signs 7 0x51ba51b4b1a4a1949164a954b563)) = box12112_30_gram901_run32 := by decide +kernel

private theorem box12112_30_gram901_run : box12112_30_gram900_left.bind (run row12112Orientation.signs 39 0x51ba51b4b1a4a1949164a954b5639582b372b172a142b432a2b142b19271b45164514351425154baa1947183b563b263425353825182b372b172916281526532b432813271326132513243212130) = box12112_30_gram901_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0x51ba51b4b1a4a1949164a954b5639582b372b172a142b432a2b142b19271b45164514351425154baa1947183b563b263425353825182b372b172916281526532b432813271326132513243212130 box12112_30_gram901_run0_eq (box12112_30_gram901_run32_eq)

def box12112_30_gram901 : Tree 12 := .close 39 0x51ba51b4b1a4a1949164a954b5639582b372b172a142b432a2b142b19271b45164514351425154baa1947183b563b263425353825182b372b172916281526532b432813271326132513243212130
private theorem box12112_30_gram901_checked : box12112_30_gram901.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram900_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram901_run (by decide +kernel)

private def box12112_30_gram902_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram900_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_30_gram902_run0 : Option (Grid 12) := box12112_30_gram902_run0Rows.map Grid.ofRows
private theorem box12112_30_gram902_run0_eq : (box12112_30_gram900_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_30_gram902_run0 := by decide +kernel

private theorem box12112_30_gram902_run : box12112_30_gram900_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_30_gram902_run0 :=
  box12112_30_gram902_run0_eq

def box12112_30_gram902 : Tree 12 := .close 1 0x8032
private theorem box12112_30_gram902_checked : box12112_30_gram902.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram900_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram902_run (by decide +kernel)

def box12112_30_gram900 : Tree 12 := .split 29 0xb263b372b263b372b263b372b263b3724210b263b3724031b263b3724391b263b3729172936271329271728572837183b2634253538281528132 2 3 (71719252393982) box12112_30_gram901 box12112_30_gram902
private theorem box12112_30_gram900_checked : box12112_30_gram900.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram899_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram900_run box12112_30_gram900_left_eq box12112_30_gram900_right_eq box12112_30_gram901_checked box12112_30_gram902_checked

private def box12112_30_gram903_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram899_right.bind (run row12112Orientation.signs 11 0xb263b372b263b3724031b263b372439193627285b263))).map Grid.toRows)
private def box12112_30_gram903_run0 : Option (Grid 12) := box12112_30_gram903_run0Rows.map Grid.ofRows
private theorem box12112_30_gram903_run0_eq : (box12112_30_gram899_right.bind (run row12112Orientation.signs 11 0xb263b372b263b3724031b263b372439193627285b263)) = box12112_30_gram903_run0 := by decide +kernel

private theorem box12112_30_gram903_run : box12112_30_gram899_right.bind (run row12112Orientation.signs 11 0xb263b372b263b3724031b263b372439193627285b263) = box12112_30_gram903_run0 :=
  box12112_30_gram903_run0_eq

private def box12112_30_gram903_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram903_run0 0 0 2 3 (71719252393982) false).map Grid.toRows)
private def box12112_30_gram903_left : Option (Grid 12) := box12112_30_gram903_leftRows.map Grid.ofRows
private theorem box12112_30_gram903_left_eq : splitChild? row12112Orientation.signs box12112_30_gram903_run0 0 0 2 3 (71719252393982) false = box12112_30_gram903_left := by decide +kernel

private def box12112_30_gram903_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram903_run0 0 0 2 3 (71719252393982) true).map Grid.toRows)
private def box12112_30_gram903_right : Option (Grid 12) := box12112_30_gram903_rightRows.map Grid.ofRows
private theorem box12112_30_gram903_right_eq : splitChild? row12112Orientation.signs box12112_30_gram903_run0 0 0 2 3 (71719252393982) true = box12112_30_gram903_right := by decide +kernel

private def box12112_30_gram904_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram903_left.bind (run row12112Orientation.signs 32 0x6194917474b2b43242b164514251b42174214321421054ba42967483b2638453b372b172b432b13264514031432154bab563b263b372b4324391421072837183b263b372936291628152653281326132513292712130))).map Grid.toRows)
private def box12112_30_gram904_run0 : Option (Grid 12) := box12112_30_gram904_run0Rows.map Grid.ofRows
private theorem box12112_30_gram904_run0_eq : (box12112_30_gram903_left.bind (run row12112Orientation.signs 32 0x6194917474b2b43242b164514251b42174214321421054ba42967483b2638453b372b172b432b13264514031432154bab563b263b372b4324391421072837183b263b372936291628152653281326132513292712130)) = box12112_30_gram904_run0 := by decide +kernel

private def box12112_30_gram904_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram904_run0.bind (run row12112Orientation.signs 11 0x6194917474b2b43242b164514251b421742143214210))).map Grid.toRows)
private def box12112_30_gram904_run32 : Option (Grid 12) := box12112_30_gram904_run32Rows.map Grid.ofRows
private theorem box12112_30_gram904_run32_eq : (box12112_30_gram904_run0.bind (run row12112Orientation.signs 11 0x6194917474b2b43242b164514251b421742143214210)) = box12112_30_gram904_run32 := by decide +kernel

private theorem box12112_30_gram904_run : box12112_30_gram903_left.bind (run row12112Orientation.signs 43 0x6194917474b2b43242b164514251b42174214321421054ba42967483b2638453b372b172b432b13264514031432154bab563b263b372b4324391421072837183b263b372936291628152653281326132513292712130) = box12112_30_gram904_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0x6194917474b2b43242b164514251b42174214321421054ba42967483b2638453b372b172b432b13264514031432154bab563b263b372b4324391421072837183b263b372936291628152653281326132513292712130 box12112_30_gram904_run0_eq (box12112_30_gram904_run32_eq)

def box12112_30_gram904 : Tree 12 := .close 43 0x6194917474b2b43242b164514251b42174214321421054ba42967483b2638453b372b172b432b13264514031432154bab563b263b372b4324391421072837183b263b372936291628152653281326132513292712130
private theorem box12112_30_gram904_checked : box12112_30_gram904.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram903_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram904_run (by decide +kernel)

private def box12112_30_gram905_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram903_right.bind (run row12112Orientation.signs 18 0xb241b4214296b1326451425154bab563b372b4324321b263b37243914210728391622130))).map Grid.toRows)
private def box12112_30_gram905_run0 : Option (Grid 12) := box12112_30_gram905_run0Rows.map Grid.ofRows
private theorem box12112_30_gram905_run0_eq : (box12112_30_gram903_right.bind (run row12112Orientation.signs 18 0xb241b4214296b1326451425154bab563b372b4324321b263b37243914210728391622130)) = box12112_30_gram905_run0 := by decide +kernel

private theorem box12112_30_gram905_run : box12112_30_gram903_right.bind (run row12112Orientation.signs 18 0xb241b4214296b1326451425154bab563b372b4324321b263b37243914210728391622130) = box12112_30_gram905_run0 :=
  box12112_30_gram905_run0_eq

def box12112_30_gram905 : Tree 12 := .close 18 0xb241b4214296b1326451425154bab563b372b4324321b263b37243914210728391622130
private theorem box12112_30_gram905_checked : box12112_30_gram905.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram903_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram905_run (by decide +kernel)

def box12112_30_gram903 : Tree 12 := .split 11 0xb263b372b263b3724031b263b372439193627285b263 2 3 (71719252393982) box12112_30_gram904 box12112_30_gram905
private theorem box12112_30_gram903_checked : box12112_30_gram903.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram899_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram903_run box12112_30_gram903_left_eq box12112_30_gram903_right_eq box12112_30_gram904_checked box12112_30_gram905_checked

def box12112_30_gram899 : Tree 12 := .split 2 0x91626132 2 8 (-130922616308686) box12112_30_gram900 box12112_30_gram903
private theorem box12112_30_gram899_checked : box12112_30_gram899.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram898_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram899_run box12112_30_gram899_left_eq box12112_30_gram899_right_eq box12112_30_gram900_checked box12112_30_gram903_checked

private def box12112_30_gram906_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram898_right.bind (run row12112Orientation.signs 5 0x72637683816391626132))).map Grid.toRows)
private def box12112_30_gram906_run0 : Option (Grid 12) := box12112_30_gram906_run0Rows.map Grid.ofRows
private theorem box12112_30_gram906_run0_eq : (box12112_30_gram898_right.bind (run row12112Orientation.signs 5 0x72637683816391626132)) = box12112_30_gram906_run0 := by decide +kernel

private theorem box12112_30_gram906_run : box12112_30_gram898_right.bind (run row12112Orientation.signs 5 0x72637683816391626132) = box12112_30_gram906_run0 :=
  box12112_30_gram906_run0_eq

private def box12112_30_gram906_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram906_run0 0 0 2 8 (-130922616308686) false).map Grid.toRows)
private def box12112_30_gram906_left : Option (Grid 12) := box12112_30_gram906_leftRows.map Grid.ofRows
private theorem box12112_30_gram906_left_eq : splitChild? row12112Orientation.signs box12112_30_gram906_run0 0 0 2 8 (-130922616308686) false = box12112_30_gram906_left := by decide +kernel

private def box12112_30_gram906_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram906_run0 0 0 2 8 (-130922616308686) true).map Grid.toRows)
private def box12112_30_gram906_right : Option (Grid 12) := box12112_30_gram906_rightRows.map Grid.ofRows
private theorem box12112_30_gram906_right_eq : splitChild? row12112Orientation.signs box12112_30_gram906_run0 0 0 2 8 (-130922616308686) true = box12112_30_gram906_right := by decide +kernel

private def box12112_30_gram907_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram906_left.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b3724210b263b3724031439172857283b263425353829362))).map Grid.toRows)
private def box12112_30_gram907_run0 : Option (Grid 12) := box12112_30_gram907_run0Rows.map Grid.ofRows
private theorem box12112_30_gram907_run0_eq : (box12112_30_gram906_left.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b3724210b263b3724031439172857283b263425353829362)) = box12112_30_gram907_run0 := by decide +kernel

private theorem box12112_30_gram907_run : box12112_30_gram906_left.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b3724210b263b3724031439172857283b263425353829362) = box12112_30_gram907_run0 :=
  box12112_30_gram907_run0_eq

private def box12112_30_gram907_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram907_run0 0 0 2 3 (71719252393982) false).map Grid.toRows)
private def box12112_30_gram907_left : Option (Grid 12) := box12112_30_gram907_leftRows.map Grid.ofRows
private theorem box12112_30_gram907_left_eq : splitChild? row12112Orientation.signs box12112_30_gram907_run0 0 0 2 3 (71719252393982) false = box12112_30_gram907_left := by decide +kernel

private def box12112_30_gram907_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram907_run0 0 0 2 3 (71719252393982) true).map Grid.toRows)
private def box12112_30_gram907_right : Option (Grid 12) := box12112_30_gram907_rightRows.map Grid.ofRows
private theorem box12112_30_gram907_right_eq : splitChild? row12112Orientation.signs box12112_30_gram907_run0 0 0 2 3 (71719252393982) true = box12112_30_gram907_right := by decide +kernel

private def box12112_30_gram908_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram907_left.bind (run row12112Orientation.signs 26 0x6194917474b2b432743264514351425154ba74837283b563b2638453425353825182b372b3626532b43281327132513243212130))).map Grid.toRows)
private def box12112_30_gram908_run0 : Option (Grid 12) := box12112_30_gram908_run0Rows.map Grid.ofRows
private theorem box12112_30_gram908_run0_eq : (box12112_30_gram907_left.bind (run row12112Orientation.signs 26 0x6194917474b2b432743264514351425154ba74837283b563b2638453425353825182b372b3626532b43281327132513243212130)) = box12112_30_gram908_run0 := by decide +kernel

private theorem box12112_30_gram908_run : box12112_30_gram907_left.bind (run row12112Orientation.signs 26 0x6194917474b2b432743264514351425154ba74837283b563b2638453425353825182b372b3626532b43281327132513243212130) = box12112_30_gram908_run0 :=
  box12112_30_gram908_run0_eq

def box12112_30_gram908 : Tree 12 := .close 26 0x6194917474b2b432743264514351425154ba74837283b563b2638453425353825182b372b3626532b43281327132513243212130
private theorem box12112_30_gram908_checked : box12112_30_gram908.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram907_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram908_run (by decide +kernel)

private def box12112_30_gram909_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram907_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_30_gram909_run0 : Option (Grid 12) := box12112_30_gram909_run0Rows.map Grid.ofRows
private theorem box12112_30_gram909_run0_eq : (box12112_30_gram907_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_30_gram909_run0 := by decide +kernel

private theorem box12112_30_gram909_run : box12112_30_gram907_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_30_gram909_run0 :=
  box12112_30_gram909_run0_eq

def box12112_30_gram909 : Tree 12 := .close 1 0x8032
private theorem box12112_30_gram909_checked : box12112_30_gram909.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram907_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram909_run (by decide +kernel)

def box12112_30_gram907 : Tree 12 := .split 19 0xb263b372b263b372b263b372b263b3724210b263b3724031439172857283b263425353829362 2 3 (71719252393982) box12112_30_gram908 box12112_30_gram909
private theorem box12112_30_gram907_checked : box12112_30_gram907.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram906_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram907_run box12112_30_gram907_left_eq box12112_30_gram907_right_eq box12112_30_gram908_checked box12112_30_gram909_checked

private def box12112_30_gram910_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram906_right.bind (run row12112Orientation.signs 13 0xb263b37242104031b263b37243919362927172857183b2638152))).map Grid.toRows)
private def box12112_30_gram910_run0 : Option (Grid 12) := box12112_30_gram910_run0Rows.map Grid.ofRows
private theorem box12112_30_gram910_run0_eq : (box12112_30_gram906_right.bind (run row12112Orientation.signs 13 0xb263b37242104031b263b37243919362927172857183b2638152)) = box12112_30_gram910_run0 := by decide +kernel

private theorem box12112_30_gram910_run : box12112_30_gram906_right.bind (run row12112Orientation.signs 13 0xb263b37242104031b263b37243919362927172857183b2638152) = box12112_30_gram910_run0 :=
  box12112_30_gram910_run0_eq

private def box12112_30_gram910_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram910_run0 0 0 2 3 (71719252393982) false).map Grid.toRows)
private def box12112_30_gram910_left : Option (Grid 12) := box12112_30_gram910_leftRows.map Grid.ofRows
private theorem box12112_30_gram910_left_eq : splitChild? row12112Orientation.signs box12112_30_gram910_run0 0 0 2 3 (71719252393982) false = box12112_30_gram910_left := by decide +kernel

private def box12112_30_gram910_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram910_run0 0 0 2 3 (71719252393982) true).map Grid.toRows)
private def box12112_30_gram910_right : Option (Grid 12) := box12112_30_gram910_rightRows.map Grid.ofRows
private theorem box12112_30_gram910_right_eq : splitChild? row12112Orientation.signs box12112_30_gram910_run0 0 0 2 3 (71719252393982) true = box12112_30_gram910_right := by decide +kernel

private def box12112_30_gram911_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram910_left.bind (run row12112Orientation.signs 16 0xb241b4214296b432b1326451425154bab563b263b3726532b432513243212130))).map Grid.toRows)
private def box12112_30_gram911_run0 : Option (Grid 12) := box12112_30_gram911_run0Rows.map Grid.ofRows
private theorem box12112_30_gram911_run0_eq : (box12112_30_gram910_left.bind (run row12112Orientation.signs 16 0xb241b4214296b432b1326451425154bab563b263b3726532b432513243212130)) = box12112_30_gram911_run0 := by decide +kernel

private theorem box12112_30_gram911_run : box12112_30_gram910_left.bind (run row12112Orientation.signs 16 0xb241b4214296b432b1326451425154bab563b263b3726532b432513243212130) = box12112_30_gram911_run0 :=
  box12112_30_gram911_run0_eq

def box12112_30_gram911 : Tree 12 := .close 16 0xb241b4214296b432b1326451425154bab563b263b3726532b432513243212130
private theorem box12112_30_gram911_checked : box12112_30_gram911.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram910_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram911_run (by decide +kernel)

private def box12112_30_gram912_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram910_right.bind (run row12112Orientation.signs 17 0xb241b4214296b1326451425154bab563b43243214253b372b3626532613251322130))).map Grid.toRows)
private def box12112_30_gram912_run0 : Option (Grid 12) := box12112_30_gram912_run0Rows.map Grid.ofRows
private theorem box12112_30_gram912_run0_eq : (box12112_30_gram910_right.bind (run row12112Orientation.signs 17 0xb241b4214296b1326451425154bab563b43243214253b372b3626532613251322130)) = box12112_30_gram912_run0 := by decide +kernel

private theorem box12112_30_gram912_run : box12112_30_gram910_right.bind (run row12112Orientation.signs 17 0xb241b4214296b1326451425154bab563b43243214253b372b3626532613251322130) = box12112_30_gram912_run0 :=
  box12112_30_gram912_run0_eq

def box12112_30_gram912 : Tree 12 := .close 17 0xb241b4214296b1326451425154bab563b43243214253b372b3626532613251322130
private theorem box12112_30_gram912_checked : box12112_30_gram912.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram910_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram912_run (by decide +kernel)

def box12112_30_gram910 : Tree 12 := .split 13 0xb263b37242104031b263b37243919362927172857183b2638152 2 3 (71719252393982) box12112_30_gram911 box12112_30_gram912
private theorem box12112_30_gram910_checked : box12112_30_gram910.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram906_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram910_run box12112_30_gram910_left_eq box12112_30_gram910_right_eq box12112_30_gram911_checked box12112_30_gram912_checked

def box12112_30_gram906 : Tree 12 := .split 5 0x72637683816391626132 2 8 (-130922616308686) box12112_30_gram907 box12112_30_gram910
private theorem box12112_30_gram906_checked : box12112_30_gram906.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram898_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram906_run box12112_30_gram906_left_eq box12112_30_gram906_right_eq box12112_30_gram907_checked box12112_30_gram910_checked

def box12112_30_gram898 : Tree 12 := .split 13 0x7521728592717521b160728572837563b0634253513260322130 3 6 (80466550703160) box12112_30_gram899 box12112_30_gram906
private theorem box12112_30_gram898_checked : box12112_30_gram898.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram886_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram898_run box12112_30_gram898_left_eq box12112_30_gram898_right_eq box12112_30_gram899_checked box12112_30_gram906_checked

def box12112_30_gram886 : Tree 12 := .split 0 0x0 2 3 (65741698045356) box12112_30_gram887 box12112_30_gram898
private theorem box12112_30_gram886_checked : box12112_30_gram886.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram874_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram886_run box12112_30_gram886_left_eq box12112_30_gram886_right_eq box12112_30_gram887_checked box12112_30_gram898_checked

def box12112_30_gram874 : Tree 12 := .split 4 0x7683516265326132 2 8 (-142149976792584) box12112_30_gram875 box12112_30_gram886
theorem box12112_30_gram874_checked : box12112_30_gram874.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram873_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram874_run box12112_30_gram874_left_eq box12112_30_gram874_right_eq box12112_30_gram875_checked box12112_30_gram886_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
