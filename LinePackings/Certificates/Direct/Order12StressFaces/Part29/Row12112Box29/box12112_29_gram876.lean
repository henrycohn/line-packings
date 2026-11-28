module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.Bounds

/-! # Gram checks for row 12112 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_29_gram876_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram875_left.bind (run row12112Orientation.signs 4 0x7683516265326132))).map Grid.toRows)
private def box12112_29_gram876_run0 : Option (Grid 12) := box12112_29_gram876_run0Rows.map Grid.ofRows
private theorem box12112_29_gram876_run0_eq : (box12112_29_gram875_left.bind (run row12112Orientation.signs 4 0x7683516265326132)) = box12112_29_gram876_run0 := by decide +kernel

private theorem box12112_29_gram876_run : box12112_29_gram875_left.bind (run row12112Orientation.signs 4 0x7683516265326132) = box12112_29_gram876_run0 :=
  box12112_29_gram876_run0_eq

private def box12112_29_gram876_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram876_run0 0 0 2 8 (-141828560338007) false).map Grid.toRows)
private def box12112_29_gram876_left : Option (Grid 12) := box12112_29_gram876_leftRows.map Grid.ofRows
private theorem box12112_29_gram876_left_eq : splitChild? row12112Orientation.signs box12112_29_gram876_run0 0 0 2 8 (-141828560338007) false = box12112_29_gram876_left := by decide +kernel

private def box12112_29_gram876_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram876_run0 0 0 2 8 (-141828560338007) true).map Grid.toRows)
private def box12112_29_gram876_right : Option (Grid 12) := box12112_29_gram876_rightRows.map Grid.ofRows
private theorem box12112_29_gram876_right_eq : splitChild? row12112Orientation.signs box12112_29_gram876_run0 0 0 2 8 (-141828560338007) true = box12112_29_gram876_right := by decide +kernel

private def box12112_29_gram877_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram876_left.bind (run row12112Orientation.signs 1 0xb162))).map Grid.toRows)
private def box12112_29_gram877_run0 : Option (Grid 12) := box12112_29_gram877_run0Rows.map Grid.ofRows
private theorem box12112_29_gram877_run0_eq : (box12112_29_gram876_left.bind (run row12112Orientation.signs 1 0xb162)) = box12112_29_gram877_run0 := by decide +kernel

private theorem box12112_29_gram877_run : box12112_29_gram876_left.bind (run row12112Orientation.signs 1 0xb162) = box12112_29_gram877_run0 :=
  box12112_29_gram877_run0_eq

private def box12112_29_gram877_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram877_run0 0 0 2 3 (65621689407878) false).map Grid.toRows)
private def box12112_29_gram877_left : Option (Grid 12) := box12112_29_gram877_leftRows.map Grid.ofRows
private theorem box12112_29_gram877_left_eq : splitChild? row12112Orientation.signs box12112_29_gram877_run0 0 0 2 3 (65621689407878) false = box12112_29_gram877_left := by decide +kernel

private def box12112_29_gram877_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram877_run0 0 0 2 3 (65621689407878) true).map Grid.toRows)
private def box12112_29_gram877_right : Option (Grid 12) := box12112_29_gram877_rightRows.map Grid.ofRows
private theorem box12112_29_gram877_right_eq : splitChild? row12112Orientation.signs box12112_29_gram877_run0 0 0 2 3 (65621689407878) true = box12112_29_gram877_right := by decide +kernel

private def box12112_29_gram878_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram877_left.bind (run row12112Orientation.signs 10 0x7285927182317521728371838152813251322130))).map Grid.toRows)
private def box12112_29_gram878_run0 : Option (Grid 12) := box12112_29_gram878_run0Rows.map Grid.ofRows
private theorem box12112_29_gram878_run0_eq : (box12112_29_gram877_left.bind (run row12112Orientation.signs 10 0x7285927182317521728371838152813251322130)) = box12112_29_gram878_run0 := by decide +kernel

private theorem box12112_29_gram878_run : box12112_29_gram877_left.bind (run row12112Orientation.signs 10 0x7285927182317521728371838152813251322130) = box12112_29_gram878_run0 :=
  box12112_29_gram878_run0_eq

private def box12112_29_gram878_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram878_run0 0 0 3 6 (80115272322727) false).map Grid.toRows)
private def box12112_29_gram878_left : Option (Grid 12) := box12112_29_gram878_leftRows.map Grid.ofRows
private theorem box12112_29_gram878_left_eq : splitChild? row12112Orientation.signs box12112_29_gram878_run0 0 0 3 6 (80115272322727) false = box12112_29_gram878_left := by decide +kernel

private def box12112_29_gram878_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram878_run0 0 0 3 6 (80115272322727) true).map Grid.toRows)
private def box12112_29_gram878_right : Option (Grid 12) := box12112_29_gram878_rightRows.map Grid.ofRows
private theorem box12112_29_gram878_right_eq : splitChild? row12112Orientation.signs box12112_29_gram878_run0 0 0 3 6 (80115272322727) true = box12112_29_gram878_right := by decide +kernel

private def box12112_29_gram879_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram878_left.bind (run row12112Orientation.signs 2 0xb873b372))).map Grid.toRows)
private def box12112_29_gram879_run0 : Option (Grid 12) := box12112_29_gram879_run0Rows.map Grid.ofRows
private theorem box12112_29_gram879_run0_eq : (box12112_29_gram878_left.bind (run row12112Orientation.signs 2 0xb873b372)) = box12112_29_gram879_run0 := by decide +kernel

private theorem box12112_29_gram879_run : box12112_29_gram878_left.bind (run row12112Orientation.signs 2 0xb873b372) = box12112_29_gram879_run0 :=
  box12112_29_gram879_run0_eq

private def box12112_29_gram879_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram879_run0 0 0 2 8 (-152781322364143) false).map Grid.toRows)
private def box12112_29_gram879_left : Option (Grid 12) := box12112_29_gram879_leftRows.map Grid.ofRows
private theorem box12112_29_gram879_left_eq : splitChild? row12112Orientation.signs box12112_29_gram879_run0 0 0 2 8 (-152781322364143) false = box12112_29_gram879_left := by decide +kernel

private def box12112_29_gram879_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram879_run0 0 0 2 8 (-152781322364143) true).map Grid.toRows)
private def box12112_29_gram879_right : Option (Grid 12) := box12112_29_gram879_rightRows.map Grid.ofRows
private theorem box12112_29_gram879_right_eq : splitChild? row12112Orientation.signs box12112_29_gram879_run0 0 0 2 8 (-152781322364143) true = box12112_29_gram879_right := by decide +kernel

private def box12112_29_gram880_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram879_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_29_gram880_run0 : Option (Grid 12) := box12112_29_gram880_run0Rows.map Grid.ofRows
private theorem box12112_29_gram880_run0_eq : (box12112_29_gram879_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_29_gram880_run0 := by decide +kernel

private theorem box12112_29_gram880_run : box12112_29_gram879_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_29_gram880_run0 :=
  box12112_29_gram880_run0_eq

def box12112_29_gram880 : Tree 12 := .close 1 0x8032
private theorem box12112_29_gram880_checked : box12112_29_gram880.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram879_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram880_run (by decide +kernel)

private def box12112_29_gram881_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram879_right.bind (run row12112Orientation.signs 16 0xa2b8a8b5b563b263b372b263b872b372b263b372b263b37265327285b2635382))).map Grid.toRows)
private def box12112_29_gram881_run0 : Option (Grid 12) := box12112_29_gram881_run0Rows.map Grid.ofRows
private theorem box12112_29_gram881_run0_eq : (box12112_29_gram879_right.bind (run row12112Orientation.signs 16 0xa2b8a8b5b563b263b372b263b872b372b263b372b263b37265327285b2635382)) = box12112_29_gram881_run0 := by decide +kernel

private theorem box12112_29_gram881_run : box12112_29_gram879_right.bind (run row12112Orientation.signs 16 0xa2b8a8b5b563b263b372b263b872b372b263b372b263b37265327285b2635382) = box12112_29_gram881_run0 :=
  box12112_29_gram881_run0_eq

private def box12112_29_gram881_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram881_run0 0 0 2 3 (59572595283871) false).map Grid.toRows)
private def box12112_29_gram881_left : Option (Grid 12) := box12112_29_gram881_leftRows.map Grid.ofRows
private theorem box12112_29_gram881_left_eq : splitChild? row12112Orientation.signs box12112_29_gram881_run0 0 0 2 3 (59572595283871) false = box12112_29_gram881_left := by decide +kernel

private def box12112_29_gram881_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram881_run0 0 0 2 3 (59572595283871) true).map Grid.toRows)
private def box12112_29_gram881_right : Option (Grid 12) := box12112_29_gram881_rightRows.map Grid.ofRows
private theorem box12112_29_gram881_right_eq : splitChild? row12112Orientation.signs box12112_29_gram881_run0 0 0 2 3 (59572595283871) true = box12112_29_gram881_right := by decide +kernel

private def box12112_29_gram882_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram881_left.bind (run row12112Orientation.signs 13 0x51bab1a5a194b5635382b3729162a1526532b132613251322130))).map Grid.toRows)
private def box12112_29_gram882_run0 : Option (Grid 12) := box12112_29_gram882_run0Rows.map Grid.ofRows
private theorem box12112_29_gram882_run0_eq : (box12112_29_gram881_left.bind (run row12112Orientation.signs 13 0x51bab1a5a194b5635382b3729162a1526532b132613251322130)) = box12112_29_gram882_run0 := by decide +kernel

private theorem box12112_29_gram882_run : box12112_29_gram881_left.bind (run row12112Orientation.signs 13 0x51bab1a5a194b5635382b3729162a1526532b132613251322130) = box12112_29_gram882_run0 :=
  box12112_29_gram882_run0_eq

def box12112_29_gram882 : Tree 12 := .close 13 0x51bab1a5a194b5635382b3729162a1526532b132613251322130
private theorem box12112_29_gram882_checked : box12112_29_gram882.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram881_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram882_run (by decide +kernel)

private def box12112_29_gram883_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram881_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_29_gram883_run0 : Option (Grid 12) := box12112_29_gram883_run0Rows.map Grid.ofRows
private theorem box12112_29_gram883_run0_eq : (box12112_29_gram881_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_29_gram883_run0 := by decide +kernel

private theorem box12112_29_gram883_run : box12112_29_gram881_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_29_gram883_run0 :=
  box12112_29_gram883_run0_eq

def box12112_29_gram883 : Tree 12 := .close 1 0x8032
private theorem box12112_29_gram883_checked : box12112_29_gram883.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram881_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram883_run (by decide +kernel)

def box12112_29_gram881 : Tree 12 := .split 16 0xa2b8a8b5b563b263b372b263b872b372b263b372b263b37265327285b2635382 2 3 (59572595283871) box12112_29_gram882 box12112_29_gram883
private theorem box12112_29_gram881_checked : box12112_29_gram881.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram879_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram881_run box12112_29_gram881_left_eq box12112_29_gram881_right_eq box12112_29_gram882_checked box12112_29_gram883_checked

def box12112_29_gram879 : Tree 12 := .split 2 0xb873b372 2 8 (-152781322364143) box12112_29_gram880 box12112_29_gram881
private theorem box12112_29_gram879_checked : box12112_29_gram879.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram878_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram879_run box12112_29_gram879_left_eq box12112_29_gram879_right_eq box12112_29_gram880_checked box12112_29_gram881_checked

private def box12112_29_gram884_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram878_right.bind (run row12112Orientation.signs 29 0xb263b372b263b372b362b263b372b263b372b3624210b263b372b3624031b263b372806243918673b263b37293629162b0629062763261326032))).map Grid.toRows)
private def box12112_29_gram884_run0 : Option (Grid 12) := box12112_29_gram884_run0Rows.map Grid.ofRows
private theorem box12112_29_gram884_run0_eq : (box12112_29_gram878_right.bind (run row12112Orientation.signs 29 0xb263b372b263b372b362b263b372b263b372b3624210b263b372b3624031b263b372806243918673b263b37293629162b0629062763261326032)) = box12112_29_gram884_run0 := by decide +kernel

private theorem box12112_29_gram884_run : box12112_29_gram878_right.bind (run row12112Orientation.signs 29 0xb263b372b263b372b362b263b372b263b372b3624210b263b372b3624031b263b372806243918673b263b37293629162b0629062763261326032) = box12112_29_gram884_run0 :=
  box12112_29_gram884_run0_eq

private def box12112_29_gram884_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram884_run0 0 0 2 8 (-152781322364143) false).map Grid.toRows)
private def box12112_29_gram884_left : Option (Grid 12) := box12112_29_gram884_leftRows.map Grid.ofRows
private theorem box12112_29_gram884_left_eq : splitChild? row12112Orientation.signs box12112_29_gram884_run0 0 0 2 8 (-152781322364143) false = box12112_29_gram884_left := by decide +kernel

private def box12112_29_gram884_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram884_run0 0 0 2 8 (-152781322364143) true).map Grid.toRows)
private def box12112_29_gram884_right : Option (Grid 12) := box12112_29_gram884_rightRows.map Grid.ofRows
private theorem box12112_29_gram884_right_eq : splitChild? row12112Orientation.signs box12112_29_gram884_run0 0 0 2 8 (-152781322364143) true = box12112_29_gram884_right := by decide +kernel

private def box12112_29_gram885_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram884_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_29_gram885_run0 : Option (Grid 12) := box12112_29_gram885_run0Rows.map Grid.ofRows
private theorem box12112_29_gram885_run0_eq : (box12112_29_gram884_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_29_gram885_run0 := by decide +kernel

private theorem box12112_29_gram885_run : box12112_29_gram884_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_29_gram885_run0 :=
  box12112_29_gram885_run0_eq

def box12112_29_gram885 : Tree 12 := .close 1 0x8032
private theorem box12112_29_gram885_checked : box12112_29_gram885.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram884_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram885_run (by decide +kernel)

private def box12112_29_gram886_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram884_right.bind (run row12112Orientation.signs 32 0xb194b432b132435142514321b98054ba51bab563b263b372b362a152b432b132b03243919071425151baa2b893b6a8b5b873b563b263706376b2b372b36293628062a152b1329271b980a2b8a8b5a194b8738673b563b263b063b3729172763265327132513290717285b26370635382b372b362))).map Grid.toRows)
private def box12112_29_gram886_run0 : Option (Grid 12) := box12112_29_gram886_run0Rows.map Grid.ofRows
private theorem box12112_29_gram886_run0_eq : (box12112_29_gram884_right.bind (run row12112Orientation.signs 32 0xb194b432b132435142514321b98054ba51bab563b263b372b362a152b432b132b03243919071425151baa2b893b6a8b5b873b563b263706376b2b372b36293628062a152b1329271b980a2b8a8b5a194b8738673b563b263b063b3729172763265327132513290717285b26370635382b372b362)) = box12112_29_gram886_run0 := by decide +kernel

private def box12112_29_gram886_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram886_run0.bind (run row12112Orientation.signs 26 0xb194b432b132435142514321b98054ba51bab563b263b372b362a152b432b132b03243919071425151baa2b893b6a8b5b873b563))).map Grid.toRows)
private def box12112_29_gram886_run32 : Option (Grid 12) := box12112_29_gram886_run32Rows.map Grid.ofRows
private theorem box12112_29_gram886_run32_eq : (box12112_29_gram886_run0.bind (run row12112Orientation.signs 26 0xb194b432b132435142514321b98054ba51bab563b263b372b362a152b432b132b03243919071425151baa2b893b6a8b5b873b563)) = box12112_29_gram886_run32 := by decide +kernel

private theorem box12112_29_gram886_run : box12112_29_gram884_right.bind (run row12112Orientation.signs 58 0xb194b432b132435142514321b98054ba51bab563b263b372b362a152b432b132b03243919071425151baa2b893b6a8b5b873b563b263706376b2b372b36293628062a152b1329271b980a2b8a8b5a194b8738673b563b263b063b3729172763265327132513290717285b26370635382b372b362) = box12112_29_gram886_run32 :=
  run_from_eq row12112Orientation.signs 32 26 0xb194b432b132435142514321b98054ba51bab563b263b372b362a152b432b132b03243919071425151baa2b893b6a8b5b873b563b263706376b2b372b36293628062a152b1329271b980a2b8a8b5a194b8738673b563b263b063b3729172763265327132513290717285b26370635382b372b362 box12112_29_gram886_run0_eq (box12112_29_gram886_run32_eq)

def box12112_29_gram886 : Tree 12 := .close 58 0xb194b432b132435142514321b98054ba51bab563b263b372b362a152b432b132b03243919071425151baa2b893b6a8b5b873b563b263706376b2b372b36293628062a152b1329271b980a2b8a8b5a194b8738673b563b263b063b3729172763265327132513290717285b26370635382b372b362
private theorem box12112_29_gram886_checked : box12112_29_gram886.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram884_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram886_run (by decide +kernel)

def box12112_29_gram884 : Tree 12 := .split 29 0xb263b372b263b372b362b263b372b263b372b3624210b263b372b3624031b263b372806243918673b263b37293629162b0629062763261326032 2 8 (-152781322364143) box12112_29_gram885 box12112_29_gram886
private theorem box12112_29_gram884_checked : box12112_29_gram884.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram878_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram884_run box12112_29_gram884_left_eq box12112_29_gram884_right_eq box12112_29_gram885_checked box12112_29_gram886_checked

def box12112_29_gram878 : Tree 12 := .split 10 0x7285927182317521728371838152813251322130 3 6 (80115272322727) box12112_29_gram879 box12112_29_gram884
private theorem box12112_29_gram878_checked : box12112_29_gram878.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram877_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram878_run box12112_29_gram878_left_eq box12112_29_gram878_right_eq box12112_29_gram879_checked box12112_29_gram884_checked

private def box12112_29_gram887_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram877_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_29_gram887_run0 : Option (Grid 12) := box12112_29_gram887_run0Rows.map Grid.ofRows
private theorem box12112_29_gram887_run0_eq : (box12112_29_gram877_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_29_gram887_run0 := by decide +kernel

private theorem box12112_29_gram887_run : box12112_29_gram877_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_29_gram887_run0 :=
  box12112_29_gram887_run0_eq

def box12112_29_gram887 : Tree 12 := .close 1 0x8032
private theorem box12112_29_gram887_checked : box12112_29_gram887.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram877_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram887_run (by decide +kernel)

def box12112_29_gram877 : Tree 12 := .split 1 0xb162 2 3 (65621689407878) box12112_29_gram878 box12112_29_gram887
private theorem box12112_29_gram877_checked : box12112_29_gram877.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram876_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram877_run box12112_29_gram877_left_eq box12112_29_gram877_right_eq box12112_29_gram878_checked box12112_29_gram887_checked

private theorem box12112_29_gram888_run : box12112_29_gram876_right.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram876_right :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram876_right

private def box12112_29_gram888_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram876_right 0 0 2 3 (65621689407878) false).map Grid.toRows)
private def box12112_29_gram888_left : Option (Grid 12) := box12112_29_gram888_leftRows.map Grid.ofRows
private theorem box12112_29_gram888_left_eq : splitChild? row12112Orientation.signs box12112_29_gram876_right 0 0 2 3 (65621689407878) false = box12112_29_gram888_left := by decide +kernel

private def box12112_29_gram888_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram876_right 0 0 2 3 (65621689407878) true).map Grid.toRows)
private def box12112_29_gram888_right : Option (Grid 12) := box12112_29_gram888_rightRows.map Grid.ofRows
private theorem box12112_29_gram888_right_eq : splitChild? row12112Orientation.signs box12112_29_gram876_right 0 0 2 3 (65621689407878) true = box12112_29_gram888_right := by decide +kernel

private def box12112_29_gram889_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram888_left.bind (run row12112Orientation.signs 18 0xb263b3729271b263b37291629271b16072857563b2637263b06365326132513260322130))).map Grid.toRows)
private def box12112_29_gram889_run0 : Option (Grid 12) := box12112_29_gram889_run0Rows.map Grid.ofRows
private theorem box12112_29_gram889_run0_eq : (box12112_29_gram888_left.bind (run row12112Orientation.signs 18 0xb263b3729271b263b37291629271b16072857563b2637263b06365326132513260322130)) = box12112_29_gram889_run0 := by decide +kernel

private theorem box12112_29_gram889_run : box12112_29_gram888_left.bind (run row12112Orientation.signs 18 0xb263b3729271b263b37291629271b16072857563b2637263b06365326132513260322130) = box12112_29_gram889_run0 :=
  box12112_29_gram889_run0_eq

private def box12112_29_gram889_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram889_run0 0 0 3 6 (80115272322727) false).map Grid.toRows)
private def box12112_29_gram889_left : Option (Grid 12) := box12112_29_gram889_leftRows.map Grid.ofRows
private theorem box12112_29_gram889_left_eq : splitChild? row12112Orientation.signs box12112_29_gram889_run0 0 0 3 6 (80115272322727) false = box12112_29_gram889_left := by decide +kernel

private def box12112_29_gram889_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram889_run0 0 0 3 6 (80115272322727) true).map Grid.toRows)
private def box12112_29_gram889_right : Option (Grid 12) := box12112_29_gram889_rightRows.map Grid.ofRows
private theorem box12112_29_gram889_right_eq : splitChild? row12112Orientation.signs box12112_29_gram889_run0 0 0 3 6 (80115272322727) true = box12112_29_gram889_right := by decide +kernel

private def box12112_29_gram890_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram889_left.bind (run row12112Orientation.signs 11 0xb263b372b263b372728575637263a194768391626132))).map Grid.toRows)
private def box12112_29_gram890_run0 : Option (Grid 12) := box12112_29_gram890_run0Rows.map Grid.ofRows
private theorem box12112_29_gram890_run0_eq : (box12112_29_gram889_left.bind (run row12112Orientation.signs 11 0xb263b372b263b372728575637263a194768391626132)) = box12112_29_gram890_run0 := by decide +kernel

private theorem box12112_29_gram890_run : box12112_29_gram889_left.bind (run row12112Orientation.signs 11 0xb263b372b263b372728575637263a194768391626132) = box12112_29_gram890_run0 :=
  box12112_29_gram890_run0_eq

private def box12112_29_gram890_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram890_run0 0 0 2 8 (-130578416770590) false).map Grid.toRows)
private def box12112_29_gram890_left : Option (Grid 12) := box12112_29_gram890_leftRows.map Grid.ofRows
private theorem box12112_29_gram890_left_eq : splitChild? row12112Orientation.signs box12112_29_gram890_run0 0 0 2 8 (-130578416770590) false = box12112_29_gram890_left := by decide +kernel

private def box12112_29_gram890_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram890_run0 0 0 2 8 (-130578416770590) true).map Grid.toRows)
private def box12112_29_gram890_right : Option (Grid 12) := box12112_29_gram890_rightRows.map Grid.ofRows
private theorem box12112_29_gram890_right_eq : splitChild? row12112Orientation.signs box12112_29_gram890_run0 0 0 2 8 (-130578416770590) true = box12112_29_gram890_right := by decide +kernel

private def box12112_29_gram891_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram890_left.bind (run row12112Orientation.signs 3 0xb37272857283))).map Grid.toRows)
private def box12112_29_gram891_run0 : Option (Grid 12) := box12112_29_gram891_run0Rows.map Grid.ofRows
private theorem box12112_29_gram891_run0_eq : (box12112_29_gram890_left.bind (run row12112Orientation.signs 3 0xb37272857283)) = box12112_29_gram891_run0 := by decide +kernel

private theorem box12112_29_gram891_run : box12112_29_gram890_left.bind (run row12112Orientation.signs 3 0xb37272857283) = box12112_29_gram891_run0 :=
  box12112_29_gram891_run0_eq

private def box12112_29_gram891_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram891_run0 0 0 2 3 (59572595283871) false).map Grid.toRows)
private def box12112_29_gram891_left : Option (Grid 12) := box12112_29_gram891_leftRows.map Grid.ofRows
private theorem box12112_29_gram891_left_eq : splitChild? row12112Orientation.signs box12112_29_gram891_run0 0 0 2 3 (59572595283871) false = box12112_29_gram891_left := by decide +kernel

private def box12112_29_gram891_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram891_run0 0 0 2 3 (59572595283871) true).map Grid.toRows)
private def box12112_29_gram891_right : Option (Grid 12) := box12112_29_gram891_rightRows.map Grid.ofRows
private theorem box12112_29_gram891_right_eq : splitChild? row12112Orientation.signs box12112_29_gram891_run0 0 0 2 3 (59572595283871) true = box12112_29_gram891_right := by decide +kernel

private def box12112_29_gram892_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram891_left.bind (run row12112Orientation.signs 13 0x51baa152a2b1b1a5a194b563b26391626532b132613251322130))).map Grid.toRows)
private def box12112_29_gram892_run0 : Option (Grid 12) := box12112_29_gram892_run0Rows.map Grid.ofRows
private theorem box12112_29_gram892_run0_eq : (box12112_29_gram891_left.bind (run row12112Orientation.signs 13 0x51baa152a2b1b1a5a194b563b26391626532b132613251322130)) = box12112_29_gram892_run0 := by decide +kernel

private theorem box12112_29_gram892_run : box12112_29_gram891_left.bind (run row12112Orientation.signs 13 0x51baa152a2b1b1a5a194b563b26391626532b132613251322130) = box12112_29_gram892_run0 :=
  box12112_29_gram892_run0_eq

def box12112_29_gram892 : Tree 12 := .close 13 0x51baa152a2b1b1a5a194b563b26391626532b132613251322130
private theorem box12112_29_gram892_checked : box12112_29_gram892.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram891_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram892_run (by decide +kernel)

private def box12112_29_gram893_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram891_right.bind (run row12112Orientation.signs 21 0x51bab1a4a152b432a2b143914210b1a5a194b563b2634253b362936291626532b1326132513292712130))).map Grid.toRows)
private def box12112_29_gram893_run0 : Option (Grid 12) := box12112_29_gram893_run0Rows.map Grid.ofRows
private theorem box12112_29_gram893_run0_eq : (box12112_29_gram891_right.bind (run row12112Orientation.signs 21 0x51bab1a4a152b432a2b143914210b1a5a194b563b2634253b362936291626532b1326132513292712130)) = box12112_29_gram893_run0 := by decide +kernel

private theorem box12112_29_gram893_run : box12112_29_gram891_right.bind (run row12112Orientation.signs 21 0x51bab1a4a152b432a2b143914210b1a5a194b563b2634253b362936291626532b1326132513292712130) = box12112_29_gram893_run0 :=
  box12112_29_gram893_run0_eq

def box12112_29_gram893 : Tree 12 := .close 21 0x51bab1a4a152b432a2b143914210b1a5a194b563b2634253b362936291626532b1326132513292712130
private theorem box12112_29_gram893_checked : box12112_29_gram893.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram891_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram893_run (by decide +kernel)

def box12112_29_gram891 : Tree 12 := .split 3 0xb37272857283 2 3 (59572595283871) box12112_29_gram892 box12112_29_gram893
private theorem box12112_29_gram891_checked : box12112_29_gram891.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram890_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram891_run box12112_29_gram891_left_eq box12112_29_gram891_right_eq box12112_29_gram892_checked box12112_29_gram893_checked

private def box12112_29_gram894_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram890_right.bind (run row12112Orientation.signs 32 0xb1a4a154b4a2a1525432b13242b14251532151baa2b8a8b5b873b563b26343b2b372b362a152b832b1324251a2b854969586a8b5b873b563b263b372b362b83286328673b263b37276326532513242857283b2635382b372b362))).map Grid.toRows)
private def box12112_29_gram894_run0 : Option (Grid 12) := box12112_29_gram894_run0Rows.map Grid.ofRows
private theorem box12112_29_gram894_run0_eq : (box12112_29_gram890_right.bind (run row12112Orientation.signs 32 0xb1a4a154b4a2a1525432b13242b14251532151baa2b8a8b5b873b563b26343b2b372b362a152b832b1324251a2b854969586a8b5b873b563b263b372b362b83286328673b263b37276326532513242857283b2635382b372b362)) = box12112_29_gram894_run0 := by decide +kernel

private def box12112_29_gram894_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram894_run0.bind (run row12112Orientation.signs 13 0xb1a4a154b4a2a1525432b13242b14251532151baa2b8a8b5b873))).map Grid.toRows)
private def box12112_29_gram894_run32 : Option (Grid 12) := box12112_29_gram894_run32Rows.map Grid.ofRows
private theorem box12112_29_gram894_run32_eq : (box12112_29_gram894_run0.bind (run row12112Orientation.signs 13 0xb1a4a154b4a2a1525432b13242b14251532151baa2b8a8b5b873)) = box12112_29_gram894_run32 := by decide +kernel

private theorem box12112_29_gram894_run : box12112_29_gram890_right.bind (run row12112Orientation.signs 45 0xb1a4a154b4a2a1525432b13242b14251532151baa2b8a8b5b873b563b26343b2b372b362a152b832b1324251a2b854969586a8b5b873b563b263b372b362b83286328673b263b37276326532513242857283b2635382b372b362) = box12112_29_gram894_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0xb1a4a154b4a2a1525432b13242b14251532151baa2b8a8b5b873b563b26343b2b372b362a152b832b1324251a2b854969586a8b5b873b563b263b372b362b83286328673b263b37276326532513242857283b2635382b372b362 box12112_29_gram894_run0_eq (box12112_29_gram894_run32_eq)

def box12112_29_gram894 : Tree 12 := .close 45 0xb1a4a154b4a2a1525432b13242b14251532151baa2b8a8b5b873b563b26343b2b372b362a152b832b1324251a2b854969586a8b5b873b563b263b372b362b83286328673b263b37276326532513242857283b2635382b372b362
private theorem box12112_29_gram894_checked : box12112_29_gram894.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram890_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram894_run (by decide +kernel)

def box12112_29_gram890 : Tree 12 := .split 11 0xb263b372b263b372728575637263a194768391626132 2 8 (-130578416770590) box12112_29_gram891 box12112_29_gram894
private theorem box12112_29_gram890_checked : box12112_29_gram890.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram889_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram890_run box12112_29_gram890_left_eq box12112_29_gram890_right_eq box12112_29_gram891_checked box12112_29_gram894_checked

private def box12112_29_gram895_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram889_right.bind (run row12112Orientation.signs 32 0xb1a4a152b432b1324321421042a54391a2b893b6a8b5b873b563b263b372b36293629271b98072b3b873b263b372b362713272b3b263b063b372b362b263b372b36272857563b2637263b3727285a19476837563b2637263b372b3629162b0629062653261326032))).map Grid.toRows)
private def box12112_29_gram895_run0 : Option (Grid 12) := box12112_29_gram895_run0Rows.map Grid.ofRows
private theorem box12112_29_gram895_run0_eq : (box12112_29_gram889_right.bind (run row12112Orientation.signs 32 0xb1a4a152b432b1324321421042a54391a2b893b6a8b5b873b563b263b372b36293629271b98072b3b873b263b372b362713272b3b263b063b372b362b263b372b36272857563b2637263b3727285a19476837563b2637263b372b3629162b0629062653261326032)) = box12112_29_gram895_run0 := by decide +kernel

private def box12112_29_gram895_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram895_run0.bind (run row12112Orientation.signs 20 0xb1a4a152b432b1324321421042a54391a2b893b6a8b5b873b563b263b372b36293629271b98072b3))).map Grid.toRows)
private def box12112_29_gram895_run32 : Option (Grid 12) := box12112_29_gram895_run32Rows.map Grid.ofRows
private theorem box12112_29_gram895_run32_eq : (box12112_29_gram895_run0.bind (run row12112Orientation.signs 20 0xb1a4a152b432b1324321421042a54391a2b893b6a8b5b873b563b263b372b36293629271b98072b3)) = box12112_29_gram895_run32 := by decide +kernel

private theorem box12112_29_gram895_run : box12112_29_gram889_right.bind (run row12112Orientation.signs 52 0xb1a4a152b432b1324321421042a54391a2b893b6a8b5b873b563b263b372b36293629271b98072b3b873b263b372b362713272b3b263b063b372b362b263b372b36272857563b2637263b3727285a19476837563b2637263b372b3629162b0629062653261326032) = box12112_29_gram895_run32 :=
  run_from_eq row12112Orientation.signs 32 20 0xb1a4a152b432b1324321421042a54391a2b893b6a8b5b873b563b263b372b36293629271b98072b3b873b263b372b362713272b3b263b063b372b362b263b372b36272857563b2637263b3727285a19476837563b2637263b372b3629162b0629062653261326032 box12112_29_gram895_run0_eq (box12112_29_gram895_run32_eq)

def box12112_29_gram895 : Tree 12 := .close 52 0xb1a4a152b432b1324321421042a54391a2b893b6a8b5b873b563b263b372b36293629271b98072b3b873b263b372b362713272b3b263b063b372b362b263b372b36272857563b2637263b3727285a19476837563b2637263b372b3629162b0629062653261326032
private theorem box12112_29_gram895_checked : box12112_29_gram895.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram889_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram895_run (by decide +kernel)

def box12112_29_gram889 : Tree 12 := .split 18 0xb263b3729271b263b37291629271b16072857563b2637263b06365326132513260322130 3 6 (80115272322727) box12112_29_gram890 box12112_29_gram895
private theorem box12112_29_gram889_checked : box12112_29_gram889.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram888_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram889_run box12112_29_gram889_left_eq box12112_29_gram889_right_eq box12112_29_gram890_checked box12112_29_gram895_checked

private def box12112_29_gram896_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram888_right.bind (run row12112Orientation.signs 11 0x9271752172857521b1607283b0634253513260322130))).map Grid.toRows)
private def box12112_29_gram896_run0 : Option (Grid 12) := box12112_29_gram896_run0Rows.map Grid.ofRows
private theorem box12112_29_gram896_run0_eq : (box12112_29_gram888_right.bind (run row12112Orientation.signs 11 0x9271752172857521b1607283b0634253513260322130)) = box12112_29_gram896_run0 := by decide +kernel

private theorem box12112_29_gram896_run : box12112_29_gram888_right.bind (run row12112Orientation.signs 11 0x9271752172857521b1607283b0634253513260322130) = box12112_29_gram896_run0 :=
  box12112_29_gram896_run0_eq

private def box12112_29_gram896_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram896_run0 0 0 3 6 (80115272322727) false).map Grid.toRows)
private def box12112_29_gram896_left : Option (Grid 12) := box12112_29_gram896_leftRows.map Grid.ofRows
private theorem box12112_29_gram896_left_eq : splitChild? row12112Orientation.signs box12112_29_gram896_run0 0 0 3 6 (80115272322727) false = box12112_29_gram896_left := by decide +kernel

private def box12112_29_gram896_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram896_run0 0 0 3 6 (80115272322727) true).map Grid.toRows)
private def box12112_29_gram896_right : Option (Grid 12) := box12112_29_gram896_rightRows.map Grid.ofRows
private theorem box12112_29_gram896_right_eq : splitChild? row12112Orientation.signs box12112_29_gram896_run0 0 0 3 6 (80115272322727) true = box12112_29_gram896_right := by decide +kernel

private def box12112_29_gram897_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram896_left.bind (run row12112Orientation.signs 2 0x91626132))).map Grid.toRows)
private def box12112_29_gram897_run0 : Option (Grid 12) := box12112_29_gram897_run0Rows.map Grid.ofRows
private theorem box12112_29_gram897_run0_eq : (box12112_29_gram896_left.bind (run row12112Orientation.signs 2 0x91626132)) = box12112_29_gram897_run0 := by decide +kernel

private theorem box12112_29_gram897_run : box12112_29_gram896_left.bind (run row12112Orientation.signs 2 0x91626132) = box12112_29_gram897_run0 :=
  box12112_29_gram897_run0_eq

private def box12112_29_gram897_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram897_run0 0 0 2 8 (-130578416770590) false).map Grid.toRows)
private def box12112_29_gram897_left : Option (Grid 12) := box12112_29_gram897_leftRows.map Grid.ofRows
private theorem box12112_29_gram897_left_eq : splitChild? row12112Orientation.signs box12112_29_gram897_run0 0 0 2 8 (-130578416770590) false = box12112_29_gram897_left := by decide +kernel

private def box12112_29_gram897_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram897_run0 0 0 2 8 (-130578416770590) true).map Grid.toRows)
private def box12112_29_gram897_right : Option (Grid 12) := box12112_29_gram897_rightRows.map Grid.ofRows
private theorem box12112_29_gram897_right_eq : splitChild? row12112Orientation.signs box12112_29_gram897_run0 0 0 2 8 (-130578416770590) true = box12112_29_gram897_right := by decide +kernel

private def box12112_29_gram898_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram897_left.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b372b263b37243914031b263b37293624391927172857283b26353829362))).map Grid.toRows)
private def box12112_29_gram898_run0 : Option (Grid 12) := box12112_29_gram898_run0Rows.map Grid.ofRows
private theorem box12112_29_gram898_run0_eq : (box12112_29_gram897_left.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b372b263b37243914031b263b37293624391927172857283b26353829362)) = box12112_29_gram898_run0 := by decide +kernel

private theorem box12112_29_gram898_run : box12112_29_gram897_left.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b372b263b37243914031b263b37293624391927172857283b26353829362) = box12112_29_gram898_run0 :=
  box12112_29_gram898_run0_eq

private def box12112_29_gram898_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram898_run0 0 0 2 3 (71670783531884) false).map Grid.toRows)
private def box12112_29_gram898_left : Option (Grid 12) := box12112_29_gram898_leftRows.map Grid.ofRows
private theorem box12112_29_gram898_left_eq : splitChild? row12112Orientation.signs box12112_29_gram898_run0 0 0 2 3 (71670783531884) false = box12112_29_gram898_left := by decide +kernel

private def box12112_29_gram898_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram898_run0 0 0 2 3 (71670783531884) true).map Grid.toRows)
private def box12112_29_gram898_right : Option (Grid 12) := box12112_29_gram898_rightRows.map Grid.ofRows
private theorem box12112_29_gram898_right_eq : splitChild? row12112Orientation.signs box12112_29_gram898_run0 0 0 2 3 (71670783531884) true = box12112_29_gram898_right := by decide +kernel

private def box12112_29_gram899_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram898_left.bind (run row12112Orientation.signs 32 0xb541b52154ba51bab1a4b563b372b172a152b4325132a2b143214210b1a5a1947183b563b263425353825182b372b17291628152653281327132613251322130))).map Grid.toRows)
private def box12112_29_gram899_run0 : Option (Grid 12) := box12112_29_gram899_run0Rows.map Grid.ofRows
private theorem box12112_29_gram899_run0_eq : (box12112_29_gram898_left.bind (run row12112Orientation.signs 32 0xb541b52154ba51bab1a4b563b372b172a152b4325132a2b143214210b1a5a1947183b563b263425353825182b372b17291628152653281327132613251322130)) = box12112_29_gram899_run0 := by decide +kernel

private theorem box12112_29_gram899_run : box12112_29_gram898_left.bind (run row12112Orientation.signs 32 0xb541b52154ba51bab1a4b563b372b172a152b4325132a2b143214210b1a5a1947183b563b263425353825182b372b17291628152653281327132613251322130) = box12112_29_gram899_run0 :=
  box12112_29_gram899_run0_eq

def box12112_29_gram899 : Tree 12 := .close 32 0xb541b52154ba51bab1a4b563b372b172a152b4325132a2b143214210b1a5a1947183b563b263425353825182b372b17291628152653281327132613251322130
private theorem box12112_29_gram899_checked : box12112_29_gram899.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram898_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram899_run (by decide +kernel)

private def box12112_29_gram900_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram898_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_29_gram900_run0 : Option (Grid 12) := box12112_29_gram900_run0Rows.map Grid.ofRows
private theorem box12112_29_gram900_run0_eq : (box12112_29_gram898_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_29_gram900_run0 := by decide +kernel

private theorem box12112_29_gram900_run : box12112_29_gram898_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_29_gram900_run0 :=
  box12112_29_gram900_run0_eq

def box12112_29_gram900 : Tree 12 := .close 1 0x8032
private theorem box12112_29_gram900_checked : box12112_29_gram900.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram898_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram900_run (by decide +kernel)

def box12112_29_gram898 : Tree 12 := .split 22 0xb263b372b263b372b263b372b263b372b263b37243914031b263b37293624391927172857283b26353829362 2 3 (71670783531884) box12112_29_gram899 box12112_29_gram900
private theorem box12112_29_gram898_checked : box12112_29_gram898.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram897_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram898_run box12112_29_gram898_left_eq box12112_29_gram898_right_eq box12112_29_gram899_checked box12112_29_gram900_checked

private def box12112_29_gram901_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram897_right.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b3724031b263b3724391b263936292717285718381528132))).map Grid.toRows)
private def box12112_29_gram901_run0 : Option (Grid 12) := box12112_29_gram901_run0Rows.map Grid.ofRows
private theorem box12112_29_gram901_run0_eq : (box12112_29_gram897_right.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b3724031b263b3724391b263936292717285718381528132)) = box12112_29_gram901_run0 := by decide +kernel

private theorem box12112_29_gram901_run : box12112_29_gram897_right.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b3724031b263b3724391b263936292717285718381528132) = box12112_29_gram901_run0 :=
  box12112_29_gram901_run0_eq

private def box12112_29_gram901_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram901_run0 0 0 2 3 (71670783531884) false).map Grid.toRows)
private def box12112_29_gram901_left : Option (Grid 12) := box12112_29_gram901_leftRows.map Grid.ofRows
private theorem box12112_29_gram901_left_eq : splitChild? row12112Orientation.signs box12112_29_gram901_run0 0 0 2 3 (71670783531884) false = box12112_29_gram901_left := by decide +kernel

private def box12112_29_gram901_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram901_run0 0 0 2 3 (71670783531884) true).map Grid.toRows)
private def box12112_29_gram901_right : Option (Grid 12) := box12112_29_gram901_rightRows.map Grid.ofRows
private theorem box12112_29_gram901_right_eq : splitChild? row12112Orientation.signs box12112_29_gram901_run0 0 0 2 3 (71670783531884) true = box12112_29_gram901_right := by decide +kernel

private def box12112_29_gram902_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram901_left.bind (run row12112Orientation.signs 27 0xb241b4214296b432b13264514251432154bab1a5b563b263b372b43243914210a1947283b263b3729362916265326132513292712130))).map Grid.toRows)
private def box12112_29_gram902_run0 : Option (Grid 12) := box12112_29_gram902_run0Rows.map Grid.ofRows
private theorem box12112_29_gram902_run0_eq : (box12112_29_gram901_left.bind (run row12112Orientation.signs 27 0xb241b4214296b432b13264514251432154bab1a5b563b263b372b43243914210a1947283b263b3729362916265326132513292712130)) = box12112_29_gram902_run0 := by decide +kernel

private theorem box12112_29_gram902_run : box12112_29_gram901_left.bind (run row12112Orientation.signs 27 0xb241b4214296b432b13264514251432154bab1a5b563b263b372b43243914210a1947283b263b3729362916265326132513292712130) = box12112_29_gram902_run0 :=
  box12112_29_gram902_run0_eq

def box12112_29_gram902 : Tree 12 := .close 27 0xb241b4214296b432b13264514251432154bab1a5b563b263b372b43243914210a1947283b263b3729362916265326132513292712130
private theorem box12112_29_gram902_checked : box12112_29_gram902.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram901_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram902_run (by decide +kernel)

private def box12112_29_gram903_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram901_right.bind (run row12112Orientation.signs 32 0x6194917474b242b164514251b421742174ba54ba42967483b2638453b372b172b4326451a721432154bab4324391a2514210a19472837183b563b2634253936291628152653281326132513292712130))).map Grid.toRows)
private def box12112_29_gram903_run0 : Option (Grid 12) := box12112_29_gram903_run0Rows.map Grid.ofRows
private theorem box12112_29_gram903_run0_eq : (box12112_29_gram901_right.bind (run row12112Orientation.signs 32 0x6194917474b242b164514251b421742174ba54ba42967483b2638453b372b172b4326451a721432154bab4324391a2514210a19472837183b563b2634253936291628152653281326132513292712130)) = box12112_29_gram903_run0 := by decide +kernel

private def box12112_29_gram903_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram903_run0.bind (run row12112Orientation.signs 8 0x6194917474b242b164514251b4217421))).map Grid.toRows)
private def box12112_29_gram903_run32 : Option (Grid 12) := box12112_29_gram903_run32Rows.map Grid.ofRows
private theorem box12112_29_gram903_run32_eq : (box12112_29_gram903_run0.bind (run row12112Orientation.signs 8 0x6194917474b242b164514251b4217421)) = box12112_29_gram903_run32 := by decide +kernel

private theorem box12112_29_gram903_run : box12112_29_gram901_right.bind (run row12112Orientation.signs 40 0x6194917474b242b164514251b421742174ba54ba42967483b2638453b372b172b4326451a721432154bab4324391a2514210a19472837183b563b2634253936291628152653281326132513292712130) = box12112_29_gram903_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0x6194917474b242b164514251b421742174ba54ba42967483b2638453b372b172b4326451a721432154bab4324391a2514210a19472837183b563b2634253936291628152653281326132513292712130 box12112_29_gram903_run0_eq (box12112_29_gram903_run32_eq)

def box12112_29_gram903 : Tree 12 := .close 40 0x6194917474b242b164514251b421742174ba54ba42967483b2638453b372b172b4326451a721432154bab4324391a2514210a19472837183b563b2634253936291628152653281326132513292712130
private theorem box12112_29_gram903_checked : box12112_29_gram903.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram901_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram903_run (by decide +kernel)

def box12112_29_gram901 : Tree 12 := .split 19 0xb263b372b263b372b263b372b263b3724031b263b3724391b263936292717285718381528132 2 3 (71670783531884) box12112_29_gram902 box12112_29_gram903
private theorem box12112_29_gram901_checked : box12112_29_gram901.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram897_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram901_run box12112_29_gram901_left_eq box12112_29_gram901_right_eq box12112_29_gram902_checked box12112_29_gram903_checked

def box12112_29_gram897 : Tree 12 := .split 2 0x91626132 2 8 (-130578416770590) box12112_29_gram898 box12112_29_gram901
private theorem box12112_29_gram897_checked : box12112_29_gram897.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram896_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram897_run box12112_29_gram897_left_eq box12112_29_gram897_right_eq box12112_29_gram898_checked box12112_29_gram901_checked

private def box12112_29_gram904_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram896_right.bind (run row12112Orientation.signs 5 0x72637683816391626132))).map Grid.toRows)
private def box12112_29_gram904_run0 : Option (Grid 12) := box12112_29_gram904_run0Rows.map Grid.ofRows
private theorem box12112_29_gram904_run0_eq : (box12112_29_gram896_right.bind (run row12112Orientation.signs 5 0x72637683816391626132)) = box12112_29_gram904_run0 := by decide +kernel

private theorem box12112_29_gram904_run : box12112_29_gram896_right.bind (run row12112Orientation.signs 5 0x72637683816391626132) = box12112_29_gram904_run0 :=
  box12112_29_gram904_run0_eq

private def box12112_29_gram904_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram904_run0 0 0 2 8 (-130578416770590) false).map Grid.toRows)
private def box12112_29_gram904_left : Option (Grid 12) := box12112_29_gram904_leftRows.map Grid.ofRows
private theorem box12112_29_gram904_left_eq : splitChild? row12112Orientation.signs box12112_29_gram904_run0 0 0 2 8 (-130578416770590) false = box12112_29_gram904_left := by decide +kernel

private def box12112_29_gram904_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram904_run0 0 0 2 8 (-130578416770590) true).map Grid.toRows)
private def box12112_29_gram904_right : Option (Grid 12) := box12112_29_gram904_rightRows.map Grid.ofRows
private theorem box12112_29_gram904_right_eq : splitChild? row12112Orientation.signs box12112_29_gram904_run0 0 0 2 8 (-130578416770590) true = box12112_29_gram904_right := by decide +kernel

private def box12112_29_gram905_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram904_left.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b3724210b263b3724391728572837563b263425353829362))).map Grid.toRows)
private def box12112_29_gram905_run0 : Option (Grid 12) := box12112_29_gram905_run0Rows.map Grid.ofRows
private theorem box12112_29_gram905_run0_eq : (box12112_29_gram904_left.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b3724210b263b3724391728572837563b263425353829362)) = box12112_29_gram905_run0 := by decide +kernel

private theorem box12112_29_gram905_run : box12112_29_gram904_left.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b3724210b263b3724391728572837563b263425353829362) = box12112_29_gram905_run0 :=
  box12112_29_gram905_run0_eq

private def box12112_29_gram905_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram905_run0 0 0 2 3 (71670783531884) false).map Grid.toRows)
private def box12112_29_gram905_left : Option (Grid 12) := box12112_29_gram905_leftRows.map Grid.ofRows
private theorem box12112_29_gram905_left_eq : splitChild? row12112Orientation.signs box12112_29_gram905_run0 0 0 2 3 (71670783531884) false = box12112_29_gram905_left := by decide +kernel

private def box12112_29_gram905_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram905_run0 0 0 2 3 (71670783531884) true).map Grid.toRows)
private def box12112_29_gram905_right : Option (Grid 12) := box12112_29_gram905_rightRows.map Grid.ofRows
private theorem box12112_29_gram905_right_eq : splitChild? row12112Orientation.signs box12112_29_gram905_run0 0 0 2 3 (71670783531884) true = box12112_29_gram905_right := by decide +kernel

private def box12112_29_gram906_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram905_left.bind (run row12112Orientation.signs 32 0xb1a4a194a9549582b172a152b4325132a2b192714351421054bab1a5a1947183b563b263425353825182b372b172b362916281526532b4328132713261325132403143212130))).map Grid.toRows)
private def box12112_29_gram906_run0 : Option (Grid 12) := box12112_29_gram906_run0Rows.map Grid.ofRows
private theorem box12112_29_gram906_run0_eq : (box12112_29_gram905_left.bind (run row12112Orientation.signs 32 0xb1a4a194a9549582b172a152b4325132a2b192714351421054bab1a5a1947183b563b263425353825182b372b172b362916281526532b4328132713261325132403143212130)) = box12112_29_gram906_run0 := by decide +kernel

private def box12112_29_gram906_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram906_run0.bind (run row12112Orientation.signs 3 0xb1a4a194a954))).map Grid.toRows)
private def box12112_29_gram906_run32 : Option (Grid 12) := box12112_29_gram906_run32Rows.map Grid.ofRows
private theorem box12112_29_gram906_run32_eq : (box12112_29_gram906_run0.bind (run row12112Orientation.signs 3 0xb1a4a194a954)) = box12112_29_gram906_run32 := by decide +kernel

private theorem box12112_29_gram906_run : box12112_29_gram905_left.bind (run row12112Orientation.signs 35 0xb1a4a194a9549582b172a152b4325132a2b192714351421054bab1a5a1947183b563b263425353825182b372b172b362916281526532b4328132713261325132403143212130) = box12112_29_gram906_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0xb1a4a194a9549582b172a152b4325132a2b192714351421054bab1a5a1947183b563b263425353825182b372b172b362916281526532b4328132713261325132403143212130 box12112_29_gram906_run0_eq (box12112_29_gram906_run32_eq)

def box12112_29_gram906 : Tree 12 := .close 35 0xb1a4a194a9549582b172a152b4325132a2b192714351421054bab1a5a1947183b563b263425353825182b372b172b362916281526532b4328132713261325132403143212130
private theorem box12112_29_gram906_checked : box12112_29_gram906.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram905_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram906_run (by decide +kernel)

private def box12112_29_gram907_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram905_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_29_gram907_run0 : Option (Grid 12) := box12112_29_gram907_run0Rows.map Grid.ofRows
private theorem box12112_29_gram907_run0_eq : (box12112_29_gram905_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_29_gram907_run0 := by decide +kernel

private theorem box12112_29_gram907_run : box12112_29_gram905_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_29_gram907_run0 :=
  box12112_29_gram907_run0_eq

def box12112_29_gram907 : Tree 12 := .close 1 0x8032
private theorem box12112_29_gram907_checked : box12112_29_gram907.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram905_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram907_run (by decide +kernel)

def box12112_29_gram905 : Tree 12 := .split 17 0xb263b372b263b372b263b3724210b263b3724391728572837563b263425353829362 2 3 (71670783531884) box12112_29_gram906 box12112_29_gram907
private theorem box12112_29_gram905_checked : box12112_29_gram905.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram904_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram905_run box12112_29_gram905_left_eq box12112_29_gram905_right_eq box12112_29_gram906_checked box12112_29_gram907_checked

private def box12112_29_gram908_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram904_right.bind (run row12112Orientation.signs 13 0xb3724210b263b372b263b37243919362927172857183b2638152))).map Grid.toRows)
private def box12112_29_gram908_run0 : Option (Grid 12) := box12112_29_gram908_run0Rows.map Grid.ofRows
private theorem box12112_29_gram908_run0_eq : (box12112_29_gram904_right.bind (run row12112Orientation.signs 13 0xb3724210b263b372b263b37243919362927172857183b2638152)) = box12112_29_gram908_run0 := by decide +kernel

private theorem box12112_29_gram908_run : box12112_29_gram904_right.bind (run row12112Orientation.signs 13 0xb3724210b263b372b263b37243919362927172857183b2638152) = box12112_29_gram908_run0 :=
  box12112_29_gram908_run0_eq

private def box12112_29_gram908_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram908_run0 0 0 2 3 (71670783531884) false).map Grid.toRows)
private def box12112_29_gram908_left : Option (Grid 12) := box12112_29_gram908_leftRows.map Grid.ofRows
private theorem box12112_29_gram908_left_eq : splitChild? row12112Orientation.signs box12112_29_gram908_run0 0 0 2 3 (71670783531884) false = box12112_29_gram908_left := by decide +kernel

private def box12112_29_gram908_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram908_run0 0 0 2 3 (71670783531884) true).map Grid.toRows)
private def box12112_29_gram908_right : Option (Grid 12) := box12112_29_gram908_rightRows.map Grid.ofRows
private theorem box12112_29_gram908_right_eq : splitChild? row12112Orientation.signs box12112_29_gram908_run0 0 0 2 3 (71670783531884) true = box12112_29_gram908_right := by decide +kernel

private def box12112_29_gram909_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram908_left.bind (run row12112Orientation.signs 19 0xb241b4214296b432b1329271645154bab563b2637263b3726532b43271326132513243212130))).map Grid.toRows)
private def box12112_29_gram909_run0 : Option (Grid 12) := box12112_29_gram909_run0Rows.map Grid.ofRows
private theorem box12112_29_gram909_run0_eq : (box12112_29_gram908_left.bind (run row12112Orientation.signs 19 0xb241b4214296b432b1329271645154bab563b2637263b3726532b43271326132513243212130)) = box12112_29_gram909_run0 := by decide +kernel

private theorem box12112_29_gram909_run : box12112_29_gram908_left.bind (run row12112Orientation.signs 19 0xb241b4214296b432b1329271645154bab563b2637263b3726532b43271326132513243212130) = box12112_29_gram909_run0 :=
  box12112_29_gram909_run0_eq

def box12112_29_gram909 : Tree 12 := .close 19 0xb241b4214296b432b1329271645154bab563b2637263b3726532b43271326132513243212130
private theorem box12112_29_gram909_checked : box12112_29_gram909.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram908_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram909_run (by decide +kernel)

private def box12112_29_gram910_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram908_right.bind (run row12112Orientation.signs 20 0xb241b4214296b172b4326451425154ba72837183b563b263b3626532b43281326132513243212130))).map Grid.toRows)
private def box12112_29_gram910_run0 : Option (Grid 12) := box12112_29_gram910_run0Rows.map Grid.ofRows
private theorem box12112_29_gram910_run0_eq : (box12112_29_gram908_right.bind (run row12112Orientation.signs 20 0xb241b4214296b172b4326451425154ba72837183b563b263b3626532b43281326132513243212130)) = box12112_29_gram910_run0 := by decide +kernel

private theorem box12112_29_gram910_run : box12112_29_gram908_right.bind (run row12112Orientation.signs 20 0xb241b4214296b172b4326451425154ba72837183b563b263b3626532b43281326132513243212130) = box12112_29_gram910_run0 :=
  box12112_29_gram910_run0_eq

def box12112_29_gram910 : Tree 12 := .close 20 0xb241b4214296b172b4326451425154ba72837183b563b263b3626532b43281326132513243212130
private theorem box12112_29_gram910_checked : box12112_29_gram910.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram908_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram910_run (by decide +kernel)

def box12112_29_gram908 : Tree 12 := .split 13 0xb3724210b263b372b263b37243919362927172857183b2638152 2 3 (71670783531884) box12112_29_gram909 box12112_29_gram910
private theorem box12112_29_gram908_checked : box12112_29_gram908.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram904_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram908_run box12112_29_gram908_left_eq box12112_29_gram908_right_eq box12112_29_gram909_checked box12112_29_gram910_checked

def box12112_29_gram904 : Tree 12 := .split 5 0x72637683816391626132 2 8 (-130578416770590) box12112_29_gram905 box12112_29_gram908
private theorem box12112_29_gram904_checked : box12112_29_gram904.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram896_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram904_run box12112_29_gram904_left_eq box12112_29_gram904_right_eq box12112_29_gram905_checked box12112_29_gram908_checked

def box12112_29_gram896 : Tree 12 := .split 11 0x9271752172857521b1607283b0634253513260322130 3 6 (80115272322727) box12112_29_gram897 box12112_29_gram904
private theorem box12112_29_gram896_checked : box12112_29_gram896.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram888_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram896_run box12112_29_gram896_left_eq box12112_29_gram896_right_eq box12112_29_gram897_checked box12112_29_gram904_checked

def box12112_29_gram888 : Tree 12 := .split 0 0x0 2 3 (65621689407878) box12112_29_gram889 box12112_29_gram896
private theorem box12112_29_gram888_checked : box12112_29_gram888.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram876_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram888_run box12112_29_gram888_left_eq box12112_29_gram888_right_eq box12112_29_gram889_checked box12112_29_gram896_checked

def box12112_29_gram876 : Tree 12 := .split 4 0x7683516265326132 2 8 (-141828560338007) box12112_29_gram877 box12112_29_gram888
theorem box12112_29_gram876_checked : box12112_29_gram876.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram875_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram876_run box12112_29_gram876_left_eq box12112_29_gram876_right_eq box12112_29_gram877_checked box12112_29_gram888_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
