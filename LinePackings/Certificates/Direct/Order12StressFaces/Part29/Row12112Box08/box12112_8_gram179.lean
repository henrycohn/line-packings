module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box08.Bounds

/-! # Gram checks for row 12112 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_8_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram149_right.bind (run row12112Orientation.signs 8 0x51329271512072835063653260322130))).map Grid.toRows)
private def box12112_8_gram179_run0 : Option (Grid 12) := box12112_8_gram179_run0Rows.map Grid.ofRows
private theorem box12112_8_gram179_run0_eq : (box12112_8_gram149_right.bind (run row12112Orientation.signs 8 0x51329271512072835063653260322130)) = box12112_8_gram179_run0 := by decide +kernel

private theorem box12112_8_gram179_run : box12112_8_gram149_right.bind (run row12112Orientation.signs 8 0x51329271512072835063653260322130) = box12112_8_gram179_run0 :=
  box12112_8_gram179_run0_eq

private def box12112_8_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram179_run0 0 0 3 6 (-11435552781389) false).map Grid.toRows)
private def box12112_8_gram179_left : Option (Grid 12) := box12112_8_gram179_leftRows.map Grid.ofRows
private theorem box12112_8_gram179_left_eq : splitChild? row12112Orientation.signs box12112_8_gram179_run0 0 0 3 6 (-11435552781389) false = box12112_8_gram179_left := by decide +kernel

private def box12112_8_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram179_run0 0 0 3 6 (-11435552781389) true).map Grid.toRows)
private def box12112_8_gram179_right : Option (Grid 12) := box12112_8_gram179_rightRows.map Grid.ofRows
private theorem box12112_8_gram179_right_eq : splitChild? row12112Orientation.signs box12112_8_gram179_run0 0 0 3 6 (-11435552781389) true = box12112_8_gram179_right := by decide +kernel

private def box12112_8_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram179_left.bind (run row12112Orientation.signs 2 0x72639362))).map Grid.toRows)
private def box12112_8_gram180_run0 : Option (Grid 12) := box12112_8_gram180_run0Rows.map Grid.ofRows
private theorem box12112_8_gram180_run0_eq : (box12112_8_gram179_left.bind (run row12112Orientation.signs 2 0x72639362)) = box12112_8_gram180_run0 := by decide +kernel

private theorem box12112_8_gram180_run : box12112_8_gram179_left.bind (run row12112Orientation.signs 2 0x72639362) = box12112_8_gram180_run0 :=
  box12112_8_gram180_run0_eq

private def box12112_8_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram180_run0 0 0 2 8 (-135120817922786) false).map Grid.toRows)
private def box12112_8_gram180_left : Option (Grid 12) := box12112_8_gram180_leftRows.map Grid.ofRows
private theorem box12112_8_gram180_left_eq : splitChild? row12112Orientation.signs box12112_8_gram180_run0 0 0 2 8 (-135120817922786) false = box12112_8_gram180_left := by decide +kernel

private def box12112_8_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram180_run0 0 0 2 8 (-135120817922786) true).map Grid.toRows)
private def box12112_8_gram180_right : Option (Grid 12) := box12112_8_gram180_rightRows.map Grid.ofRows
private theorem box12112_8_gram180_right_eq : splitChild? row12112Orientation.signs box12112_8_gram180_run0 0 0 2 8 (-135120817922786) true = box12112_8_gram180_right := by decide +kernel

private def box12112_8_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram180_left.bind (run row12112Orientation.signs 5 0x72857521728391838132))).map Grid.toRows)
private def box12112_8_gram181_run0 : Option (Grid 12) := box12112_8_gram181_run0Rows.map Grid.ofRows
private theorem box12112_8_gram181_run0_eq : (box12112_8_gram180_left.bind (run row12112Orientation.signs 5 0x72857521728391838132)) = box12112_8_gram181_run0 := by decide +kernel

private theorem box12112_8_gram181_run : box12112_8_gram180_left.bind (run row12112Orientation.signs 5 0x72857521728391838132) = box12112_8_gram181_run0 :=
  box12112_8_gram181_run0_eq

private def box12112_8_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram181_run0 0 0 2 3 (62641964166400) false).map Grid.toRows)
private def box12112_8_gram181_left : Option (Grid 12) := box12112_8_gram181_leftRows.map Grid.ofRows
private theorem box12112_8_gram181_left_eq : splitChild? row12112Orientation.signs box12112_8_gram181_run0 0 0 2 3 (62641964166400) false = box12112_8_gram181_left := by decide +kernel

private def box12112_8_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram181_run0 0 0 2 3 (62641964166400) true).map Grid.toRows)
private def box12112_8_gram181_right : Option (Grid 12) := box12112_8_gram181_rightRows.map Grid.ofRows
private theorem box12112_8_gram181_right_eq : splitChild? row12112Orientation.signs box12112_8_gram181_run0 0 0 2 3 (62641964166400) true = box12112_8_gram181_right := by decide +kernel

private def box12112_8_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram181_left.bind (run row12112Orientation.signs 26 0x82969286863286908296928686929271907172857283918371839362906281528052863275328132513270326032503292712130))).map Grid.toRows)
private def box12112_8_gram182_run0 : Option (Grid 12) := box12112_8_gram182_run0Rows.map Grid.ofRows
private theorem box12112_8_gram182_run0_eq : (box12112_8_gram181_left.bind (run row12112Orientation.signs 26 0x82969286863286908296928686929271907172857283918371839362906281528052863275328132513270326032503292712130)) = box12112_8_gram182_run0 := by decide +kernel

private theorem box12112_8_gram182_run : box12112_8_gram181_left.bind (run row12112Orientation.signs 26 0x82969286863286908296928686929271907172857283918371839362906281528052863275328132513270326032503292712130) = box12112_8_gram182_run0 :=
  box12112_8_gram182_run0_eq

def box12112_8_gram182 : Tree 12 := .close 26 0x82969286863286908296928686929271907172857283918371839362906281528052863275328132513270326032503292712130
private theorem box12112_8_gram182_checked : box12112_8_gram182.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram181_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram182_run (by decide +kernel)

private def box12112_8_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram181_right.bind (run row12112Orientation.signs 8 0x92869285869295628632653292712130))).map Grid.toRows)
private def box12112_8_gram183_run0 : Option (Grid 12) := box12112_8_gram183_run0Rows.map Grid.ofRows
private theorem box12112_8_gram183_run0_eq : (box12112_8_gram181_right.bind (run row12112Orientation.signs 8 0x92869285869295628632653292712130)) = box12112_8_gram183_run0 := by decide +kernel

private theorem box12112_8_gram183_run : box12112_8_gram181_right.bind (run row12112Orientation.signs 8 0x92869285869295628632653292712130) = box12112_8_gram183_run0 :=
  box12112_8_gram183_run0_eq

def box12112_8_gram183 : Tree 12 := .close 8 0x92869285869295628632653292712130
private theorem box12112_8_gram183_checked : box12112_8_gram183.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram181_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram183_run (by decide +kernel)

def box12112_8_gram181 : Tree 12 := .split 5 0x72857521728391838132 2 3 (62641964166400) box12112_8_gram182 box12112_8_gram183
private theorem box12112_8_gram181_checked : box12112_8_gram181.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram180_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram181_run box12112_8_gram181_left_eq box12112_8_gram181_right_eq box12112_8_gram182_checked box12112_8_gram183_checked

private theorem box12112_8_gram184_run : box12112_8_gram180_right.bind (run row12112Orientation.signs 0 0x0) = box12112_8_gram180_right :=
  run_from_zero row12112Orientation.signs 0 box12112_8_gram180_right

private def box12112_8_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram180_right 0 0 2 3 (62641964166400) false).map Grid.toRows)
private def box12112_8_gram184_left : Option (Grid 12) := box12112_8_gram184_leftRows.map Grid.ofRows
private theorem box12112_8_gram184_left_eq : splitChild? row12112Orientation.signs box12112_8_gram180_right 0 0 2 3 (62641964166400) false = box12112_8_gram184_left := by decide +kernel

private def box12112_8_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram180_right 0 0 2 3 (62641964166400) true).map Grid.toRows)
private def box12112_8_gram184_right : Option (Grid 12) := box12112_8_gram184_rightRows.map Grid.ofRows
private theorem box12112_8_gram184_right_eq : splitChild? row12112Orientation.signs box12112_8_gram180_right 0 0 2 3 (62641964166400) true = box12112_8_gram184_right := by decide +kernel

private def box12112_8_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram184_left.bind (run row12112Orientation.signs 6 0x865265328132513292712130))).map Grid.toRows)
private def box12112_8_gram185_run0 : Option (Grid 12) := box12112_8_gram185_run0Rows.map Grid.ofRows
private theorem box12112_8_gram185_run0_eq : (box12112_8_gram184_left.bind (run row12112Orientation.signs 6 0x865265328132513292712130)) = box12112_8_gram185_run0 := by decide +kernel

private theorem box12112_8_gram185_run : box12112_8_gram184_left.bind (run row12112Orientation.signs 6 0x865265328132513292712130) = box12112_8_gram185_run0 :=
  box12112_8_gram185_run0_eq

private def box12112_8_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram185_run0 0 0 3 6 (-23484769309228) false).map Grid.toRows)
private def box12112_8_gram185_left : Option (Grid 12) := box12112_8_gram185_leftRows.map Grid.ofRows
private theorem box12112_8_gram185_left_eq : splitChild? row12112Orientation.signs box12112_8_gram185_run0 0 0 3 6 (-23484769309228) false = box12112_8_gram185_left := by decide +kernel

private def box12112_8_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram185_run0 0 0 3 6 (-23484769309228) true).map Grid.toRows)
private def box12112_8_gram185_right : Option (Grid 12) := box12112_8_gram185_rightRows.map Grid.ofRows
private theorem box12112_8_gram185_right_eq : splitChild? row12112Orientation.signs box12112_8_gram185_run0 0 0 3 6 (-23484769309228) true = box12112_8_gram185_right := by decide +kernel

private def box12112_8_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram185_left.bind (run row12112Orientation.signs 32 0xb2638063b372906286909286b2638063b3728690b2638063b37290629286b263b372b2638690b37676838063869081638063869090717132703272837263b16576839183936290628632653261326032))).map Grid.toRows)
private def box12112_8_gram186_run0 : Option (Grid 12) := box12112_8_gram186_run0Rows.map Grid.ofRows
private theorem box12112_8_gram186_run0_eq : (box12112_8_gram185_left.bind (run row12112Orientation.signs 32 0xb2638063b372906286909286b2638063b3728690b2638063b37290629286b263b372b2638690b37676838063869081638063869090717132703272837263b16576839183936290628632653261326032)) = box12112_8_gram186_run0 := by decide +kernel

private def box12112_8_gram186_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram186_run0.bind (run row12112Orientation.signs 8 0xb2638063b372906286909286b2638063))).map Grid.toRows)
private def box12112_8_gram186_run32 : Option (Grid 12) := box12112_8_gram186_run32Rows.map Grid.ofRows
private theorem box12112_8_gram186_run32_eq : (box12112_8_gram186_run0.bind (run row12112Orientation.signs 8 0xb2638063b372906286909286b2638063)) = box12112_8_gram186_run32 := by decide +kernel

private theorem box12112_8_gram186_run : box12112_8_gram185_left.bind (run row12112Orientation.signs 40 0xb2638063b372906286909286b2638063b3728690b2638063b37290629286b263b372b2638690b37676838063869081638063869090717132703272837263b16576839183936290628632653261326032) = box12112_8_gram186_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0xb2638063b372906286909286b2638063b3728690b2638063b37290629286b263b372b2638690b37676838063869081638063869090717132703272837263b16576839183936290628632653261326032 box12112_8_gram186_run0_eq (box12112_8_gram186_run32_eq)

private def box12112_8_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram186_run32 0 0 2 8 (-123399230123299) false).map Grid.toRows)
private def box12112_8_gram186_left : Option (Grid 12) := box12112_8_gram186_leftRows.map Grid.ofRows
private theorem box12112_8_gram186_left_eq : splitChild? row12112Orientation.signs box12112_8_gram186_run32 0 0 2 8 (-123399230123299) false = box12112_8_gram186_left := by decide +kernel

private def box12112_8_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram186_run32 0 0 2 8 (-123399230123299) true).map Grid.toRows)
private def box12112_8_gram186_right : Option (Grid 12) := box12112_8_gram186_rightRows.map Grid.ofRows
private theorem box12112_8_gram186_right_eq : splitChild? row12112Orientation.signs box12112_8_gram186_run32 0 0 2 8 (-123399230123299) true = box12112_8_gram186_right := by decide +kernel

private def box12112_8_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram186_left.bind (run row12112Orientation.signs 16 0x619861b7b1a5a19476839183b563658253825182b37293628632b13281328690))).map Grid.toRows)
private def box12112_8_gram187_run0 : Option (Grid 12) := box12112_8_gram187_run0Rows.map Grid.ofRows
private theorem box12112_8_gram187_run0_eq : (box12112_8_gram186_left.bind (run row12112Orientation.signs 16 0x619861b7b1a5a19476839183b563658253825182b37293628632b13281328690)) = box12112_8_gram187_run0 := by decide +kernel

private theorem box12112_8_gram187_run : box12112_8_gram186_left.bind (run row12112Orientation.signs 16 0x619861b7b1a5a19476839183b563658253825182b37293628632b13281328690) = box12112_8_gram187_run0 :=
  box12112_8_gram187_run0_eq

def box12112_8_gram187 : Tree 12 := .close 16 0x619861b7b1a5a19476839183b563658253825182b37293628632b13281328690
private theorem box12112_8_gram187_checked : box12112_8_gram187.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram186_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram187_run (by decide +kernel)

private def box12112_8_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram186_right.bind (run row12112Orientation.signs 11 0x21b7b1a5a1947283b563658253829182518286328132))).map Grid.toRows)
private def box12112_8_gram188_run0 : Option (Grid 12) := box12112_8_gram188_run0Rows.map Grid.ofRows
private theorem box12112_8_gram188_run0_eq : (box12112_8_gram186_right.bind (run row12112Orientation.signs 11 0x21b7b1a5a1947283b563658253829182518286328132)) = box12112_8_gram188_run0 := by decide +kernel

private theorem box12112_8_gram188_run : box12112_8_gram186_right.bind (run row12112Orientation.signs 11 0x21b7b1a5a1947283b563658253829182518286328132) = box12112_8_gram188_run0 :=
  box12112_8_gram188_run0_eq

def box12112_8_gram188 : Tree 12 := .close 11 0x21b7b1a5a1947283b563658253829182518286328132
private theorem box12112_8_gram188_checked : box12112_8_gram188.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram186_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram188_run (by decide +kernel)

def box12112_8_gram186 : Tree 12 := .split 40 0xb2638063b372906286909286b2638063b3728690b2638063b37290629286b263b372b2638690b37676838063869081638063869090717132703272837263b16576839183936290628632653261326032 2 8 (-123399230123299) box12112_8_gram187 box12112_8_gram188
private theorem box12112_8_gram186_checked : box12112_8_gram186.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram185_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram186_run box12112_8_gram186_left_eq box12112_8_gram186_right_eq box12112_8_gram187_checked box12112_8_gram188_checked

private def box12112_8_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram185_right.bind (run row12112Orientation.signs 30 0xb1a5b563b372b132b263b372b263b372b263b372b263b372b263b37676838632867381737632713272837263b165a194768391839362865265326132))).map Grid.toRows)
private def box12112_8_gram189_run0 : Option (Grid 12) := box12112_8_gram189_run0Rows.map Grid.ofRows
private theorem box12112_8_gram189_run0_eq : (box12112_8_gram185_right.bind (run row12112Orientation.signs 30 0xb1a5b563b372b132b263b372b263b372b263b372b263b372b263b37676838632867381737632713272837263b165a194768391839362865265326132)) = box12112_8_gram189_run0 := by decide +kernel

private theorem box12112_8_gram189_run : box12112_8_gram185_right.bind (run row12112Orientation.signs 30 0xb1a5b563b372b132b263b372b263b372b263b372b263b372b263b37676838632867381737632713272837263b165a194768391839362865265326132) = box12112_8_gram189_run0 :=
  box12112_8_gram189_run0_eq

private def box12112_8_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram189_run0 0 0 2 8 (-123399230123299) false).map Grid.toRows)
private def box12112_8_gram189_left : Option (Grid 12) := box12112_8_gram189_leftRows.map Grid.ofRows
private theorem box12112_8_gram189_left_eq : splitChild? row12112Orientation.signs box12112_8_gram189_run0 0 0 2 8 (-123399230123299) false = box12112_8_gram189_left := by decide +kernel

private def box12112_8_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram189_run0 0 0 2 8 (-123399230123299) true).map Grid.toRows)
private def box12112_8_gram189_right : Option (Grid 12) := box12112_8_gram189_rightRows.map Grid.ofRows
private theorem box12112_8_gram189_right_eq : splitChild? row12112Orientation.signs box12112_8_gram189_run0 0 0 2 8 (-123399230123299) true = box12112_8_gram189_right := by decide +kernel

private def box12112_8_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram189_left.bind (run row12112Orientation.signs 8 0xb1a5a1949183a152b1328132a2b1a251))).map Grid.toRows)
private def box12112_8_gram190_run0 : Option (Grid 12) := box12112_8_gram190_run0Rows.map Grid.ofRows
private theorem box12112_8_gram190_run0_eq : (box12112_8_gram189_left.bind (run row12112Orientation.signs 8 0xb1a5a1949183a152b1328132a2b1a251)) = box12112_8_gram190_run0 := by decide +kernel

private theorem box12112_8_gram190_run : box12112_8_gram189_left.bind (run row12112Orientation.signs 8 0xb1a5a1949183a152b1328132a2b1a251) = box12112_8_gram190_run0 :=
  box12112_8_gram190_run0_eq

def box12112_8_gram190 : Tree 12 := .close 8 0xb1a5a1949183a152b1328132a2b1a251
private theorem box12112_8_gram190_checked : box12112_8_gram190.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram189_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram190_run (by decide +kernel)

private def box12112_8_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram189_right.bind (run row12112Orientation.signs 10 0xb1a5a194b563658291825182a15286328132a2b1))).map Grid.toRows)
private def box12112_8_gram191_run0 : Option (Grid 12) := box12112_8_gram191_run0Rows.map Grid.ofRows
private theorem box12112_8_gram191_run0_eq : (box12112_8_gram189_right.bind (run row12112Orientation.signs 10 0xb1a5a194b563658291825182a15286328132a2b1)) = box12112_8_gram191_run0 := by decide +kernel

private theorem box12112_8_gram191_run : box12112_8_gram189_right.bind (run row12112Orientation.signs 10 0xb1a5a194b563658291825182a15286328132a2b1) = box12112_8_gram191_run0 :=
  box12112_8_gram191_run0_eq

def box12112_8_gram191 : Tree 12 := .close 10 0xb1a5a194b563658291825182a15286328132a2b1
private theorem box12112_8_gram191_checked : box12112_8_gram191.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram189_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram191_run (by decide +kernel)

def box12112_8_gram189 : Tree 12 := .split 30 0xb1a5b563b372b132b263b372b263b372b263b372b263b372b263b37676838632867381737632713272837263b165a194768391839362865265326132 2 8 (-123399230123299) box12112_8_gram190 box12112_8_gram191
private theorem box12112_8_gram189_checked : box12112_8_gram189.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram185_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram189_run box12112_8_gram189_left_eq box12112_8_gram189_right_eq box12112_8_gram190_checked box12112_8_gram191_checked

def box12112_8_gram185 : Tree 12 := .split 6 0x865265328132513292712130 3 6 (-23484769309228) box12112_8_gram186 box12112_8_gram189
private theorem box12112_8_gram185_checked : box12112_8_gram185.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram184_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram185_run box12112_8_gram185_left_eq box12112_8_gram185_right_eq box12112_8_gram186_checked box12112_8_gram189_checked

private def box12112_8_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram184_right.bind (run row12112Orientation.signs 16 0x9071703272858692927190317521768372839183936286328132513292712130))).map Grid.toRows)
private def box12112_8_gram192_run0 : Option (Grid 12) := box12112_8_gram192_run0Rows.map Grid.ofRows
private theorem box12112_8_gram192_run0_eq : (box12112_8_gram184_right.bind (run row12112Orientation.signs 16 0x9071703272858692927190317521768372839183936286328132513292712130)) = box12112_8_gram192_run0 := by decide +kernel

private theorem box12112_8_gram192_run : box12112_8_gram184_right.bind (run row12112Orientation.signs 16 0x9071703272858692927190317521768372839183936286328132513292712130) = box12112_8_gram192_run0 :=
  box12112_8_gram192_run0_eq

private def box12112_8_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram192_run0 0 0 3 6 (-23484769309228) false).map Grid.toRows)
private def box12112_8_gram192_left : Option (Grid 12) := box12112_8_gram192_leftRows.map Grid.ofRows
private theorem box12112_8_gram192_left_eq : splitChild? row12112Orientation.signs box12112_8_gram192_run0 0 0 3 6 (-23484769309228) false = box12112_8_gram192_left := by decide +kernel

private def box12112_8_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram192_run0 0 0 3 6 (-23484769309228) true).map Grid.toRows)
private def box12112_8_gram192_right : Option (Grid 12) := box12112_8_gram192_rightRows.map Grid.ofRows
private theorem box12112_8_gram192_right_eq : splitChild? row12112Orientation.signs box12112_8_gram192_run0 0 0 3 6 (-23484769309228) true = box12112_8_gram192_right := by decide +kernel

private def box12112_8_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram192_left.bind (run row12112Orientation.signs 9 0x986286528690659882969562863265326032))).map Grid.toRows)
private def box12112_8_gram193_run0 : Option (Grid 12) := box12112_8_gram193_run0Rows.map Grid.ofRows
private theorem box12112_8_gram193_run0_eq : (box12112_8_gram192_left.bind (run row12112Orientation.signs 9 0x986286528690659882969562863265326032)) = box12112_8_gram193_run0 := by decide +kernel

private theorem box12112_8_gram193_run : box12112_8_gram192_left.bind (run row12112Orientation.signs 9 0x986286528690659882969562863265326032) = box12112_8_gram193_run0 :=
  box12112_8_gram193_run0_eq

def box12112_8_gram193 : Tree 12 := .close 9 0x986286528690659882969562863265326032
private theorem box12112_8_gram193_checked : box12112_8_gram193.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram192_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram193_run (by decide +kernel)

private def box12112_8_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram192_right.bind (run row12112Orientation.signs 32 0x6184648381638491439186906198908691838163806393629052907186906198958692868163806370636582956290719031869076839183906370639362653261326032))).map Grid.toRows)
private def box12112_8_gram194_run0 : Option (Grid 12) := box12112_8_gram194_run0Rows.map Grid.ofRows
private theorem box12112_8_gram194_run0_eq : (box12112_8_gram192_right.bind (run row12112Orientation.signs 32 0x6184648381638491439186906198908691838163806393629052907186906198958692868163806370636582956290719031869076839183906370639362653261326032)) = box12112_8_gram194_run0 := by decide +kernel

private def box12112_8_gram194_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram194_run0.bind (run row12112Orientation.signs 2 0x61846483))).map Grid.toRows)
private def box12112_8_gram194_run32 : Option (Grid 12) := box12112_8_gram194_run32Rows.map Grid.ofRows
private theorem box12112_8_gram194_run32_eq : (box12112_8_gram194_run0.bind (run row12112Orientation.signs 2 0x61846483)) = box12112_8_gram194_run32 := by decide +kernel

private theorem box12112_8_gram194_run : box12112_8_gram192_right.bind (run row12112Orientation.signs 34 0x6184648381638491439186906198908691838163806393629052907186906198958692868163806370636582956290719031869076839183906370639362653261326032) = box12112_8_gram194_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0x6184648381638491439186906198908691838163806393629052907186906198958692868163806370636582956290719031869076839183906370639362653261326032 box12112_8_gram194_run0_eq (box12112_8_gram194_run32_eq)

def box12112_8_gram194 : Tree 12 := .close 34 0x6184648381638491439186906198908691838163806393629052907186906198958692868163806370636582956290719031869076839183906370639362653261326032
private theorem box12112_8_gram194_checked : box12112_8_gram194.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram192_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram194_run (by decide +kernel)

def box12112_8_gram192 : Tree 12 := .split 16 0x9071703272858692927190317521768372839183936286328132513292712130 3 6 (-23484769309228) box12112_8_gram193 box12112_8_gram194
private theorem box12112_8_gram192_checked : box12112_8_gram192.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram184_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram192_run box12112_8_gram192_left_eq box12112_8_gram192_right_eq box12112_8_gram193_checked box12112_8_gram194_checked

def box12112_8_gram184 : Tree 12 := .split 0 0x0 2 3 (62641964166400) box12112_8_gram185 box12112_8_gram192
private theorem box12112_8_gram184_checked : box12112_8_gram184.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram180_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram184_run box12112_8_gram184_left_eq box12112_8_gram184_right_eq box12112_8_gram185_checked box12112_8_gram192_checked

def box12112_8_gram180 : Tree 12 := .split 2 0x72639362 2 8 (-135120817922786) box12112_8_gram181 box12112_8_gram184
private theorem box12112_8_gram180_checked : box12112_8_gram180.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram179_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram180_run box12112_8_gram180_left_eq box12112_8_gram180_right_eq box12112_8_gram181_checked box12112_8_gram184_checked

private theorem box12112_8_gram195_run : box12112_8_gram179_right.bind (run row12112Orientation.signs 0 0x0) = box12112_8_gram179_right :=
  run_from_zero row12112Orientation.signs 0 box12112_8_gram179_right

private def box12112_8_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram179_right 0 0 2 8 (-135120817922786) false).map Grid.toRows)
private def box12112_8_gram195_left : Option (Grid 12) := box12112_8_gram195_leftRows.map Grid.ofRows
private theorem box12112_8_gram195_left_eq : splitChild? row12112Orientation.signs box12112_8_gram179_right 0 0 2 8 (-135120817922786) false = box12112_8_gram195_left := by decide +kernel

private def box12112_8_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram179_right 0 0 2 8 (-135120817922786) true).map Grid.toRows)
private def box12112_8_gram195_right : Option (Grid 12) := box12112_8_gram195_rightRows.map Grid.ofRows
private theorem box12112_8_gram195_right_eq : splitChild? row12112Orientation.signs box12112_8_gram179_right 0 0 2 8 (-135120817922786) true = box12112_8_gram195_right := by decide +kernel

private def box12112_8_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram195_left.bind (run row12112Orientation.signs 5 0x72857521728575217283))).map Grid.toRows)
private def box12112_8_gram196_run0 : Option (Grid 12) := box12112_8_gram196_run0Rows.map Grid.ofRows
private theorem box12112_8_gram196_run0_eq : (box12112_8_gram195_left.bind (run row12112Orientation.signs 5 0x72857521728575217283)) = box12112_8_gram196_run0 := by decide +kernel

private theorem box12112_8_gram196_run : box12112_8_gram195_left.bind (run row12112Orientation.signs 5 0x72857521728575217283) = box12112_8_gram196_run0 :=
  box12112_8_gram196_run0_eq

private def box12112_8_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram196_run0 0 0 2 3 (62641964166400) false).map Grid.toRows)
private def box12112_8_gram196_left : Option (Grid 12) := box12112_8_gram196_leftRows.map Grid.ofRows
private theorem box12112_8_gram196_left_eq : splitChild? row12112Orientation.signs box12112_8_gram196_run0 0 0 2 3 (62641964166400) false = box12112_8_gram196_left := by decide +kernel

private def box12112_8_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram196_run0 0 0 2 3 (62641964166400) true).map Grid.toRows)
private def box12112_8_gram196_right : Option (Grid 12) := box12112_8_gram196_rightRows.map Grid.ofRows
private theorem box12112_8_gram196_right_eq : splitChild? row12112Orientation.signs box12112_8_gram196_run0 0 0 2 3 (62641964166400) true = box12112_8_gram196_right := by decide +kernel

private def box12112_8_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram196_left.bind (run row12112Orientation.signs 32 0x864184906430819661946483816380634063849190714031432186904296619491839362906264809286849186909183936290629271907192867132703286909071403172857532713270324391728572839183936290628652815280528632753265328132613251326032503292712130))).map Grid.toRows)
private def box12112_8_gram197_run0 : Option (Grid 12) := box12112_8_gram197_run0Rows.map Grid.ofRows
private theorem box12112_8_gram197_run0_eq : (box12112_8_gram196_left.bind (run row12112Orientation.signs 32 0x864184906430819661946483816380634063849190714031432186904296619491839362906264809286849186909183936290629271907192867132703286909071403172857532713270324391728572839183936290628652815280528632753265328132613251326032503292712130)) = box12112_8_gram197_run0 := by decide +kernel

private def box12112_8_gram197_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram197_run0.bind (run row12112Orientation.signs 25 0x8641849064308196619464838163806340638491907140314321869042966194918393629062648092868491869091839362))).map Grid.toRows)
private def box12112_8_gram197_run32 : Option (Grid 12) := box12112_8_gram197_run32Rows.map Grid.ofRows
private theorem box12112_8_gram197_run32_eq : (box12112_8_gram197_run0.bind (run row12112Orientation.signs 25 0x8641849064308196619464838163806340638491907140314321869042966194918393629062648092868491869091839362)) = box12112_8_gram197_run32 := by decide +kernel

private theorem box12112_8_gram197_run : box12112_8_gram196_left.bind (run row12112Orientation.signs 57 0x864184906430819661946483816380634063849190714031432186904296619491839362906264809286849186909183936290629271907192867132703286909071403172857532713270324391728572839183936290628652815280528632753265328132613251326032503292712130) = box12112_8_gram197_run32 :=
  run_from_eq row12112Orientation.signs 32 25 0x864184906430819661946483816380634063849190714031432186904296619491839362906264809286849186909183936290629271907192867132703286909071403172857532713270324391728572839183936290628652815280528632753265328132613251326032503292712130 box12112_8_gram197_run0_eq (box12112_8_gram197_run32_eq)

def box12112_8_gram197 : Tree 12 := .close 57 0x864184906430819661946483816380634063849190714031432186904296619491839362906264809286849186909183936290629271907192867132703286909071403172857532713270324391728572839183936290628652815280528632753265328132613251326032503292712130
private theorem box12112_8_gram197_checked : box12112_8_gram197.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram196_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram197_run (by decide +kernel)

private def box12112_8_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram196_right.bind (run row12112Orientation.signs 6 0x829692868692863292712130))).map Grid.toRows)
private def box12112_8_gram198_run0 : Option (Grid 12) := box12112_8_gram198_run0Rows.map Grid.ofRows
private theorem box12112_8_gram198_run0_eq : (box12112_8_gram196_right.bind (run row12112Orientation.signs 6 0x829692868692863292712130)) = box12112_8_gram198_run0 := by decide +kernel

private theorem box12112_8_gram198_run : box12112_8_gram196_right.bind (run row12112Orientation.signs 6 0x829692868692863292712130) = box12112_8_gram198_run0 :=
  box12112_8_gram198_run0_eq

def box12112_8_gram198 : Tree 12 := .close 6 0x829692868692863292712130
private theorem box12112_8_gram198_checked : box12112_8_gram198.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram196_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram198_run (by decide +kernel)

def box12112_8_gram196 : Tree 12 := .split 5 0x72857521728575217283 2 3 (62641964166400) box12112_8_gram197 box12112_8_gram198
private theorem box12112_8_gram196_checked : box12112_8_gram196.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram195_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram196_run box12112_8_gram196_left_eq box12112_8_gram196_right_eq box12112_8_gram197_checked box12112_8_gram198_checked

private theorem box12112_8_gram199_run : box12112_8_gram195_right.bind (run row12112Orientation.signs 0 0x0) = box12112_8_gram195_right :=
  run_from_zero row12112Orientation.signs 0 box12112_8_gram195_right

private def box12112_8_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram195_right 0 0 2 3 (62641964166400) false).map Grid.toRows)
private def box12112_8_gram199_left : Option (Grid 12) := box12112_8_gram199_leftRows.map Grid.ofRows
private theorem box12112_8_gram199_left_eq : splitChild? row12112Orientation.signs box12112_8_gram195_right 0 0 2 3 (62641964166400) false = box12112_8_gram199_left := by decide +kernel

private def box12112_8_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram195_right 0 0 2 3 (62641964166400) true).map Grid.toRows)
private def box12112_8_gram199_right : Option (Grid 12) := box12112_8_gram199_rightRows.map Grid.ofRows
private theorem box12112_8_gram199_right_eq : splitChild? row12112Orientation.signs box12112_8_gram195_right 0 0 2 3 (62641964166400) true = box12112_8_gram199_right := by decide +kernel

private def box12112_8_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram199_left.bind (run row12112Orientation.signs 9 0x92717285b162865265328132613251322130))).map Grid.toRows)
private def box12112_8_gram200_run0 : Option (Grid 12) := box12112_8_gram200_run0Rows.map Grid.ofRows
private theorem box12112_8_gram200_run0_eq : (box12112_8_gram199_left.bind (run row12112Orientation.signs 9 0x92717285b162865265328132613251322130)) = box12112_8_gram200_run0 := by decide +kernel

private theorem box12112_8_gram200_run : box12112_8_gram199_left.bind (run row12112Orientation.signs 9 0x92717285b162865265328132613251322130) = box12112_8_gram200_run0 :=
  box12112_8_gram200_run0_eq

private def box12112_8_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram200_run0 0 0 3 6 (613663746450) false).map Grid.toRows)
private def box12112_8_gram200_left : Option (Grid 12) := box12112_8_gram200_leftRows.map Grid.ofRows
private theorem box12112_8_gram200_left_eq : splitChild? row12112Orientation.signs box12112_8_gram200_run0 0 0 3 6 (613663746450) false = box12112_8_gram200_left := by decide +kernel

private def box12112_8_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram200_run0 0 0 3 6 (613663746450) true).map Grid.toRows)
private def box12112_8_gram200_right : Option (Grid 12) := box12112_8_gram200_rightRows.map Grid.ofRows
private theorem box12112_8_gram200_right_eq : splitChild? row12112Orientation.signs box12112_8_gram200_run0 0 0 3 6 (613663746450) true = box12112_8_gram200_right := by decide +kernel

private def box12112_8_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram200_left.bind (run row12112Orientation.signs 32 0x81528132825151bab1a5b563b372a152b132a2b1b321b1a5b563b263b372b1728132b2638163b37286328673b263b3727632713272837263a19476839183b26393626532))).map Grid.toRows)
private def box12112_8_gram201_run0 : Option (Grid 12) := box12112_8_gram201_run0Rows.map Grid.ofRows
private theorem box12112_8_gram201_run0_eq : (box12112_8_gram200_left.bind (run row12112Orientation.signs 32 0x81528132825151bab1a5b563b372a152b132a2b1b321b1a5b563b263b372b1728132b2638163b37286328673b263b3727632713272837263a19476839183b26393626532)) = box12112_8_gram201_run0 := by decide +kernel

private def box12112_8_gram201_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram201_run0.bind (run row12112Orientation.signs 2 0x81528132))).map Grid.toRows)
private def box12112_8_gram201_run32 : Option (Grid 12) := box12112_8_gram201_run32Rows.map Grid.ofRows
private theorem box12112_8_gram201_run32_eq : (box12112_8_gram201_run0.bind (run row12112Orientation.signs 2 0x81528132)) = box12112_8_gram201_run32 := by decide +kernel

private theorem box12112_8_gram201_run : box12112_8_gram200_left.bind (run row12112Orientation.signs 34 0x81528132825151bab1a5b563b372a152b132a2b1b321b1a5b563b263b372b1728132b2638163b37286328673b263b3727632713272837263a19476839183b26393626532) = box12112_8_gram201_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0x81528132825151bab1a5b563b372a152b132a2b1b321b1a5b563b263b372b1728132b2638163b37286328673b263b3727632713272837263a19476839183b26393626532 box12112_8_gram201_run0_eq (box12112_8_gram201_run32_eq)

def box12112_8_gram201 : Tree 12 := .close 34 0x81528132825151bab1a5b563b372a152b132a2b1b321b1a5b563b263b372b1728132b2638163b37286328673b263b3727632713272837263a19476839183b26393626532
private theorem box12112_8_gram201_checked : box12112_8_gram201.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram200_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram201_run (by decide +kernel)

private def box12112_8_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram200_right.bind (run row12112Orientation.signs 29 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b1a5b563b263b372b172b263b372713272837263a19476839183b263936286526532))).map Grid.toRows)
private def box12112_8_gram202_run0 : Option (Grid 12) := box12112_8_gram202_run0Rows.map Grid.ofRows
private theorem box12112_8_gram202_run0_eq : (box12112_8_gram200_right.bind (run row12112Orientation.signs 29 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b1a5b563b263b372b172b263b372713272837263a19476839183b263936286526532)) = box12112_8_gram202_run0 := by decide +kernel

private theorem box12112_8_gram202_run : box12112_8_gram200_right.bind (run row12112Orientation.signs 29 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b1a5b563b263b372b172b263b372713272837263a19476839183b263936286526532) = box12112_8_gram202_run0 :=
  box12112_8_gram202_run0_eq

def box12112_8_gram202 : Tree 12 := .close 29 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b1a5b563b263b372b172b263b372713272837263a19476839183b263936286526532
private theorem box12112_8_gram202_checked : box12112_8_gram202.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram200_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram202_run (by decide +kernel)

def box12112_8_gram200 : Tree 12 := .split 9 0x92717285b162865265328132613251322130 3 6 (613663746450) box12112_8_gram201 box12112_8_gram202
private theorem box12112_8_gram200_checked : box12112_8_gram200.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram199_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram200_run box12112_8_gram200_left_eq box12112_8_gram200_right_eq box12112_8_gram201_checked box12112_8_gram202_checked

private def box12112_8_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram199_right.bind (run row12112Orientation.signs 17 0x90717032902172859271752176837283918393628652863265328132513272302130))).map Grid.toRows)
private def box12112_8_gram203_run0 : Option (Grid 12) := box12112_8_gram203_run0Rows.map Grid.ofRows
private theorem box12112_8_gram203_run0_eq : (box12112_8_gram199_right.bind (run row12112Orientation.signs 17 0x90717032902172859271752176837283918393628652863265328132513272302130)) = box12112_8_gram203_run0 := by decide +kernel

private theorem box12112_8_gram203_run : box12112_8_gram199_right.bind (run row12112Orientation.signs 17 0x90717032902172859271752176837283918393628652863265328132513272302130) = box12112_8_gram203_run0 :=
  box12112_8_gram203_run0_eq

private def box12112_8_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram203_run0 0 0 3 6 (613663746450) false).map Grid.toRows)
private def box12112_8_gram203_left : Option (Grid 12) := box12112_8_gram203_leftRows.map Grid.ofRows
private theorem box12112_8_gram203_left_eq : splitChild? row12112Orientation.signs box12112_8_gram203_run0 0 0 3 6 (613663746450) false = box12112_8_gram203_left := by decide +kernel

private def box12112_8_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram203_run0 0 0 3 6 (613663746450) true).map Grid.toRows)
private def box12112_8_gram203_right : Option (Grid 12) := box12112_8_gram203_rightRows.map Grid.ofRows
private theorem box12112_8_gram203_right_eq : splitChild? row12112Orientation.signs box12112_8_gram203_run0 0 0 3 6 (613663746450) true = box12112_8_gram203_right := by decide +kernel

private def box12112_8_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram203_left.bind (run row12112Orientation.signs 32 0x21b7b1a5b563b2637263658271325132869072b65386b37676838063658290628690928680639062907186909286718381638063706390718690a19476839183b26370639362b162906286327632653261326032))).map Grid.toRows)
private def box12112_8_gram204_run0 : Option (Grid 12) := box12112_8_gram204_run0Rows.map Grid.ofRows
private theorem box12112_8_gram204_run0_eq : (box12112_8_gram203_left.bind (run row12112Orientation.signs 32 0x21b7b1a5b563b2637263658271325132869072b65386b37676838063658290628690928680639062907186909286718381638063706390718690a19476839183b26370639362b162906286327632653261326032)) = box12112_8_gram204_run0 := by decide +kernel

private def box12112_8_gram204_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram204_run0.bind (run row12112Orientation.signs 10 0x21b7b1a5b563b2637263658271325132869072b6))).map Grid.toRows)
private def box12112_8_gram204_run32 : Option (Grid 12) := box12112_8_gram204_run32Rows.map Grid.ofRows
private theorem box12112_8_gram204_run32_eq : (box12112_8_gram204_run0.bind (run row12112Orientation.signs 10 0x21b7b1a5b563b2637263658271325132869072b6)) = box12112_8_gram204_run32 := by decide +kernel

private theorem box12112_8_gram204_run : box12112_8_gram203_left.bind (run row12112Orientation.signs 42 0x21b7b1a5b563b2637263658271325132869072b65386b37676838063658290628690928680639062907186909286718381638063706390718690a19476839183b26370639362b162906286327632653261326032) = box12112_8_gram204_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0x21b7b1a5b563b2637263658271325132869072b65386b37676838063658290628690928680639062907186909286718381638063706390718690a19476839183b26370639362b162906286327632653261326032 box12112_8_gram204_run0_eq (box12112_8_gram204_run32_eq)

def box12112_8_gram204 : Tree 12 := .close 42 0x21b7b1a5b563b2637263658271325132869072b65386b37676838063658290628690928680639062907186909286718381638063706390718690a19476839183b26370639362b162906286327632653261326032
private theorem box12112_8_gram204_checked : box12112_8_gram204.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram203_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram204_run (by decide +kernel)

private def box12112_8_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram203_right.bind (run row12112Orientation.signs 32 0xb873b863b37272b1b271b3218690b1a5a1949183b563b26372638063b372b1729362653271325132927153867683b2637263b372713286907683b2637263806390718690b37676837183816380639071869080637063907186907683918370639362b1629062653261326032))).map Grid.toRows)
private def box12112_8_gram205_run0 : Option (Grid 12) := box12112_8_gram205_run0Rows.map Grid.ofRows
private theorem box12112_8_gram205_run0_eq : (box12112_8_gram203_right.bind (run row12112Orientation.signs 32 0xb873b863b37272b1b271b3218690b1a5a1949183b563b26372638063b372b1729362653271325132927153867683b2637263b372713286907683b2637263806390718690b37676837183816380639071869080637063907186907683918370639362b1629062653261326032)) = box12112_8_gram205_run0 := by decide +kernel

private def box12112_8_gram205_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram205_run0.bind (run row12112Orientation.signs 22 0xb873b863b37272b1b271b3218690b1a5a1949183b563b26372638063b372b172936265327132513292715386))).map Grid.toRows)
private def box12112_8_gram205_run32 : Option (Grid 12) := box12112_8_gram205_run32Rows.map Grid.ofRows
private theorem box12112_8_gram205_run32_eq : (box12112_8_gram205_run0.bind (run row12112Orientation.signs 22 0xb873b863b37272b1b271b3218690b1a5a1949183b563b26372638063b372b172936265327132513292715386)) = box12112_8_gram205_run32 := by decide +kernel

private theorem box12112_8_gram205_run : box12112_8_gram203_right.bind (run row12112Orientation.signs 54 0xb873b863b37272b1b271b3218690b1a5a1949183b563b26372638063b372b1729362653271325132927153867683b2637263b372713286907683b2637263806390718690b37676837183816380639071869080637063907186907683918370639362b1629062653261326032) = box12112_8_gram205_run32 :=
  run_from_eq row12112Orientation.signs 32 22 0xb873b863b37272b1b271b3218690b1a5a1949183b563b26372638063b372b1729362653271325132927153867683b2637263b372713286907683b2637263806390718690b37676837183816380639071869080637063907186907683918370639362b1629062653261326032 box12112_8_gram205_run0_eq (box12112_8_gram205_run32_eq)

def box12112_8_gram205 : Tree 12 := .close 54 0xb873b863b37272b1b271b3218690b1a5a1949183b563b26372638063b372b1729362653271325132927153867683b2637263b372713286907683b2637263806390718690b37676837183816380639071869080637063907186907683918370639362b1629062653261326032
private theorem box12112_8_gram205_checked : box12112_8_gram205.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram203_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram205_run (by decide +kernel)

def box12112_8_gram203 : Tree 12 := .split 17 0x90717032902172859271752176837283918393628652863265328132513272302130 3 6 (613663746450) box12112_8_gram204 box12112_8_gram205
private theorem box12112_8_gram203_checked : box12112_8_gram203.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram199_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram203_run box12112_8_gram203_left_eq box12112_8_gram203_right_eq box12112_8_gram204_checked box12112_8_gram205_checked

def box12112_8_gram199 : Tree 12 := .split 0 0x0 2 3 (62641964166400) box12112_8_gram200 box12112_8_gram203
private theorem box12112_8_gram199_checked : box12112_8_gram199.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram195_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram199_run box12112_8_gram199_left_eq box12112_8_gram199_right_eq box12112_8_gram200_checked box12112_8_gram203_checked

def box12112_8_gram195 : Tree 12 := .split 0 0x0 2 8 (-135120817922786) box12112_8_gram196 box12112_8_gram199
private theorem box12112_8_gram195_checked : box12112_8_gram195.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram179_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram195_run box12112_8_gram195_left_eq box12112_8_gram195_right_eq box12112_8_gram196_checked box12112_8_gram199_checked

def box12112_8_gram179 : Tree 12 := .split 8 0x51329271512072835063653260322130 3 6 (-11435552781389) box12112_8_gram180 box12112_8_gram195
theorem box12112_8_gram179_checked : box12112_8_gram179.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram149_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram179_run box12112_8_gram179_left_eq box12112_8_gram179_right_eq box12112_8_gram180_checked box12112_8_gram195_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
