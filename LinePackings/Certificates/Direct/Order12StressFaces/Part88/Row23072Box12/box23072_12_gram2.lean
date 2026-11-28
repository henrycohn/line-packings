module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box12.Bounds

/-! # Gram checks for row 23072 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box23072_12_gram2_run : box23072_12_gram1_left.bind (run row23072Orientation.signs 0 0x0) = box23072_12_gram1_left :=
  run_from_zero row23072Orientation.signs 0 box23072_12_gram1_left

private def box23072_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_12_gram1_left 0 0 0 5 (165627414455267) false).map Grid.toRows)
private def box23072_12_gram2_left : Option (Grid 12) := box23072_12_gram2_leftRows.map Grid.ofRows
private theorem box23072_12_gram2_left_eq : splitChild? row23072Orientation.signs box23072_12_gram1_left 0 0 0 5 (165627414455267) false = box23072_12_gram2_left := by decide +kernel

private def box23072_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_12_gram1_left 0 0 0 5 (165627414455267) true).map Grid.toRows)
private def box23072_12_gram2_right : Option (Grid 12) := box23072_12_gram2_rightRows.map Grid.ofRows
private theorem box23072_12_gram2_right_eq : splitChild? row23072Orientation.signs box23072_12_gram1_left 0 0 0 5 (165627414455267) true = box23072_12_gram2_right := by decide +kernel

private def box23072_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram2_left.bind (run row23072Orientation.signs 17 0x20515021215021303210502121502130321021535021215021305320321050212150))).map Grid.toRows)
private def box23072_12_gram3_run0 : Option (Grid 12) := box23072_12_gram3_run0Rows.map Grid.ofRows
private theorem box23072_12_gram3_run0_eq : (box23072_12_gram2_left.bind (run row23072Orientation.signs 17 0x20515021215021303210502121502130321021535021215021305320321050212150)) = box23072_12_gram3_run0 := by decide +kernel

private theorem box23072_12_gram3_run : box23072_12_gram2_left.bind (run row23072Orientation.signs 17 0x20515021215021303210502121502130321021535021215021305320321050212150) = box23072_12_gram3_run0 :=
  box23072_12_gram3_run0_eq

def box23072_12_gram3 : Tree 12 := .close 17 0x20515021215021303210502121502130321021535021215021305320321050212150
private theorem box23072_12_gram3_checked : box23072_12_gram3.checkToFrom row23072Orientation.signs (fun _ => false) box23072_12_gram2_left = true :=
  Tree.checkToFrom_close_eq box23072_12_gram3_run (by decide +kernel)

private theorem box23072_12_gram4_run : box23072_12_gram2_right.bind (run row23072Orientation.signs 0 0x0) = box23072_12_gram2_right :=
  run_from_zero row23072Orientation.signs 0 box23072_12_gram2_right

private def box23072_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_12_gram2_right 0 0 1 11 (48724680901512) false).map Grid.toRows)
private def box23072_12_gram4_left : Option (Grid 12) := box23072_12_gram4_leftRows.map Grid.ofRows
private theorem box23072_12_gram4_left_eq : splitChild? row23072Orientation.signs box23072_12_gram2_right 0 0 1 11 (48724680901512) false = box23072_12_gram4_left := by decide +kernel

private def box23072_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_12_gram2_right 0 0 1 11 (48724680901512) true).map Grid.toRows)
private def box23072_12_gram4_right : Option (Grid 12) := box23072_12_gram4_rightRows.map Grid.ofRows
private theorem box23072_12_gram4_right_eq : splitChild? row23072Orientation.signs box23072_12_gram2_right 0 0 1 11 (48724680901512) true = box23072_12_gram4_right := by decide +kernel

private def box23072_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram4_left.bind (run row23072Orientation.signs 15 0xb162b271b25121307120321021b661a47051a1b871b561b5a8b2b2517120))).map Grid.toRows)
private def box23072_12_gram5_run0 : Option (Grid 12) := box23072_12_gram5_run0Rows.map Grid.ofRows
private theorem box23072_12_gram5_run0_eq : (box23072_12_gram4_left.bind (run row23072Orientation.signs 15 0xb162b271b25121307120321021b661a47051a1b871b561b5a8b2b2517120)) = box23072_12_gram5_run0 := by decide +kernel

private theorem box23072_12_gram5_run : box23072_12_gram4_left.bind (run row23072Orientation.signs 15 0xb162b271b25121307120321021b661a47051a1b871b561b5a8b2b2517120) = box23072_12_gram5_run0 :=
  box23072_12_gram5_run0_eq

def box23072_12_gram5 : Tree 12 := .close 15 0xb162b271b25121307120321021b661a47051a1b871b561b5a8b2b2517120
private theorem box23072_12_gram5_checked : box23072_12_gram5.checkToFrom row23072Orientation.signs (fun _ => false) box23072_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box23072_12_gram5_run (by decide +kernel)

private def box23072_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram4_right.bind (run row23072Orientation.signs 1 0x61b5))).map Grid.toRows)
private def box23072_12_gram6_run0 : Option (Grid 12) := box23072_12_gram6_run0Rows.map Grid.ofRows
private theorem box23072_12_gram6_run0_eq : (box23072_12_gram4_right.bind (run row23072Orientation.signs 1 0x61b5)) = box23072_12_gram6_run0 := by decide +kernel

private theorem box23072_12_gram6_run : box23072_12_gram4_right.bind (run row23072Orientation.signs 1 0x61b5) = box23072_12_gram6_run0 :=
  box23072_12_gram6_run0_eq

private def box23072_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_12_gram6_run0 0 0 0 5 (187108982191953) false).map Grid.toRows)
private def box23072_12_gram6_left : Option (Grid 12) := box23072_12_gram6_leftRows.map Grid.ofRows
private theorem box23072_12_gram6_left_eq : splitChild? row23072Orientation.signs box23072_12_gram6_run0 0 0 0 5 (187108982191953) false = box23072_12_gram6_left := by decide +kernel

private def box23072_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_12_gram6_run0 0 0 0 5 (187108982191953) true).map Grid.toRows)
private def box23072_12_gram6_right : Option (Grid 12) := box23072_12_gram6_rightRows.map Grid.ofRows
private theorem box23072_12_gram6_right_eq : splitChild? row23072Orientation.signs box23072_12_gram6_run0 0 0 0 5 (187108982191953) true = box23072_12_gram6_right := by decide +kernel

private def box23072_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram6_left.bind (run row23072Orientation.signs 10 0x2130321021303210b46021303210b05121505310))).map Grid.toRows)
private def box23072_12_gram7_run0 : Option (Grid 12) := box23072_12_gram7_run0Rows.map Grid.ofRows
private theorem box23072_12_gram7_run0_eq : (box23072_12_gram6_left.bind (run row23072Orientation.signs 10 0x2130321021303210b46021303210b05121505310)) = box23072_12_gram7_run0 := by decide +kernel

private theorem box23072_12_gram7_run : box23072_12_gram6_left.bind (run row23072Orientation.signs 10 0x2130321021303210b46021303210b05121505310) = box23072_12_gram7_run0 :=
  box23072_12_gram7_run0_eq

private def box23072_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_12_gram7_run0 0 0 1 11 (59792940610039) false).map Grid.toRows)
private def box23072_12_gram7_left : Option (Grid 12) := box23072_12_gram7_leftRows.map Grid.ofRows
private theorem box23072_12_gram7_left_eq : splitChild? row23072Orientation.signs box23072_12_gram7_run0 0 0 1 11 (59792940610039) false = box23072_12_gram7_left := by decide +kernel

private def box23072_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_12_gram7_run0 0 0 1 11 (59792940610039) true).map Grid.toRows)
private def box23072_12_gram7_right : Option (Grid 12) := box23072_12_gram7_rightRows.map Grid.ofRows
private theorem box23072_12_gram7_right_eq : splitChild? row23072Orientation.signs box23072_12_gram7_run0 0 0 1 11 (59792940610039) true = box23072_12_gram7_right := by decide +kernel

private def box23072_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram7_left.bind (run row23072Orientation.signs 23 0x21b661a4b25161b0649021303210a1b821b661a46052a8b1405165b0a1b8a1b5a8b2a53254b1b251b051a3b0b310))).map Grid.toRows)
private def box23072_12_gram8_run0 : Option (Grid 12) := box23072_12_gram8_run0Rows.map Grid.ofRows
private theorem box23072_12_gram8_run0_eq : (box23072_12_gram7_left.bind (run row23072Orientation.signs 23 0x21b661a4b25161b0649021303210a1b821b661a46052a8b1405165b0a1b8a1b5a8b2a53254b1b251b051a3b0b310)) = box23072_12_gram8_run0 := by decide +kernel

private theorem box23072_12_gram8_run : box23072_12_gram7_left.bind (run row23072Orientation.signs 23 0x21b661a4b25161b0649021303210a1b821b661a46052a8b1405165b0a1b8a1b5a8b2a53254b1b251b051a3b0b310) = box23072_12_gram8_run0 :=
  box23072_12_gram8_run0_eq

def box23072_12_gram8 : Tree 12 := .close 23 0x21b661a4b25161b0649021303210a1b821b661a46052a8b1405165b0a1b8a1b5a8b2a53254b1b251b051a3b0b310
private theorem box23072_12_gram8_checked : box23072_12_gram8.checkToFrom row23072Orientation.signs (fun _ => false) box23072_12_gram7_left = true :=
  Tree.checkToFrom_close_eq box23072_12_gram8_run (by decide +kernel)

private def box23072_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram7_right.bind (run row23072Orientation.signs 32 0xb064605264b140b1b481b061b4906490651084ba81ba61a46052a8b140b1b4a165b0b490a1b8a861a16461b06490b960a1b4605286b165b061b0b490b960b051))).map Grid.toRows)
private def box23072_12_gram9_run0 : Option (Grid 12) := box23072_12_gram9_run0Rows.map Grid.ofRows
private theorem box23072_12_gram9_run0_eq : (box23072_12_gram7_right.bind (run row23072Orientation.signs 32 0xb064605264b140b1b481b061b4906490651084ba81ba61a46052a8b140b1b4a165b0b490a1b8a861a16461b06490b960a1b4605286b165b061b0b490b960b051)) = box23072_12_gram9_run0 := by decide +kernel

private theorem box23072_12_gram9_run : box23072_12_gram7_right.bind (run row23072Orientation.signs 32 0xb064605264b140b1b481b061b4906490651084ba81ba61a46052a8b140b1b4a165b0b490a1b8a861a16461b06490b960a1b4605286b165b061b0b490b960b051) = box23072_12_gram9_run0 :=
  box23072_12_gram9_run0_eq

def box23072_12_gram9 : Tree 12 := .close 32 0xb064605264b140b1b481b061b4906490651084ba81ba61a46052a8b140b1b4a165b0b490a1b8a861a16461b06490b960a1b4605286b165b061b0b490b960b051
private theorem box23072_12_gram9_checked : box23072_12_gram9.checkToFrom row23072Orientation.signs (fun _ => false) box23072_12_gram7_right = true :=
  Tree.checkToFrom_close_eq box23072_12_gram9_run (by decide +kernel)

def box23072_12_gram7 : Tree 12 := .split 10 0x2130321021303210b46021303210b05121505310 1 11 (59792940610039) box23072_12_gram8 box23072_12_gram9
private theorem box23072_12_gram7_checked : box23072_12_gram7.checkToFrom row23072Orientation.signs (fun _ => false) box23072_12_gram6_left = true :=
  Tree.checkToFrom_split_eq box23072_12_gram7_run box23072_12_gram7_left_eq box23072_12_gram7_right_eq box23072_12_gram8_checked box23072_12_gram9_checked

private def box23072_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram6_right.bind (run row23072Orientation.signs 9 0x71207032b72073852153b251b05121505310))).map Grid.toRows)
private def box23072_12_gram10_run0 : Option (Grid 12) := box23072_12_gram10_run0Rows.map Grid.ofRows
private theorem box23072_12_gram10_run0_eq : (box23072_12_gram6_right.bind (run row23072Orientation.signs 9 0x71207032b72073852153b251b05121505310)) = box23072_12_gram10_run0 := by decide +kernel

private theorem box23072_12_gram10_run : box23072_12_gram6_right.bind (run row23072Orientation.signs 9 0x71207032b72073852153b251b05121505310) = box23072_12_gram10_run0 :=
  box23072_12_gram10_run0_eq

private def box23072_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_12_gram10_run0 0 0 1 11 (59792940610039) false).map Grid.toRows)
private def box23072_12_gram10_left : Option (Grid 12) := box23072_12_gram10_leftRows.map Grid.ofRows
private theorem box23072_12_gram10_left_eq : splitChild? row23072Orientation.signs box23072_12_gram10_run0 0 0 1 11 (59792940610039) false = box23072_12_gram10_left := by decide +kernel

private def box23072_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_12_gram10_run0 0 0 1 11 (59792940610039) true).map Grid.toRows)
private def box23072_12_gram10_right : Option (Grid 12) := box23072_12_gram10_rightRows.map Grid.ofRows
private theorem box23072_12_gram10_right_eq : splitChild? row23072Orientation.signs box23072_12_gram10_run0 0 0 1 11 (59792940610039) true = box23072_12_gram10_right := by decide +kernel

private def box23072_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram10_left.bind (run row23072Orientation.signs 16 0x605265b160b150b1b061b0516510b1a461a461b0b490b960a1b8a8b7b781b051))).map Grid.toRows)
private def box23072_12_gram11_run0 : Option (Grid 12) := box23072_12_gram11_run0Rows.map Grid.ofRows
private theorem box23072_12_gram11_run0_eq : (box23072_12_gram10_left.bind (run row23072Orientation.signs 16 0x605265b160b150b1b061b0516510b1a461a461b0b490b960a1b8a8b7b781b051)) = box23072_12_gram11_run0 := by decide +kernel

private theorem box23072_12_gram11_run : box23072_12_gram10_left.bind (run row23072Orientation.signs 16 0x605265b160b150b1b061b0516510b1a461a461b0b490b960a1b8a8b7b781b051) = box23072_12_gram11_run0 :=
  box23072_12_gram11_run0_eq

def box23072_12_gram11 : Tree 12 := .close 16 0x605265b160b150b1b061b0516510b1a461a461b0b490b960a1b8a8b7b781b051
private theorem box23072_12_gram11_checked : box23072_12_gram11.checkToFrom row23072Orientation.signs (fun _ => false) box23072_12_gram10_left = true :=
  Tree.checkToFrom_close_eq box23072_12_gram11_run (by decide +kernel)

private def box23072_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram10_right.bind (run row23072Orientation.signs 26 0x984198319840913084ba81baa1b490b4b06484b140b1b4a1803184ba81baa1b8a8b1a861a164a19486b191b061b0b490b960b051))).map Grid.toRows)
private def box23072_12_gram12_run0 : Option (Grid 12) := box23072_12_gram12_run0Rows.map Grid.ofRows
private theorem box23072_12_gram12_run0_eq : (box23072_12_gram10_right.bind (run row23072Orientation.signs 26 0x984198319840913084ba81baa1b490b4b06484b140b1b4a1803184ba81baa1b8a8b1a861a164a19486b191b061b0b490b960b051)) = box23072_12_gram12_run0 := by decide +kernel

private theorem box23072_12_gram12_run : box23072_12_gram10_right.bind (run row23072Orientation.signs 26 0x984198319840913084ba81baa1b490b4b06484b140b1b4a1803184ba81baa1b8a8b1a861a164a19486b191b061b0b490b960b051) = box23072_12_gram12_run0 :=
  box23072_12_gram12_run0_eq

def box23072_12_gram12 : Tree 12 := .close 26 0x984198319840913084ba81baa1b490b4b06484b140b1b4a1803184ba81baa1b8a8b1a861a164a19486b191b061b0b490b960b051
private theorem box23072_12_gram12_checked : box23072_12_gram12.checkToFrom row23072Orientation.signs (fun _ => false) box23072_12_gram10_right = true :=
  Tree.checkToFrom_close_eq box23072_12_gram12_run (by decide +kernel)

def box23072_12_gram10 : Tree 12 := .split 9 0x71207032b72073852153b251b05121505310 1 11 (59792940610039) box23072_12_gram11 box23072_12_gram12
private theorem box23072_12_gram10_checked : box23072_12_gram10.checkToFrom row23072Orientation.signs (fun _ => false) box23072_12_gram6_right = true :=
  Tree.checkToFrom_split_eq box23072_12_gram10_run box23072_12_gram10_left_eq box23072_12_gram10_right_eq box23072_12_gram11_checked box23072_12_gram12_checked

def box23072_12_gram6 : Tree 12 := .split 1 0x61b5 0 5 (187108982191953) box23072_12_gram7 box23072_12_gram10
private theorem box23072_12_gram6_checked : box23072_12_gram6.checkToFrom row23072Orientation.signs (fun _ => false) box23072_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box23072_12_gram6_run box23072_12_gram6_left_eq box23072_12_gram6_right_eq box23072_12_gram7_checked box23072_12_gram10_checked

def box23072_12_gram4 : Tree 12 := .split 0 0x0 1 11 (48724680901512) box23072_12_gram5 box23072_12_gram6
private theorem box23072_12_gram4_checked : box23072_12_gram4.checkToFrom row23072Orientation.signs (fun _ => false) box23072_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box23072_12_gram4_run box23072_12_gram4_left_eq box23072_12_gram4_right_eq box23072_12_gram5_checked box23072_12_gram6_checked

def box23072_12_gram2 : Tree 12 := .split 0 0x0 0 5 (165627414455267) box23072_12_gram3 box23072_12_gram4
theorem box23072_12_gram2_checked : box23072_12_gram2.checkToFrom row23072Orientation.signs (fun _ => false) box23072_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box23072_12_gram2_run box23072_12_gram2_left_eq box23072_12_gram2_right_eq box23072_12_gram3_checked box23072_12_gram4_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
