module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11109Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11109Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11109 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11109_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11109Pattern row11109Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box11109_15_start : Option (Grid 12) := box11109_15_startRows.map Grid.ofRows
private theorem box11109_15_start_eq : (some (angleStart row11109Pattern row11109Cuts (209329421742506, 209698857649439))) = box11109_15_start := by decide +kernel

private def box11109_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11109_15_start.bind (run row11109Orientation.signs 6 0xa697b38593a48452a3425342))).map Grid.toRows)
private def box11109_15_gram0_run0 : Option (Grid 12) := box11109_15_gram0_run0Rows.map Grid.ofRows
private theorem box11109_15_gram0_run0_eq : (box11109_15_start.bind (run row11109Orientation.signs 6 0xa697b38593a48452a3425342)) = box11109_15_gram0_run0 := by decide +kernel

private theorem box11109_15_gram0_run : box11109_15_start.bind (run row11109Orientation.signs 6 0xa697b38593a48452a3425342) = box11109_15_gram0_run0 :=
  box11109_15_gram0_run0_eq

private def box11109_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_15_gram0_run0 0 0 5 9 (-119787614801521) false).map Grid.toRows)
private def box11109_15_gram0_left : Option (Grid 12) := box11109_15_gram0_leftRows.map Grid.ofRows
private theorem box11109_15_gram0_left_eq : splitChild? row11109Orientation.signs box11109_15_gram0_run0 0 0 5 9 (-119787614801521) false = box11109_15_gram0_left := by decide +kernel

private def box11109_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_15_gram0_run0 0 0 5 9 (-119787614801521) true).map Grid.toRows)
private def box11109_15_gram0_right : Option (Grid 12) := box11109_15_gram0_rightRows.map Grid.ofRows
private theorem box11109_15_gram0_right_eq : splitChild? row11109Orientation.signs box11109_15_gram0_run0 0 0 5 9 (-119787614801521) true = box11109_15_gram0_right := by decide +kernel

private def box11109_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11109_15_gram0_left.bind (run row11109Orientation.signs 6 0x95b898b595b898b595b898b5))).map Grid.toRows)
private def box11109_15_gram1_run0 : Option (Grid 12) := box11109_15_gram1_run0Rows.map Grid.ofRows
private theorem box11109_15_gram1_run0_eq : (box11109_15_gram0_left.bind (run row11109Orientation.signs 6 0x95b898b595b898b595b898b5)) = box11109_15_gram1_run0 := by decide +kernel

private theorem box11109_15_gram1_run : box11109_15_gram0_left.bind (run row11109Orientation.signs 6 0x95b898b595b898b595b898b5) = box11109_15_gram1_run0 :=
  box11109_15_gram1_run0_eq

def box11109_15_gram1 : Tree 12 := .close 6 0x95b898b595b898b595b898b5
private theorem box11109_15_gram1_checked : box11109_15_gram1.checkToFrom row11109Orientation.signs (fun _ => false) box11109_15_gram0_left = true :=
  Tree.checkToFrom_close_eq box11109_15_gram1_run (by decide +kernel)

private theorem box11109_15_gram2_run : box11109_15_gram0_right.bind (run row11109Orientation.signs 0 0x0) = box11109_15_gram0_right :=
  run_from_zero row11109Orientation.signs 0 box11109_15_gram0_right

private def box11109_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_15_gram0_right 0 0 4 5 (114193328122040) false).map Grid.toRows)
private def box11109_15_gram2_left : Option (Grid 12) := box11109_15_gram2_leftRows.map Grid.ofRows
private theorem box11109_15_gram2_left_eq : splitChild? row11109Orientation.signs box11109_15_gram0_right 0 0 4 5 (114193328122040) false = box11109_15_gram2_left := by decide +kernel

private def box11109_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_15_gram0_right 0 0 4 5 (114193328122040) true).map Grid.toRows)
private def box11109_15_gram2_right : Option (Grid 12) := box11109_15_gram2_rightRows.map Grid.ofRows
private theorem box11109_15_gram2_right_eq : splitChild? row11109Orientation.signs box11109_15_gram0_right 0 0 4 5 (114193328122040) true = box11109_15_gram2_right := by decide +kernel

private theorem box11109_15_gram3_run : box11109_15_gram2_left.bind (run row11109Orientation.signs 0 0x0) = box11109_15_gram2_left :=
  run_from_zero row11109Orientation.signs 0 box11109_15_gram2_left

private def box11109_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_15_gram2_left 0 0 5 9 (-74831993377562) false).map Grid.toRows)
private def box11109_15_gram3_left : Option (Grid 12) := box11109_15_gram3_leftRows.map Grid.ofRows
private theorem box11109_15_gram3_left_eq : splitChild? row11109Orientation.signs box11109_15_gram2_left 0 0 5 9 (-74831993377562) false = box11109_15_gram3_left := by decide +kernel

private def box11109_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_15_gram2_left 0 0 5 9 (-74831993377562) true).map Grid.toRows)
private def box11109_15_gram3_right : Option (Grid 12) := box11109_15_gram3_rightRows.map Grid.ofRows
private theorem box11109_15_gram3_right_eq : splitChild? row11109Orientation.signs box11109_15_gram2_left 0 0 5 9 (-74831993377562) true = box11109_15_gram3_right := by decide +kernel

private theorem box11109_15_gram4_run : box11109_15_gram3_left.bind (run row11109Orientation.signs 0 0x0) = box11109_15_gram3_left :=
  run_from_zero row11109Orientation.signs 0 box11109_15_gram3_left

private def box11109_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_15_gram3_left 0 0 4 5 (72034850037821) false).map Grid.toRows)
private def box11109_15_gram4_left : Option (Grid 12) := box11109_15_gram4_leftRows.map Grid.ofRows
private theorem box11109_15_gram4_left_eq : splitChild? row11109Orientation.signs box11109_15_gram3_left 0 0 4 5 (72034850037821) false = box11109_15_gram4_left := by decide +kernel

private def box11109_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_15_gram3_left 0 0 4 5 (72034850037821) true).map Grid.toRows)
private def box11109_15_gram4_right : Option (Grid 12) := box11109_15_gram4_rightRows.map Grid.ofRows
private theorem box11109_15_gram4_right_eq : splitChild? row11109Orientation.signs box11109_15_gram3_left 0 0 4 5 (72034850037821) true = box11109_15_gram4_right := by decide +kernel

private def box11109_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11109_15_gram4_left.bind (run row11109Orientation.signs 1 0x84a5))).map Grid.toRows)
private def box11109_15_gram5_run0 : Option (Grid 12) := box11109_15_gram5_run0Rows.map Grid.ofRows
private theorem box11109_15_gram5_run0_eq : (box11109_15_gram4_left.bind (run row11109Orientation.signs 1 0x84a5)) = box11109_15_gram5_run0 := by decide +kernel

private theorem box11109_15_gram5_run : box11109_15_gram4_left.bind (run row11109Orientation.signs 1 0x84a5) = box11109_15_gram5_run0 :=
  box11109_15_gram5_run0_eq

private def box11109_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_15_gram5_run0 0 0 5 9 (-97309804089542) false).map Grid.toRows)
private def box11109_15_gram5_left : Option (Grid 12) := box11109_15_gram5_leftRows.map Grid.ofRows
private theorem box11109_15_gram5_left_eq : splitChild? row11109Orientation.signs box11109_15_gram5_run0 0 0 5 9 (-97309804089542) false = box11109_15_gram5_left := by decide +kernel

private def box11109_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_15_gram5_run0 0 0 5 9 (-97309804089542) true).map Grid.toRows)
private def box11109_15_gram5_right : Option (Grid 12) := box11109_15_gram5_rightRows.map Grid.ofRows
private theorem box11109_15_gram5_right_eq : splitChild? row11109Orientation.signs box11109_15_gram5_run0 0 0 5 9 (-97309804089542) true = box11109_15_gram5_right := by decide +kernel

private def box11109_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11109_15_gram5_left.bind (run row11109Orientation.signs 32 0x98a5a897879587a3a897a3977596a985659487a395b8a897a397a89393b8a39798b5b38595b893b8539898b5b38595b893b85398b38593b8539898b5b38595b893b8539898b5b38595b893b8539898b595b893b898b5))).map Grid.toRows)
private def box11109_15_gram6_run0 : Option (Grid 12) := box11109_15_gram6_run0Rows.map Grid.ofRows
private theorem box11109_15_gram6_run0_eq : (box11109_15_gram5_left.bind (run row11109Orientation.signs 32 0x98a5a897879587a3a897a3977596a985659487a395b8a897a397a89393b8a39798b5b38595b893b8539898b5b38595b893b85398b38593b8539898b5b38595b893b8539898b5b38595b893b8539898b595b893b898b5)) = box11109_15_gram6_run0 := by decide +kernel

private def box11109_15_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11109_15_gram6_run0.bind (run row11109Orientation.signs 11 0x98a5a897879587a3a897a3977596a985659487a395b8))).map Grid.toRows)
private def box11109_15_gram6_run32 : Option (Grid 12) := box11109_15_gram6_run32Rows.map Grid.ofRows
private theorem box11109_15_gram6_run32_eq : (box11109_15_gram6_run0.bind (run row11109Orientation.signs 11 0x98a5a897879587a3a897a3977596a985659487a395b8)) = box11109_15_gram6_run32 := by decide +kernel

private theorem box11109_15_gram6_run : box11109_15_gram5_left.bind (run row11109Orientation.signs 43 0x98a5a897879587a3a897a3977596a985659487a395b8a897a397a89393b8a39798b5b38595b893b8539898b5b38595b893b85398b38593b8539898b5b38595b893b8539898b5b38595b893b8539898b595b893b898b5) = box11109_15_gram6_run32 :=
  run_from_eq row11109Orientation.signs 32 11 0x98a5a897879587a3a897a3977596a985659487a395b8a897a397a89393b8a39798b5b38595b893b8539898b5b38595b893b85398b38593b8539898b5b38595b893b8539898b5b38595b893b8539898b595b893b898b5 box11109_15_gram6_run0_eq (box11109_15_gram6_run32_eq)

def box11109_15_gram6 : Tree 12 := .close 43 0x98a5a897879587a3a897a3977596a985659487a395b8a897a397a89393b8a39798b5b38595b893b8539898b5b38595b893b85398b38593b8539898b5b38595b893b8539898b5b38595b893b8539898b595b893b898b5
private theorem box11109_15_gram6_checked : box11109_15_gram6.checkToFrom row11109Orientation.signs (fun _ => false) box11109_15_gram5_left = true :=
  Tree.checkToFrom_close_eq box11109_15_gram6_run (by decide +kernel)

private def box11109_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11109_15_gram5_right.bind (run row11109Orientation.signs 8 0x948686a584a5a8958695869498b56594))).map Grid.toRows)
private def box11109_15_gram7_run0 : Option (Grid 12) := box11109_15_gram7_run0Rows.map Grid.ofRows
private theorem box11109_15_gram7_run0_eq : (box11109_15_gram5_right.bind (run row11109Orientation.signs 8 0x948686a584a5a8958695869498b56594)) = box11109_15_gram7_run0 := by decide +kernel

private theorem box11109_15_gram7_run : box11109_15_gram5_right.bind (run row11109Orientation.signs 8 0x948686a584a5a8958695869498b56594) = box11109_15_gram7_run0 :=
  box11109_15_gram7_run0_eq

def box11109_15_gram7 : Tree 12 := .close 8 0x948686a584a5a8958695869498b56594
private theorem box11109_15_gram7_checked : box11109_15_gram7.checkToFrom row11109Orientation.signs (fun _ => false) box11109_15_gram5_right = true :=
  Tree.checkToFrom_close_eq box11109_15_gram7_run (by decide +kernel)

def box11109_15_gram5 : Tree 12 := .split 1 0x84a5 5 9 (-97309804089542) box11109_15_gram6 box11109_15_gram7
private theorem box11109_15_gram5_checked : box11109_15_gram5.checkToFrom row11109Orientation.signs (fun _ => false) box11109_15_gram4_left = true :=
  Tree.checkToFrom_split_eq box11109_15_gram5_run box11109_15_gram5_left_eq box11109_15_gram5_right_eq box11109_15_gram6_checked box11109_15_gram7_checked

private def box11109_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11109_15_gram4_right.bind (run row11109Orientation.signs 2 0x75615142))).map Grid.toRows)
private def box11109_15_gram8_run0 : Option (Grid 12) := box11109_15_gram8_run0Rows.map Grid.ofRows
private theorem box11109_15_gram8_run0_eq : (box11109_15_gram4_right.bind (run row11109Orientation.signs 2 0x75615142)) = box11109_15_gram8_run0 := by decide +kernel

private theorem box11109_15_gram8_run : box11109_15_gram4_right.bind (run row11109Orientation.signs 2 0x75615142) = box11109_15_gram8_run0 :=
  box11109_15_gram8_run0_eq

private def box11109_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_15_gram8_run0 0 0 5 9 (-97309804089542) false).map Grid.toRows)
private def box11109_15_gram8_left : Option (Grid 12) := box11109_15_gram8_leftRows.map Grid.ofRows
private theorem box11109_15_gram8_left_eq : splitChild? row11109Orientation.signs box11109_15_gram8_run0 0 0 5 9 (-97309804089542) false = box11109_15_gram8_left := by decide +kernel

private def box11109_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_15_gram8_run0 0 0 5 9 (-97309804089542) true).map Grid.toRows)
private def box11109_15_gram8_right : Option (Grid 12) := box11109_15_gram8_rightRows.map Grid.ofRows
private theorem box11109_15_gram8_right_eq : splitChild? row11109Orientation.signs box11109_15_gram8_run0 0 0 5 9 (-97309804089542) true = box11109_15_gram8_right := by decide +kernel

private def box11109_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11109_15_gram8_left.bind (run row11109Orientation.signs 12 0x6498849698b58694865495b898b584a5a895849595b898b5))).map Grid.toRows)
private def box11109_15_gram9_run0 : Option (Grid 12) := box11109_15_gram9_run0Rows.map Grid.ofRows
private theorem box11109_15_gram9_run0_eq : (box11109_15_gram8_left.bind (run row11109Orientation.signs 12 0x6498849698b58694865495b898b584a5a895849595b898b5)) = box11109_15_gram9_run0 := by decide +kernel

private theorem box11109_15_gram9_run : box11109_15_gram8_left.bind (run row11109Orientation.signs 12 0x6498849698b58694865495b898b584a5a895849595b898b5) = box11109_15_gram9_run0 :=
  box11109_15_gram9_run0_eq

def box11109_15_gram9 : Tree 12 := .close 12 0x6498849698b58694865495b898b584a5a895849595b898b5
private theorem box11109_15_gram9_checked : box11109_15_gram9.checkToFrom row11109Orientation.signs (fun _ => false) box11109_15_gram8_left = true :=
  Tree.checkToFrom_close_eq box11109_15_gram9_run (by decide +kernel)

private def box11109_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11109_15_gram8_right.bind (run row11109Orientation.signs 6 0x958787a5a895879575a998b5))).map Grid.toRows)
private def box11109_15_gram10_run0 : Option (Grid 12) := box11109_15_gram10_run0Rows.map Grid.ofRows
private theorem box11109_15_gram10_run0_eq : (box11109_15_gram8_right.bind (run row11109Orientation.signs 6 0x958787a5a895879575a998b5)) = box11109_15_gram10_run0 := by decide +kernel

private theorem box11109_15_gram10_run : box11109_15_gram8_right.bind (run row11109Orientation.signs 6 0x958787a5a895879575a998b5) = box11109_15_gram10_run0 :=
  box11109_15_gram10_run0_eq

def box11109_15_gram10 : Tree 12 := .close 6 0x958787a5a895879575a998b5
private theorem box11109_15_gram10_checked : box11109_15_gram10.checkToFrom row11109Orientation.signs (fun _ => false) box11109_15_gram8_right = true :=
  Tree.checkToFrom_close_eq box11109_15_gram10_run (by decide +kernel)

def box11109_15_gram8 : Tree 12 := .split 2 0x75615142 5 9 (-97309804089542) box11109_15_gram9 box11109_15_gram10
private theorem box11109_15_gram8_checked : box11109_15_gram8.checkToFrom row11109Orientation.signs (fun _ => false) box11109_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box11109_15_gram8_run box11109_15_gram8_left_eq box11109_15_gram8_right_eq box11109_15_gram9_checked box11109_15_gram10_checked

def box11109_15_gram4 : Tree 12 := .split 0 0x0 4 5 (72034850037821) box11109_15_gram5 box11109_15_gram8
private theorem box11109_15_gram4_checked : box11109_15_gram4.checkToFrom row11109Orientation.signs (fun _ => false) box11109_15_gram3_left = true :=
  Tree.checkToFrom_split_eq box11109_15_gram4_run box11109_15_gram4_left_eq box11109_15_gram4_right_eq box11109_15_gram5_checked box11109_15_gram8_checked

private def box11109_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11109_15_gram3_right.bind (run row11109Orientation.signs 5 0xa875879575a9759698b5))).map Grid.toRows)
private def box11109_15_gram11_run0 : Option (Grid 12) := box11109_15_gram11_run0Rows.map Grid.ofRows
private theorem box11109_15_gram11_run0_eq : (box11109_15_gram3_right.bind (run row11109Orientation.signs 5 0xa875879575a9759698b5)) = box11109_15_gram11_run0 := by decide +kernel

private theorem box11109_15_gram11_run : box11109_15_gram3_right.bind (run row11109Orientation.signs 5 0xa875879575a9759698b5) = box11109_15_gram11_run0 :=
  box11109_15_gram11_run0_eq

private def box11109_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_15_gram11_run0 0 0 4 5 (72034850037821) false).map Grid.toRows)
private def box11109_15_gram11_left : Option (Grid 12) := box11109_15_gram11_leftRows.map Grid.ofRows
private theorem box11109_15_gram11_left_eq : splitChild? row11109Orientation.signs box11109_15_gram11_run0 0 0 4 5 (72034850037821) false = box11109_15_gram11_left := by decide +kernel

private def box11109_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_15_gram11_run0 0 0 4 5 (72034850037821) true).map Grid.toRows)
private def box11109_15_gram11_right : Option (Grid 12) := box11109_15_gram11_rightRows.map Grid.ofRows
private theorem box11109_15_gram11_right_eq : splitChild? row11109Orientation.signs box11109_15_gram11_run0 0 0 4 5 (72034850037821) true = box11109_15_gram11_right := by decide +kernel

private def box11109_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11109_15_gram11_left.bind (run row11109Orientation.signs 13 0xb6a9b6a5b694a964a6b9b496b695b694a6546597b496b6956594))).map Grid.toRows)
private def box11109_15_gram12_run0 : Option (Grid 12) := box11109_15_gram12_run0Rows.map Grid.ofRows
private theorem box11109_15_gram12_run0_eq : (box11109_15_gram11_left.bind (run row11109Orientation.signs 13 0xb6a9b6a5b694a964a6b9b496b695b694a6546597b496b6956594)) = box11109_15_gram12_run0 := by decide +kernel

private theorem box11109_15_gram12_run : box11109_15_gram11_left.bind (run row11109Orientation.signs 13 0xb6a9b6a5b694a964a6b9b496b695b694a6546597b496b6956594) = box11109_15_gram12_run0 :=
  box11109_15_gram12_run0_eq

def box11109_15_gram12 : Tree 12 := .close 13 0xb6a9b6a5b694a964a6b9b496b695b694a6546597b496b6956594
private theorem box11109_15_gram12_checked : box11109_15_gram12.checkToFrom row11109Orientation.signs (fun _ => false) box11109_15_gram11_left = true :=
  Tree.checkToFrom_close_eq box11109_15_gram12_run (by decide +kernel)

private theorem box11109_15_gram13_run : box11109_15_gram11_right.bind (run row11109Orientation.signs 0 0x0) = box11109_15_gram11_right :=
  run_from_zero row11109Orientation.signs 0 box11109_15_gram11_right

private def box11109_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_15_gram11_right 0 0 5 9 (-52354182665582) false).map Grid.toRows)
private def box11109_15_gram13_left : Option (Grid 12) := box11109_15_gram13_leftRows.map Grid.ofRows
private theorem box11109_15_gram13_left_eq : splitChild? row11109Orientation.signs box11109_15_gram11_right 0 0 5 9 (-52354182665582) false = box11109_15_gram13_left := by decide +kernel

private def box11109_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_15_gram11_right 0 0 5 9 (-52354182665582) true).map Grid.toRows)
private def box11109_15_gram13_right : Option (Grid 12) := box11109_15_gram13_rightRows.map Grid.ofRows
private theorem box11109_15_gram13_right_eq : splitChild? row11109Orientation.signs box11109_15_gram11_right 0 0 5 9 (-52354182665582) true = box11109_15_gram13_right := by decide +kernel

private def box11109_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11109_15_gram13_left.bind (run row11109Orientation.signs 4 0xa985a875759898b5))).map Grid.toRows)
private def box11109_15_gram14_run0 : Option (Grid 12) := box11109_15_gram14_run0Rows.map Grid.ofRows
private theorem box11109_15_gram14_run0_eq : (box11109_15_gram13_left.bind (run row11109Orientation.signs 4 0xa985a875759898b5)) = box11109_15_gram14_run0 := by decide +kernel

private theorem box11109_15_gram14_run : box11109_15_gram13_left.bind (run row11109Orientation.signs 4 0xa985a875759898b5) = box11109_15_gram14_run0 :=
  box11109_15_gram14_run0_eq

def box11109_15_gram14 : Tree 12 := .close 4 0xa985a875759898b5
private theorem box11109_15_gram14_checked : box11109_15_gram14.checkToFrom row11109Orientation.signs (fun _ => false) box11109_15_gram13_left = true :=
  Tree.checkToFrom_close_eq box11109_15_gram14_run (by decide +kernel)

private def box11109_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11109_15_gram13_right.bind (run row11109Orientation.signs 14 0x54b9b4a954a995b8b49698a5a985b694a8b9b49698b598a5b6956594))).map Grid.toRows)
private def box11109_15_gram15_run0 : Option (Grid 12) := box11109_15_gram15_run0Rows.map Grid.ofRows
private theorem box11109_15_gram15_run0_eq : (box11109_15_gram13_right.bind (run row11109Orientation.signs 14 0x54b9b4a954a995b8b49698a5a985b694a8b9b49698b598a5b6956594)) = box11109_15_gram15_run0 := by decide +kernel

private theorem box11109_15_gram15_run : box11109_15_gram13_right.bind (run row11109Orientation.signs 14 0x54b9b4a954a995b8b49698a5a985b694a8b9b49698b598a5b6956594) = box11109_15_gram15_run0 :=
  box11109_15_gram15_run0_eq

def box11109_15_gram15 : Tree 12 := .close 14 0x54b9b4a954a995b8b49698a5a985b694a8b9b49698b598a5b6956594
private theorem box11109_15_gram15_checked : box11109_15_gram15.checkToFrom row11109Orientation.signs (fun _ => false) box11109_15_gram13_right = true :=
  Tree.checkToFrom_close_eq box11109_15_gram15_run (by decide +kernel)

def box11109_15_gram13 : Tree 12 := .split 0 0x0 5 9 (-52354182665582) box11109_15_gram14 box11109_15_gram15
private theorem box11109_15_gram13_checked : box11109_15_gram13.checkToFrom row11109Orientation.signs (fun _ => false) box11109_15_gram11_right = true :=
  Tree.checkToFrom_split_eq box11109_15_gram13_run box11109_15_gram13_left_eq box11109_15_gram13_right_eq box11109_15_gram14_checked box11109_15_gram15_checked

def box11109_15_gram11 : Tree 12 := .split 5 0xa875879575a9759698b5 4 5 (72034850037821) box11109_15_gram12 box11109_15_gram13
private theorem box11109_15_gram11_checked : box11109_15_gram11.checkToFrom row11109Orientation.signs (fun _ => false) box11109_15_gram3_right = true :=
  Tree.checkToFrom_split_eq box11109_15_gram11_run box11109_15_gram11_left_eq box11109_15_gram11_right_eq box11109_15_gram12_checked box11109_15_gram13_checked

def box11109_15_gram3 : Tree 12 := .split 0 0x0 5 9 (-74831993377562) box11109_15_gram4 box11109_15_gram11
private theorem box11109_15_gram3_checked : box11109_15_gram3.checkToFrom row11109Orientation.signs (fun _ => false) box11109_15_gram2_left = true :=
  Tree.checkToFrom_split_eq box11109_15_gram3_run box11109_15_gram3_left_eq box11109_15_gram3_right_eq box11109_15_gram4_checked box11109_15_gram11_checked

private def box11109_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11109_15_gram2_right.bind (run row11109Orientation.signs 1 0x42a5))).map Grid.toRows)
private def box11109_15_gram16_run0 : Option (Grid 12) := box11109_15_gram16_run0Rows.map Grid.ofRows
private theorem box11109_15_gram16_run0_eq : (box11109_15_gram2_right.bind (run row11109Orientation.signs 1 0x42a5)) = box11109_15_gram16_run0 := by decide +kernel

private theorem box11109_15_gram16_run : box11109_15_gram2_right.bind (run row11109Orientation.signs 1 0x42a5) = box11109_15_gram16_run0 :=
  box11109_15_gram16_run0_eq

def box11109_15_gram16 : Tree 12 := .close 1 0x42a5
private theorem box11109_15_gram16_checked : box11109_15_gram16.checkToFrom row11109Orientation.signs (fun _ => false) box11109_15_gram2_right = true :=
  Tree.checkToFrom_close_eq box11109_15_gram16_run (by decide +kernel)

def box11109_15_gram2 : Tree 12 := .split 0 0x0 4 5 (114193328122040) box11109_15_gram3 box11109_15_gram16
private theorem box11109_15_gram2_checked : box11109_15_gram2.checkToFrom row11109Orientation.signs (fun _ => false) box11109_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box11109_15_gram2_run box11109_15_gram2_left_eq box11109_15_gram2_right_eq box11109_15_gram3_checked box11109_15_gram16_checked

def box11109_15_gram0 : Tree 12 := .split 6 0xa697b38593a48452a3425342 5 9 (-119787614801521) box11109_15_gram1 box11109_15_gram2
private theorem box11109_15_gram0_checked : box11109_15_gram0.checkToFrom row11109Orientation.signs (fun _ => false) box11109_15_start = true :=
  Tree.checkToFrom_split_eq box11109_15_gram0_run box11109_15_gram0_left_eq box11109_15_gram0_right_eq box11109_15_gram1_checked box11109_15_gram2_checked

def box11109_15 : CoherenceTree 12 := .box box11109_15_gram0

theorem box11109_15_checked : box11109_15.withAngles row11109Pattern row11109Orientation.signs row11109Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11109Pattern) (s := row11109Orientation.signs) (cuts := row11109Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box11109_15_gram0)
    box11109_15_start_eq box11109_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
