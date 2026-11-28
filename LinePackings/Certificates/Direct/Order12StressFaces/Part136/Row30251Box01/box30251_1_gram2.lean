module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Box01.Bounds

/-! # Gram checks for row 30251 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30251_1_gram2_run : box30251_1_gram1_left.bind (run row30251Orientation.signs 0 0x0) = box30251_1_gram1_left :=
  run_from_zero row30251Orientation.signs 0 box30251_1_gram1_left

private def box30251_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_1_gram1_left 0 0 3 10 (-109603744591010) false).map Grid.toRows)
private def box30251_1_gram2_left : Option (Grid 12) := box30251_1_gram2_leftRows.map Grid.ofRows
private theorem box30251_1_gram2_left_eq : splitChild? row30251Orientation.signs box30251_1_gram1_left 0 0 3 10 (-109603744591010) false = box30251_1_gram2_left := by decide +kernel

private def box30251_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_1_gram1_left 0 0 3 10 (-109603744591010) true).map Grid.toRows)
private def box30251_1_gram2_right : Option (Grid 12) := box30251_1_gram2_rightRows.map Grid.ofRows
private theorem box30251_1_gram2_right_eq : splitChild? row30251Orientation.signs box30251_1_gram1_left 0 0 3 10 (-109603744591010) true = box30251_1_gram2_right := by decide +kernel

private theorem box30251_1_gram3_run : box30251_1_gram2_left.bind (run row30251Orientation.signs 0 0x0) = box30251_1_gram2_left :=
  run_from_zero row30251Orientation.signs 0 box30251_1_gram2_left

private def box30251_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_1_gram2_left 0 0 0 5 (62142239410324) false).map Grid.toRows)
private def box30251_1_gram3_left : Option (Grid 12) := box30251_1_gram3_leftRows.map Grid.ofRows
private theorem box30251_1_gram3_left_eq : splitChild? row30251Orientation.signs box30251_1_gram2_left 0 0 0 5 (62142239410324) false = box30251_1_gram3_left := by decide +kernel

private def box30251_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_1_gram2_left 0 0 0 5 (62142239410324) true).map Grid.toRows)
private def box30251_1_gram3_right : Option (Grid 12) := box30251_1_gram3_rightRows.map Grid.ofRows
private theorem box30251_1_gram3_right_eq : splitChild? row30251Orientation.signs box30251_1_gram2_left 0 0 0 5 (62142239410324) true = box30251_1_gram3_right := by decide +kernel

private def box30251_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_1_gram3_left.bind (run row30251Orientation.signs 32 0x10a5a1656153a0626530612053a7a186a673a85260327681a651a051502132502150753071306520612053a7a18671a58265a6738753a6526032536150217650325031502150753065306120a186a673a65260325021765032502150653060325021325021506120605350212150))).map Grid.toRows)
private def box30251_1_gram4_run0 : Option (Grid 12) := box30251_1_gram4_run0Rows.map Grid.ofRows
private theorem box30251_1_gram4_run0_eq : (box30251_1_gram3_left.bind (run row30251Orientation.signs 32 0x10a5a1656153a0626530612053a7a186a673a85260327681a651a051502132502150753071306520612053a7a18671a58265a6738753a6526032536150217650325031502150753065306120a186a673a65260325021765032502150653060325021325021506120605350212150)) = box30251_1_gram4_run0 := by decide +kernel

private def box30251_1_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_1_gram4_run0.bind (run row30251Orientation.signs 23 0x10a5a1656153a0626530612053a7a186a673a85260327681a651a051502132502150753071306520612053a7a186))).map Grid.toRows)
private def box30251_1_gram4_run32 : Option (Grid 12) := box30251_1_gram4_run32Rows.map Grid.ofRows
private theorem box30251_1_gram4_run32_eq : (box30251_1_gram4_run0.bind (run row30251Orientation.signs 23 0x10a5a1656153a0626530612053a7a186a673a85260327681a651a051502132502150753071306520612053a7a186)) = box30251_1_gram4_run32 := by decide +kernel

private theorem box30251_1_gram4_run : box30251_1_gram3_left.bind (run row30251Orientation.signs 55 0x10a5a1656153a0626530612053a7a186a673a85260327681a651a051502132502150753071306520612053a7a18671a58265a6738753a6526032536150217650325031502150753065306120a186a673a65260325021765032502150653060325021325021506120605350212150) = box30251_1_gram4_run32 :=
  run_from_eq row30251Orientation.signs 32 23 0x10a5a1656153a0626530612053a7a186a673a85260327681a651a051502132502150753071306520612053a7a18671a58265a6738753a6526032536150217650325031502150753065306120a186a673a65260325021765032502150653060325021325021506120605350212150 box30251_1_gram4_run0_eq (box30251_1_gram4_run32_eq)

def box30251_1_gram4 : Tree 12 := .close 55 0x10a5a1656153a0626530612053a7a186a673a85260327681a651a051502132502150753071306520612053a7a18671a58265a6738753a6526032536150217650325031502150753065306120a186a673a65260325021765032502150653060325021325021506120605350212150
private theorem box30251_1_gram4_checked : box30251_1_gram4.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_gram3_left = true :=
  Tree.checkToFrom_close_eq box30251_1_gram4_run (by decide +kernel)

private def box30251_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_1_gram3_right.bind (run row30251Orientation.signs 7 0x605353a7753053a7753053a77530))).map Grid.toRows)
private def box30251_1_gram5_run0 : Option (Grid 12) := box30251_1_gram5_run0Rows.map Grid.ofRows
private theorem box30251_1_gram5_run0_eq : (box30251_1_gram3_right.bind (run row30251Orientation.signs 7 0x605353a7753053a7753053a77530)) = box30251_1_gram5_run0 := by decide +kernel

private theorem box30251_1_gram5_run : box30251_1_gram3_right.bind (run row30251Orientation.signs 7 0x605353a7753053a7753053a77530) = box30251_1_gram5_run0 :=
  box30251_1_gram5_run0_eq

def box30251_1_gram5 : Tree 12 := .close 7 0x605353a7753053a7753053a77530
private theorem box30251_1_gram5_checked : box30251_1_gram5.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_gram3_right = true :=
  Tree.checkToFrom_close_eq box30251_1_gram5_run (by decide +kernel)

def box30251_1_gram3 : Tree 12 := .split 0 0x0 0 5 (62142239410324) box30251_1_gram4 box30251_1_gram5
private theorem box30251_1_gram3_checked : box30251_1_gram3.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_gram2_left = true :=
  Tree.checkToFrom_split_eq box30251_1_gram3_run box30251_1_gram3_left_eq box30251_1_gram3_right_eq box30251_1_gram4_checked box30251_1_gram5_checked

private def box30251_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_1_gram2_right.bind (run row30251Orientation.signs 20 0xa6817681536171a5a65165317130a186316575a3a8538753a6536153a652536165316120603232a5))).map Grid.toRows)
private def box30251_1_gram6_run0 : Option (Grid 12) := box30251_1_gram6_run0Rows.map Grid.ofRows
private theorem box30251_1_gram6_run0_eq : (box30251_1_gram2_right.bind (run row30251Orientation.signs 20 0xa6817681536171a5a65165317130a186316575a3a8538753a6536153a652536165316120603232a5)) = box30251_1_gram6_run0 := by decide +kernel

private theorem box30251_1_gram6_run : box30251_1_gram2_right.bind (run row30251Orientation.signs 20 0xa6817681536171a5a65165317130a186316575a3a8538753a6536153a652536165316120603232a5) = box30251_1_gram6_run0 :=
  box30251_1_gram6_run0_eq

private def box30251_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_1_gram6_run0 0 0 3 10 (-62142239410325) false).map Grid.toRows)
private def box30251_1_gram6_left : Option (Grid 12) := box30251_1_gram6_leftRows.map Grid.ofRows
private theorem box30251_1_gram6_left_eq : splitChild? row30251Orientation.signs box30251_1_gram6_run0 0 0 3 10 (-62142239410325) false = box30251_1_gram6_left := by decide +kernel

private def box30251_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_1_gram6_run0 0 0 3 10 (-62142239410325) true).map Grid.toRows)
private def box30251_1_gram6_right : Option (Grid 12) := box30251_1_gram6_rightRows.map Grid.ofRows
private theorem box30251_1_gram6_right_eq : splitChild? row30251Orientation.signs box30251_1_gram6_run0 0 0 3 10 (-62142239410325) true = box30251_1_gram6_right := by decide +kernel

private def box30251_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_1_gram6_left.bind (run row30251Orientation.signs 3 0x81a6a673a853))).map Grid.toRows)
private def box30251_1_gram7_run0 : Option (Grid 12) := box30251_1_gram7_run0Rows.map Grid.ofRows
private theorem box30251_1_gram7_run0_eq : (box30251_1_gram6_left.bind (run row30251Orientation.signs 3 0x81a6a673a853)) = box30251_1_gram7_run0 := by decide +kernel

private theorem box30251_1_gram7_run : box30251_1_gram6_left.bind (run row30251Orientation.signs 3 0x81a6a673a853) = box30251_1_gram7_run0 :=
  box30251_1_gram7_run0_eq

def box30251_1_gram7 : Tree 12 := .close 3 0x81a6a673a853
private theorem box30251_1_gram7_checked : box30251_1_gram7.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_gram6_left = true :=
  Tree.checkToFrom_close_eq box30251_1_gram7_run (by decide +kernel)

private def box30251_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_1_gram6_right.bind (run row30251Orientation.signs 2 0x632032a5))).map Grid.toRows)
private def box30251_1_gram8_run0 : Option (Grid 12) := box30251_1_gram8_run0Rows.map Grid.ofRows
private theorem box30251_1_gram8_run0_eq : (box30251_1_gram6_right.bind (run row30251Orientation.signs 2 0x632032a5)) = box30251_1_gram8_run0 := by decide +kernel

private theorem box30251_1_gram8_run : box30251_1_gram6_right.bind (run row30251Orientation.signs 2 0x632032a5) = box30251_1_gram8_run0 :=
  box30251_1_gram8_run0_eq

def box30251_1_gram8 : Tree 12 := .close 2 0x632032a5
private theorem box30251_1_gram8_checked : box30251_1_gram8.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_gram6_right = true :=
  Tree.checkToFrom_close_eq box30251_1_gram8_run (by decide +kernel)

def box30251_1_gram6 : Tree 12 := .split 20 0xa6817681536171a5a65165317130a186316575a3a8538753a6536153a652536165316120603232a5 3 10 (-62142239410325) box30251_1_gram7 box30251_1_gram8
private theorem box30251_1_gram6_checked : box30251_1_gram6.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box30251_1_gram6_run box30251_1_gram6_left_eq box30251_1_gram6_right_eq box30251_1_gram7_checked box30251_1_gram8_checked

def box30251_1_gram2 : Tree 12 := .split 0 0x0 3 10 (-109603744591010) box30251_1_gram3 box30251_1_gram6
theorem box30251_1_gram2_checked : box30251_1_gram2.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box30251_1_gram2_run box30251_1_gram2_left_eq box30251_1_gram2_right_eq box30251_1_gram3_checked box30251_1_gram6_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
