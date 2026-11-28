module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12129Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12129Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12129 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12129_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12129Pattern row12129Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box12129_4_start : Option (Grid 12) := box12129_4_startRows.map Grid.ofRows
private theorem box12129_4_start_eq : (some (angleStart row12129Pattern row12129Cuts (205265626766245, 205635062673177))) = box12129_4_start := by decide +kernel

private def box12129_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12129_4_start.bind (run row12129Orientation.signs 14 0x97212130321091a4a19461942130321091a4a19491a4a6b7a1b7b173))).map Grid.toRows)
private def box12129_4_gram0_run0 : Option (Grid 12) := box12129_4_gram0_run0Rows.map Grid.ofRows
private theorem box12129_4_gram0_run0_eq : (box12129_4_start.bind (run row12129Orientation.signs 14 0x97212130321091a4a19461942130321091a4a19491a4a6b7a1b7b173)) = box12129_4_gram0_run0 := by decide +kernel

private theorem box12129_4_gram0_run : box12129_4_start.bind (run row12129Orientation.signs 14 0x97212130321091a4a19461942130321091a4a19491a4a6b7a1b7b173) = box12129_4_gram0_run0 :=
  box12129_4_gram0_run0_eq

private def box12129_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_4_gram0_run0 0 0 3 4 (111770001300543) false).map Grid.toRows)
private def box12129_4_gram0_left : Option (Grid 12) := box12129_4_gram0_leftRows.map Grid.ofRows
private theorem box12129_4_gram0_left_eq : splitChild? row12129Orientation.signs box12129_4_gram0_run0 0 0 3 4 (111770001300543) false = box12129_4_gram0_left := by decide +kernel

private def box12129_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_4_gram0_run0 0 0 3 4 (111770001300543) true).map Grid.toRows)
private def box12129_4_gram0_right : Option (Grid 12) := box12129_4_gram0_rightRows.map Grid.ofRows
private theorem box12129_4_gram0_right_eq : splitChild? row12129Orientation.signs box12129_4_gram0_run0 0 0 3 4 (111770001300543) true = box12129_4_gram0_right := by decide +kernel

private theorem box12129_4_gram1_run : box12129_4_gram0_left.bind (run row12129Orientation.signs 0 0x0) = box12129_4_gram0_left :=
  run_from_zero row12129Orientation.signs 0 box12129_4_gram0_left

private def box12129_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_4_gram0_left 0 0 3 10 (-111770001300544) false).map Grid.toRows)
private def box12129_4_gram1_left : Option (Grid 12) := box12129_4_gram1_leftRows.map Grid.ofRows
private theorem box12129_4_gram1_left_eq : splitChild? row12129Orientation.signs box12129_4_gram0_left 0 0 3 10 (-111770001300544) false = box12129_4_gram1_left := by decide +kernel

private def box12129_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_4_gram0_left 0 0 3 10 (-111770001300544) true).map Grid.toRows)
private def box12129_4_gram1_right : Option (Grid 12) := box12129_4_gram1_rightRows.map Grid.ofRows
private theorem box12129_4_gram1_right_eq : splitChild? row12129Orientation.signs box12129_4_gram0_left 0 0 3 10 (-111770001300544) true = box12129_4_gram1_right := by decide +kernel

private def box12129_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12129_4_gram1_left.bind (run row12129Orientation.signs 1 0x63a7))).map Grid.toRows)
private def box12129_4_gram2_run0 : Option (Grid 12) := box12129_4_gram2_run0Rows.map Grid.ofRows
private theorem box12129_4_gram2_run0_eq : (box12129_4_gram1_left.bind (run row12129Orientation.signs 1 0x63a7)) = box12129_4_gram2_run0 := by decide +kernel

private theorem box12129_4_gram2_run : box12129_4_gram1_left.bind (run row12129Orientation.signs 1 0x63a7) = box12129_4_gram2_run0 :=
  box12129_4_gram2_run0_eq

private def box12129_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_4_gram2_run0 0 0 3 4 (64837470614226) false).map Grid.toRows)
private def box12129_4_gram2_left : Option (Grid 12) := box12129_4_gram2_leftRows.map Grid.ofRows
private theorem box12129_4_gram2_left_eq : splitChild? row12129Orientation.signs box12129_4_gram2_run0 0 0 3 4 (64837470614226) false = box12129_4_gram2_left := by decide +kernel

private def box12129_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_4_gram2_run0 0 0 3 4 (64837470614226) true).map Grid.toRows)
private def box12129_4_gram2_right : Option (Grid 12) := box12129_4_gram2_rightRows.map Grid.ofRows
private theorem box12129_4_gram2_right_eq : splitChild? row12129Orientation.signs box12129_4_gram2_run0 0 0 3 4 (64837470614226) true = box12129_4_gram2_right := by decide +kernel

private def box12129_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12129_4_gram2_left.bind (run row12129Orientation.signs 6 0x743040737063604363744031))).map Grid.toRows)
private def box12129_4_gram3_run0 : Option (Grid 12) := box12129_4_gram3_run0Rows.map Grid.ofRows
private theorem box12129_4_gram3_run0_eq : (box12129_4_gram2_left.bind (run row12129Orientation.signs 6 0x743040737063604363744031)) = box12129_4_gram3_run0 := by decide +kernel

private theorem box12129_4_gram3_run : box12129_4_gram2_left.bind (run row12129Orientation.signs 6 0x743040737063604363744031) = box12129_4_gram3_run0 :=
  box12129_4_gram3_run0_eq

def box12129_4_gram3 : Tree 12 := .close 6 0x743040737063604363744031
private theorem box12129_4_gram3_checked : box12129_4_gram3.checkToFrom row12129Orientation.signs (fun _ => false) box12129_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box12129_4_gram3_run (by decide +kernel)

private def box12129_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12129_4_gram2_right.bind (run row12129Orientation.signs 4 0x7064607370434031))).map Grid.toRows)
private def box12129_4_gram4_run0 : Option (Grid 12) := box12129_4_gram4_run0Rows.map Grid.ofRows
private theorem box12129_4_gram4_run0_eq : (box12129_4_gram2_right.bind (run row12129Orientation.signs 4 0x7064607370434031)) = box12129_4_gram4_run0 := by decide +kernel

private theorem box12129_4_gram4_run : box12129_4_gram2_right.bind (run row12129Orientation.signs 4 0x7064607370434031) = box12129_4_gram4_run0 :=
  box12129_4_gram4_run0_eq

def box12129_4_gram4 : Tree 12 := .close 4 0x7064607370434031
private theorem box12129_4_gram4_checked : box12129_4_gram4.checkToFrom row12129Orientation.signs (fun _ => false) box12129_4_gram2_right = true :=
  Tree.checkToFrom_close_eq box12129_4_gram4_run (by decide +kernel)

def box12129_4_gram2 : Tree 12 := .split 1 0x63a7 3 4 (64837470614226) box12129_4_gram3 box12129_4_gram4
private theorem box12129_4_gram2_checked : box12129_4_gram2.checkToFrom row12129Orientation.signs (fun _ => false) box12129_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box12129_4_gram2_run box12129_4_gram2_left_eq box12129_4_gram2_right_eq box12129_4_gram3_checked box12129_4_gram4_checked

private theorem box12129_4_gram5_run : box12129_4_gram1_right.bind (run row12129Orientation.signs 0 0x0) = box12129_4_gram1_right :=
  run_from_zero row12129Orientation.signs 0 box12129_4_gram1_right

private def box12129_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_4_gram1_right 0 0 3 10 (-64837470614227) false).map Grid.toRows)
private def box12129_4_gram5_left : Option (Grid 12) := box12129_4_gram5_leftRows.map Grid.ofRows
private theorem box12129_4_gram5_left_eq : splitChild? row12129Orientation.signs box12129_4_gram1_right 0 0 3 10 (-64837470614227) false = box12129_4_gram5_left := by decide +kernel

private def box12129_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_4_gram1_right 0 0 3 10 (-64837470614227) true).map Grid.toRows)
private def box12129_4_gram5_right : Option (Grid 12) := box12129_4_gram5_rightRows.map Grid.ofRows
private theorem box12129_4_gram5_right_eq : splitChild? row12129Orientation.signs box12129_4_gram1_right 0 0 3 10 (-64837470614227) true = box12129_4_gram5_right := by decide +kernel

private def box12129_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12129_4_gram5_left.bind (run row12129Orientation.signs 3 0x637493a763a7))).map Grid.toRows)
private def box12129_4_gram6_run0 : Option (Grid 12) := box12129_4_gram6_run0Rows.map Grid.ofRows
private theorem box12129_4_gram6_run0_eq : (box12129_4_gram5_left.bind (run row12129Orientation.signs 3 0x637493a763a7)) = box12129_4_gram6_run0 := by decide +kernel

private theorem box12129_4_gram6_run : box12129_4_gram5_left.bind (run row12129Orientation.signs 3 0x637493a763a7) = box12129_4_gram6_run0 :=
  box12129_4_gram6_run0_eq

private def box12129_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_4_gram6_run0 0 0 3 4 (64837470614226) false).map Grid.toRows)
private def box12129_4_gram6_left : Option (Grid 12) := box12129_4_gram6_leftRows.map Grid.ofRows
private theorem box12129_4_gram6_left_eq : splitChild? row12129Orientation.signs box12129_4_gram6_run0 0 0 3 4 (64837470614226) false = box12129_4_gram6_left := by decide +kernel

private def box12129_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_4_gram6_run0 0 0 3 4 (64837470614226) true).map Grid.toRows)
private def box12129_4_gram6_right : Option (Grid 12) := box12129_4_gram6_rightRows.map Grid.ofRows
private theorem box12129_4_gram6_right_eq : splitChild? row12129Orientation.signs box12129_4_gram6_run0 0 0 3 4 (64837470614226) true = box12129_4_gram6_right := by decide +kernel

private def box12129_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12129_4_gram6_left.bind (run row12129Orientation.signs 9 0xa19691a4a19461746173a643914393a46374))).map Grid.toRows)
private def box12129_4_gram7_run0 : Option (Grid 12) := box12129_4_gram7_run0Rows.map Grid.ofRows
private theorem box12129_4_gram7_run0_eq : (box12129_4_gram6_left.bind (run row12129Orientation.signs 9 0xa19691a4a19461746173a643914393a46374)) = box12129_4_gram7_run0 := by decide +kernel

private theorem box12129_4_gram7_run : box12129_4_gram6_left.bind (run row12129Orientation.signs 9 0xa19691a4a19461746173a643914393a46374) = box12129_4_gram7_run0 :=
  box12129_4_gram7_run0_eq

def box12129_4_gram7 : Tree 12 := .close 9 0xa19691a4a19461746173a643914393a46374
private theorem box12129_4_gram7_checked : box12129_4_gram7.checkToFrom row12129Orientation.signs (fun _ => false) box12129_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box12129_4_gram7_run (by decide +kernel)

private def box12129_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12129_4_gram6_right.bind (run row12129Orientation.signs 5 0x70646073704360434031))).map Grid.toRows)
private def box12129_4_gram8_run0 : Option (Grid 12) := box12129_4_gram8_run0Rows.map Grid.ofRows
private theorem box12129_4_gram8_run0_eq : (box12129_4_gram6_right.bind (run row12129Orientation.signs 5 0x70646073704360434031)) = box12129_4_gram8_run0 := by decide +kernel

private theorem box12129_4_gram8_run : box12129_4_gram6_right.bind (run row12129Orientation.signs 5 0x70646073704360434031) = box12129_4_gram8_run0 :=
  box12129_4_gram8_run0_eq

def box12129_4_gram8 : Tree 12 := .close 5 0x70646073704360434031
private theorem box12129_4_gram8_checked : box12129_4_gram8.checkToFrom row12129Orientation.signs (fun _ => false) box12129_4_gram6_right = true :=
  Tree.checkToFrom_close_eq box12129_4_gram8_run (by decide +kernel)

def box12129_4_gram6 : Tree 12 := .split 3 0x637493a763a7 3 4 (64837470614226) box12129_4_gram7 box12129_4_gram8
private theorem box12129_4_gram6_checked : box12129_4_gram6.checkToFrom row12129Orientation.signs (fun _ => false) box12129_4_gram5_left = true :=
  Tree.checkToFrom_split_eq box12129_4_gram6_run box12129_4_gram6_left_eq box12129_4_gram6_right_eq box12129_4_gram7_checked box12129_4_gram8_checked

private theorem box12129_4_gram9_run : box12129_4_gram5_right.bind (run row12129Orientation.signs 0 0x0) = box12129_4_gram5_right :=
  run_from_zero row12129Orientation.signs 0 box12129_4_gram5_right

private def box12129_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_4_gram5_right 0 0 3 4 (64837470614226) false).map Grid.toRows)
private def box12129_4_gram9_left : Option (Grid 12) := box12129_4_gram9_leftRows.map Grid.ofRows
private theorem box12129_4_gram9_left_eq : splitChild? row12129Orientation.signs box12129_4_gram5_right 0 0 3 4 (64837470614226) false = box12129_4_gram9_left := by decide +kernel

private def box12129_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_4_gram5_right 0 0 3 4 (64837470614226) true).map Grid.toRows)
private def box12129_4_gram9_right : Option (Grid 12) := box12129_4_gram9_rightRows.map Grid.ofRows
private theorem box12129_4_gram9_right_eq : splitChild? row12129Orientation.signs box12129_4_gram5_right 0 0 3 4 (64837470614226) true = box12129_4_gram9_right := by decide +kernel

private def box12129_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12129_4_gram9_left.bind (run row12129Orientation.signs 6 0x61a9a19661746173a6436374))).map Grid.toRows)
private def box12129_4_gram10_run0 : Option (Grid 12) := box12129_4_gram10_run0Rows.map Grid.ofRows
private theorem box12129_4_gram10_run0_eq : (box12129_4_gram9_left.bind (run row12129Orientation.signs 6 0x61a9a19661746173a6436374)) = box12129_4_gram10_run0 := by decide +kernel

private theorem box12129_4_gram10_run : box12129_4_gram9_left.bind (run row12129Orientation.signs 6 0x61a9a19661746173a6436374) = box12129_4_gram10_run0 :=
  box12129_4_gram10_run0_eq

def box12129_4_gram10 : Tree 12 := .close 6 0x61a9a19661746173a6436374
private theorem box12129_4_gram10_checked : box12129_4_gram10.checkToFrom row12129Orientation.signs (fun _ => false) box12129_4_gram9_left = true :=
  Tree.checkToFrom_close_eq box12129_4_gram10_run (by decide +kernel)

private def box12129_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12129_4_gram9_right.bind (run row12129Orientation.signs 9 0x40b7b09690a46074b073a0737043a0414031))).map Grid.toRows)
private def box12129_4_gram11_run0 : Option (Grid 12) := box12129_4_gram11_run0Rows.map Grid.ofRows
private theorem box12129_4_gram11_run0_eq : (box12129_4_gram9_right.bind (run row12129Orientation.signs 9 0x40b7b09690a46074b073a0737043a0414031)) = box12129_4_gram11_run0 := by decide +kernel

private theorem box12129_4_gram11_run : box12129_4_gram9_right.bind (run row12129Orientation.signs 9 0x40b7b09690a46074b073a0737043a0414031) = box12129_4_gram11_run0 :=
  box12129_4_gram11_run0_eq

def box12129_4_gram11 : Tree 12 := .close 9 0x40b7b09690a46074b073a0737043a0414031
private theorem box12129_4_gram11_checked : box12129_4_gram11.checkToFrom row12129Orientation.signs (fun _ => false) box12129_4_gram9_right = true :=
  Tree.checkToFrom_close_eq box12129_4_gram11_run (by decide +kernel)

def box12129_4_gram9 : Tree 12 := .split 0 0x0 3 4 (64837470614226) box12129_4_gram10 box12129_4_gram11
private theorem box12129_4_gram9_checked : box12129_4_gram9.checkToFrom row12129Orientation.signs (fun _ => false) box12129_4_gram5_right = true :=
  Tree.checkToFrom_split_eq box12129_4_gram9_run box12129_4_gram9_left_eq box12129_4_gram9_right_eq box12129_4_gram10_checked box12129_4_gram11_checked

def box12129_4_gram5 : Tree 12 := .split 0 0x0 3 10 (-64837470614227) box12129_4_gram6 box12129_4_gram9
private theorem box12129_4_gram5_checked : box12129_4_gram5.checkToFrom row12129Orientation.signs (fun _ => false) box12129_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box12129_4_gram5_run box12129_4_gram5_left_eq box12129_4_gram5_right_eq box12129_4_gram6_checked box12129_4_gram9_checked

def box12129_4_gram1 : Tree 12 := .split 0 0x0 3 10 (-111770001300544) box12129_4_gram2 box12129_4_gram5
private theorem box12129_4_gram1_checked : box12129_4_gram1.checkToFrom row12129Orientation.signs (fun _ => false) box12129_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box12129_4_gram1_run box12129_4_gram1_left_eq box12129_4_gram1_right_eq box12129_4_gram2_checked box12129_4_gram5_checked

private def box12129_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12129_4_gram0_right.bind (run row12129Orientation.signs 1 0x3041))).map Grid.toRows)
private def box12129_4_gram12_run0 : Option (Grid 12) := box12129_4_gram12_run0Rows.map Grid.ofRows
private theorem box12129_4_gram12_run0_eq : (box12129_4_gram0_right.bind (run row12129Orientation.signs 1 0x3041)) = box12129_4_gram12_run0 := by decide +kernel

private theorem box12129_4_gram12_run : box12129_4_gram0_right.bind (run row12129Orientation.signs 1 0x3041) = box12129_4_gram12_run0 :=
  box12129_4_gram12_run0_eq

def box12129_4_gram12 : Tree 12 := .close 1 0x3041
private theorem box12129_4_gram12_checked : box12129_4_gram12.checkToFrom row12129Orientation.signs (fun _ => false) box12129_4_gram0_right = true :=
  Tree.checkToFrom_close_eq box12129_4_gram12_run (by decide +kernel)

def box12129_4_gram0 : Tree 12 := .split 14 0x97212130321091a4a19461942130321091a4a19491a4a6b7a1b7b173 3 4 (111770001300543) box12129_4_gram1 box12129_4_gram12
private theorem box12129_4_gram0_checked : box12129_4_gram0.checkToFrom row12129Orientation.signs (fun _ => false) box12129_4_start = true :=
  Tree.checkToFrom_split_eq box12129_4_gram0_run box12129_4_gram0_left_eq box12129_4_gram0_right_eq box12129_4_gram1_checked box12129_4_gram12_checked

def box12129_4 : CoherenceTree 12 := .box box12129_4_gram0

theorem box12129_4_checked : box12129_4.withAngles row12129Pattern row12129Orientation.signs row12129Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12129Pattern) (s := row12129Orientation.signs) (cuts := row12129Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box12129_4_gram0)
    box12129_4_start_eq box12129_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
