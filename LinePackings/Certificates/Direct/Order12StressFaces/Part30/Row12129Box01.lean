module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12129Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12129Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12129 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12129_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12129Pattern row12129Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box12129_1_start : Option (Grid 12) := box12129_1_startRows.map Grid.ofRows
private theorem box12129_1_start_eq : (some (angleStart row12129Pattern row12129Cuts (204157319045446, 204526754952379))) = box12129_1_start := by decide +kernel

private def box12129_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12129_1_start.bind (run row12129Orientation.signs 19 0x6194972191a4a19491a4a1942130321091a4a1942130321091a4a19421303210a6b7a1b7b173))).map Grid.toRows)
private def box12129_1_gram0_run0 : Option (Grid 12) := box12129_1_gram0_run0Rows.map Grid.ofRows
private theorem box12129_1_gram0_run0_eq : (box12129_1_start.bind (run row12129Orientation.signs 19 0x6194972191a4a19491a4a1942130321091a4a1942130321091a4a19421303210a6b7a1b7b173)) = box12129_1_gram0_run0 := by decide +kernel

private theorem box12129_1_gram0_run : box12129_1_start.bind (run row12129Orientation.signs 19 0x6194972191a4a19491a4a1942130321091a4a1942130321091a4a19421303210a6b7a1b7b173) = box12129_1_gram0_run0 :=
  box12129_1_gram0_run0_eq

private def box12129_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_1_gram0_run0 0 0 3 4 (109603744591009) false).map Grid.toRows)
private def box12129_1_gram0_left : Option (Grid 12) := box12129_1_gram0_leftRows.map Grid.ofRows
private theorem box12129_1_gram0_left_eq : splitChild? row12129Orientation.signs box12129_1_gram0_run0 0 0 3 4 (109603744591009) false = box12129_1_gram0_left := by decide +kernel

private def box12129_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_1_gram0_run0 0 0 3 4 (109603744591009) true).map Grid.toRows)
private def box12129_1_gram0_right : Option (Grid 12) := box12129_1_gram0_rightRows.map Grid.ofRows
private theorem box12129_1_gram0_right_eq : splitChild? row12129Orientation.signs box12129_1_gram0_run0 0 0 3 4 (109603744591009) true = box12129_1_gram0_right := by decide +kernel

private theorem box12129_1_gram1_run : box12129_1_gram0_left.bind (run row12129Orientation.signs 0 0x0) = box12129_1_gram0_left :=
  run_from_zero row12129Orientation.signs 0 box12129_1_gram0_left

private def box12129_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_1_gram0_left 0 0 3 10 (-109603744591010) false).map Grid.toRows)
private def box12129_1_gram1_left : Option (Grid 12) := box12129_1_gram1_leftRows.map Grid.ofRows
private theorem box12129_1_gram1_left_eq : splitChild? row12129Orientation.signs box12129_1_gram0_left 0 0 3 10 (-109603744591010) false = box12129_1_gram1_left := by decide +kernel

private def box12129_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_1_gram0_left 0 0 3 10 (-109603744591010) true).map Grid.toRows)
private def box12129_1_gram1_right : Option (Grid 12) := box12129_1_gram1_rightRows.map Grid.ofRows
private theorem box12129_1_gram1_right_eq : splitChild? row12129Orientation.signs box12129_1_gram0_left 0 0 3 10 (-109603744591010) true = box12129_1_gram1_right := by decide +kernel

private def box12129_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12129_1_gram1_left.bind (run row12129Orientation.signs 15 0x91a79176a194619497a2a2917291917691a4a194617391766374617363a7))).map Grid.toRows)
private def box12129_1_gram2_run0 : Option (Grid 12) := box12129_1_gram2_run0Rows.map Grid.ofRows
private theorem box12129_1_gram2_run0_eq : (box12129_1_gram1_left.bind (run row12129Orientation.signs 15 0x91a79176a194619497a2a2917291917691a4a194617391766374617363a7)) = box12129_1_gram2_run0 := by decide +kernel

private theorem box12129_1_gram2_run : box12129_1_gram1_left.bind (run row12129Orientation.signs 15 0x91a79176a194619497a2a2917291917691a4a194617391766374617363a7) = box12129_1_gram2_run0 :=
  box12129_1_gram2_run0_eq

def box12129_1_gram2 : Tree 12 := .close 15 0x91a79176a194619497a2a2917291917691a4a194617391766374617363a7
private theorem box12129_1_gram2_checked : box12129_1_gram2.checkToFrom row12129Orientation.signs (fun _ => false) box12129_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box12129_1_gram2_run (by decide +kernel)

private theorem box12129_1_gram3_run : box12129_1_gram1_right.bind (run row12129Orientation.signs 0 0x0) = box12129_1_gram1_right :=
  run_from_zero row12129Orientation.signs 0 box12129_1_gram1_right

private def box12129_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_1_gram1_right 0 0 3 10 (-62142239410325) false).map Grid.toRows)
private def box12129_1_gram3_left : Option (Grid 12) := box12129_1_gram3_leftRows.map Grid.ofRows
private theorem box12129_1_gram3_left_eq : splitChild? row12129Orientation.signs box12129_1_gram1_right 0 0 3 10 (-62142239410325) false = box12129_1_gram3_left := by decide +kernel

private def box12129_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_1_gram1_right 0 0 3 10 (-62142239410325) true).map Grid.toRows)
private def box12129_1_gram3_right : Option (Grid 12) := box12129_1_gram3_rightRows.map Grid.ofRows
private theorem box12129_1_gram3_right_eq : splitChild? row12129Orientation.signs box12129_1_gram1_right 0 0 3 10 (-62142239410325) true = box12129_1_gram3_right := by decide +kernel

private def box12129_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12129_1_gram3_left.bind (run row12129Orientation.signs 9 0x746161a991a791a4a19491766173637463a7))).map Grid.toRows)
private def box12129_1_gram4_run0 : Option (Grid 12) := box12129_1_gram4_run0Rows.map Grid.ofRows
private theorem box12129_1_gram4_run0_eq : (box12129_1_gram3_left.bind (run row12129Orientation.signs 9 0x746161a991a791a4a19491766173637463a7)) = box12129_1_gram4_run0 := by decide +kernel

private theorem box12129_1_gram4_run : box12129_1_gram3_left.bind (run row12129Orientation.signs 9 0x746161a991a791a4a19491766173637463a7) = box12129_1_gram4_run0 :=
  box12129_1_gram4_run0_eq

def box12129_1_gram4 : Tree 12 := .close 9 0x746161a991a791a4a19491766173637463a7
private theorem box12129_1_gram4_checked : box12129_1_gram4.checkToFrom row12129Orientation.signs (fun _ => false) box12129_1_gram3_left = true :=
  Tree.checkToFrom_close_eq box12129_1_gram4_run (by decide +kernel)

private def box12129_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12129_1_gram3_right.bind (run row12129Orientation.signs 1 0x93a7))).map Grid.toRows)
private def box12129_1_gram5_run0 : Option (Grid 12) := box12129_1_gram5_run0Rows.map Grid.ofRows
private theorem box12129_1_gram5_run0_eq : (box12129_1_gram3_right.bind (run row12129Orientation.signs 1 0x93a7)) = box12129_1_gram5_run0 := by decide +kernel

private theorem box12129_1_gram5_run : box12129_1_gram3_right.bind (run row12129Orientation.signs 1 0x93a7) = box12129_1_gram5_run0 :=
  box12129_1_gram5_run0_eq

private def box12129_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_1_gram5_run0 0 0 3 4 (62142239410324) false).map Grid.toRows)
private def box12129_1_gram5_left : Option (Grid 12) := box12129_1_gram5_leftRows.map Grid.ofRows
private theorem box12129_1_gram5_left_eq : splitChild? row12129Orientation.signs box12129_1_gram5_run0 0 0 3 4 (62142239410324) false = box12129_1_gram5_left := by decide +kernel

private def box12129_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_1_gram5_run0 0 0 3 4 (62142239410324) true).map Grid.toRows)
private def box12129_1_gram5_right : Option (Grid 12) := box12129_1_gram5_rightRows.map Grid.ofRows
private theorem box12129_1_gram5_right_eq : splitChild? row12129Orientation.signs box12129_1_gram5_run0 0 0 3 4 (62142239410324) true = box12129_1_gram5_right := by decide +kernel

private def box12129_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12129_1_gram5_left.bind (run row12129Orientation.signs 5 0xa39693a46374a6439341))).map Grid.toRows)
private def box12129_1_gram6_run0 : Option (Grid 12) := box12129_1_gram6_run0Rows.map Grid.ofRows
private theorem box12129_1_gram6_run0_eq : (box12129_1_gram5_left.bind (run row12129Orientation.signs 5 0xa39693a46374a6439341)) = box12129_1_gram6_run0 := by decide +kernel

private theorem box12129_1_gram6_run : box12129_1_gram5_left.bind (run row12129Orientation.signs 5 0xa39693a46374a6439341) = box12129_1_gram6_run0 :=
  box12129_1_gram6_run0_eq

def box12129_1_gram6 : Tree 12 := .close 5 0xa39693a46374a6439341
private theorem box12129_1_gram6_checked : box12129_1_gram6.checkToFrom row12129Orientation.signs (fun _ => false) box12129_1_gram5_left = true :=
  Tree.checkToFrom_close_eq box12129_1_gram6_run (by decide +kernel)

private def box12129_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12129_1_gram5_right.bind (run row12129Orientation.signs 11 0xb09690a4b0746074b073a0737043b092a04190414031))).map Grid.toRows)
private def box12129_1_gram7_run0 : Option (Grid 12) := box12129_1_gram7_run0Rows.map Grid.ofRows
private theorem box12129_1_gram7_run0_eq : (box12129_1_gram5_right.bind (run row12129Orientation.signs 11 0xb09690a4b0746074b073a0737043b092a04190414031)) = box12129_1_gram7_run0 := by decide +kernel

private theorem box12129_1_gram7_run : box12129_1_gram5_right.bind (run row12129Orientation.signs 11 0xb09690a4b0746074b073a0737043b092a04190414031) = box12129_1_gram7_run0 :=
  box12129_1_gram7_run0_eq

def box12129_1_gram7 : Tree 12 := .close 11 0xb09690a4b0746074b073a0737043b092a04190414031
private theorem box12129_1_gram7_checked : box12129_1_gram7.checkToFrom row12129Orientation.signs (fun _ => false) box12129_1_gram5_right = true :=
  Tree.checkToFrom_close_eq box12129_1_gram7_run (by decide +kernel)

def box12129_1_gram5 : Tree 12 := .split 1 0x93a7 3 4 (62142239410324) box12129_1_gram6 box12129_1_gram7
private theorem box12129_1_gram5_checked : box12129_1_gram5.checkToFrom row12129Orientation.signs (fun _ => false) box12129_1_gram3_right = true :=
  Tree.checkToFrom_split_eq box12129_1_gram5_run box12129_1_gram5_left_eq box12129_1_gram5_right_eq box12129_1_gram6_checked box12129_1_gram7_checked

def box12129_1_gram3 : Tree 12 := .split 0 0x0 3 10 (-62142239410325) box12129_1_gram4 box12129_1_gram5
private theorem box12129_1_gram3_checked : box12129_1_gram3.checkToFrom row12129Orientation.signs (fun _ => false) box12129_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box12129_1_gram3_run box12129_1_gram3_left_eq box12129_1_gram3_right_eq box12129_1_gram4_checked box12129_1_gram5_checked

def box12129_1_gram1 : Tree 12 := .split 0 0x0 3 10 (-109603744591010) box12129_1_gram2 box12129_1_gram3
private theorem box12129_1_gram1_checked : box12129_1_gram1.checkToFrom row12129Orientation.signs (fun _ => false) box12129_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box12129_1_gram1_run box12129_1_gram1_left_eq box12129_1_gram1_right_eq box12129_1_gram2_checked box12129_1_gram3_checked

private def box12129_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12129_1_gram0_right.bind (run row12129Orientation.signs 1 0x3041))).map Grid.toRows)
private def box12129_1_gram8_run0 : Option (Grid 12) := box12129_1_gram8_run0Rows.map Grid.ofRows
private theorem box12129_1_gram8_run0_eq : (box12129_1_gram0_right.bind (run row12129Orientation.signs 1 0x3041)) = box12129_1_gram8_run0 := by decide +kernel

private theorem box12129_1_gram8_run : box12129_1_gram0_right.bind (run row12129Orientation.signs 1 0x3041) = box12129_1_gram8_run0 :=
  box12129_1_gram8_run0_eq

def box12129_1_gram8 : Tree 12 := .close 1 0x3041
private theorem box12129_1_gram8_checked : box12129_1_gram8.checkToFrom row12129Orientation.signs (fun _ => false) box12129_1_gram0_right = true :=
  Tree.checkToFrom_close_eq box12129_1_gram8_run (by decide +kernel)

def box12129_1_gram0 : Tree 12 := .split 19 0x6194972191a4a19491a4a1942130321091a4a1942130321091a4a19421303210a6b7a1b7b173 3 4 (109603744591009) box12129_1_gram1 box12129_1_gram8
private theorem box12129_1_gram0_checked : box12129_1_gram0.checkToFrom row12129Orientation.signs (fun _ => false) box12129_1_start = true :=
  Tree.checkToFrom_split_eq box12129_1_gram0_run box12129_1_gram0_left_eq box12129_1_gram0_right_eq box12129_1_gram1_checked box12129_1_gram8_checked

def box12129_1 : CoherenceTree 12 := .box box12129_1_gram0

theorem box12129_1_checked : box12129_1.withAngles row12129Pattern row12129Orientation.signs row12129Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12129Pattern) (s := row12129Orientation.signs) (cuts := row12129Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box12129_1_gram0)
    box12129_1_start_eq box12129_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
