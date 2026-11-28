module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13172 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13172_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13172Pattern row13172Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box13172_1_start : Option (Grid 12) := box13172_1_startRows.map Grid.ofRows
private theorem box13172_1_start_eq : (some (angleStart row13172Pattern row13172Cuts (204157319045446, 204526754952379))) = box13172_1_start := by decide +kernel

private def box13172_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_1_start.bind (run row13172Orientation.signs 11 0x42b5b2969286b086213086b964b942a7a9b6b0853270))).map Grid.toRows)
private def box13172_1_gram0_run0 : Option (Grid 12) := box13172_1_gram0_run0Rows.map Grid.ofRows
private theorem box13172_1_gram0_run0_eq : (box13172_1_start.bind (run row13172Orientation.signs 11 0x42b5b2969286b086213086b964b942a7a9b6b0853270)) = box13172_1_gram0_run0 := by decide +kernel

private theorem box13172_1_gram0_run : box13172_1_start.bind (run row13172Orientation.signs 11 0x42b5b2969286b086213086b964b942a7a9b6b0853270) = box13172_1_gram0_run0 :=
  box13172_1_gram0_run0_eq

private def box13172_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_1_gram0_run0 0 0 3 4 (109603744591009) false).map Grid.toRows)
private def box13172_1_gram0_left : Option (Grid 12) := box13172_1_gram0_leftRows.map Grid.ofRows
private theorem box13172_1_gram0_left_eq : splitChild? row13172Orientation.signs box13172_1_gram0_run0 0 0 3 4 (109603744591009) false = box13172_1_gram0_left := by decide +kernel

private def box13172_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_1_gram0_run0 0 0 3 4 (109603744591009) true).map Grid.toRows)
private def box13172_1_gram0_right : Option (Grid 12) := box13172_1_gram0_rightRows.map Grid.ofRows
private theorem box13172_1_gram0_right_eq : splitChild? row13172Orientation.signs box13172_1_gram0_run0 0 0 3 4 (109603744591009) true = box13172_1_gram0_right := by decide +kernel

private theorem box13172_1_gram1_run : box13172_1_gram0_left.bind (run row13172Orientation.signs 0 0x0) = box13172_1_gram0_left :=
  run_from_zero row13172Orientation.signs 0 box13172_1_gram0_left

private def box13172_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_1_gram0_left 0 0 3 10 (-111889208237961) false).map Grid.toRows)
private def box13172_1_gram1_left : Option (Grid 12) := box13172_1_gram1_leftRows.map Grid.ofRows
private theorem box13172_1_gram1_left_eq : splitChild? row13172Orientation.signs box13172_1_gram0_left 0 0 3 10 (-111889208237961) false = box13172_1_gram1_left := by decide +kernel

private def box13172_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_1_gram0_left 0 0 3 10 (-111889208237961) true).map Grid.toRows)
private def box13172_1_gram1_right : Option (Grid 12) := box13172_1_gram1_rightRows.map Grid.ofRows
private theorem box13172_1_gram1_right_eq : splitChild? row13172Orientation.signs box13172_1_gram0_left 0 0 3 10 (-111889208237961) true = box13172_1_gram1_right := by decide +kernel

private theorem box13172_1_gram2_run : box13172_1_gram1_left.bind (run row13172Orientation.signs 0 0x0) = box13172_1_gram1_left :=
  run_from_zero row13172Orientation.signs 0 box13172_1_gram1_left

private def box13172_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_1_gram1_left 0 0 3 4 (62142239410324) false).map Grid.toRows)
private def box13172_1_gram2_left : Option (Grid 12) := box13172_1_gram2_leftRows.map Grid.ofRows
private theorem box13172_1_gram2_left_eq : splitChild? row13172Orientation.signs box13172_1_gram1_left 0 0 3 4 (62142239410324) false = box13172_1_gram2_left := by decide +kernel

private def box13172_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_1_gram1_left 0 0 3 4 (62142239410324) true).map Grid.toRows)
private def box13172_1_gram2_right : Option (Grid 12) := box13172_1_gram2_rightRows.map Grid.ofRows
private theorem box13172_1_gram2_right_eq : splitChild? row13172Orientation.signs box13172_1_gram1_left 0 0 3 4 (62142239410324) true = box13172_1_gram2_right := by decide +kernel

private def box13172_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_1_gram2_left.bind (run row13172Orientation.signs 9 0x312032742174427142a6a276a27121303274))).map Grid.toRows)
private def box13172_1_gram3_run0 : Option (Grid 12) := box13172_1_gram3_run0Rows.map Grid.ofRows
private theorem box13172_1_gram3_run0_eq : (box13172_1_gram2_left.bind (run row13172Orientation.signs 9 0x312032742174427142a6a276a27121303274)) = box13172_1_gram3_run0 := by decide +kernel

private theorem box13172_1_gram3_run : box13172_1_gram2_left.bind (run row13172Orientation.signs 9 0x312032742174427142a6a276a27121303274) = box13172_1_gram3_run0 :=
  box13172_1_gram3_run0_eq

def box13172_1_gram3 : Tree 12 := .close 9 0x312032742174427142a6a276a27121303274
private theorem box13172_1_gram3_checked : box13172_1_gram3.checkToFrom row13172Orientation.signs (fun _ => false) box13172_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box13172_1_gram3_run (by decide +kernel)

private def box13172_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_1_gram2_right.bind (run row13172Orientation.signs 25 0x432032a742a6a296a394a273924342703240642093b860b842a6a276a2714271b341648084702170b340b1407043b0414031))).map Grid.toRows)
private def box13172_1_gram4_run0 : Option (Grid 12) := box13172_1_gram4_run0Rows.map Grid.ofRows
private theorem box13172_1_gram4_run0_eq : (box13172_1_gram2_right.bind (run row13172Orientation.signs 25 0x432032a742a6a296a394a273924342703240642093b860b842a6a276a2714271b341648084702170b340b1407043b0414031)) = box13172_1_gram4_run0 := by decide +kernel

private theorem box13172_1_gram4_run : box13172_1_gram2_right.bind (run row13172Orientation.signs 25 0x432032a742a6a296a394a273924342703240642093b860b842a6a276a2714271b341648084702170b340b1407043b0414031) = box13172_1_gram4_run0 :=
  box13172_1_gram4_run0_eq

def box13172_1_gram4 : Tree 12 := .close 25 0x432032a742a6a296a394a273924342703240642093b860b842a6a276a2714271b341648084702170b340b1407043b0414031
private theorem box13172_1_gram4_checked : box13172_1_gram4.checkToFrom row13172Orientation.signs (fun _ => false) box13172_1_gram2_right = true :=
  Tree.checkToFrom_close_eq box13172_1_gram4_run (by decide +kernel)

def box13172_1_gram2 : Tree 12 := .split 0 0x0 3 4 (62142239410324) box13172_1_gram3 box13172_1_gram4
private theorem box13172_1_gram2_checked : box13172_1_gram2.checkToFrom row13172Orientation.signs (fun _ => false) box13172_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box13172_1_gram2_run box13172_1_gram2_left_eq box13172_1_gram2_right_eq box13172_1_gram3_checked box13172_1_gram4_checked

private theorem box13172_1_gram5_run : box13172_1_gram1_right.bind (run row13172Orientation.signs 0 0x0) = box13172_1_gram1_right :=
  run_from_zero row13172Orientation.signs 0 box13172_1_gram1_right

private def box13172_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_1_gram1_right 0 0 3 4 (62142239410324) false).map Grid.toRows)
private def box13172_1_gram5_left : Option (Grid 12) := box13172_1_gram5_leftRows.map Grid.ofRows
private theorem box13172_1_gram5_left_eq : splitChild? row13172Orientation.signs box13172_1_gram1_right 0 0 3 4 (62142239410324) false = box13172_1_gram5_left := by decide +kernel

private def box13172_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_1_gram1_right 0 0 3 4 (62142239410324) true).map Grid.toRows)
private def box13172_1_gram5_right : Option (Grid 12) := box13172_1_gram5_rightRows.map Grid.ofRows
private theorem box13172_1_gram5_right_eq : splitChild? row13172Orientation.signs box13172_1_gram1_right 0 0 3 4 (62142239410324) true = box13172_1_gram5_right := by decide +kernel

private def box13172_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_1_gram5_left.bind (run row13172Orientation.signs 11 0x321032a421742130321042a6a276a271427121303274))).map Grid.toRows)
private def box13172_1_gram6_run0 : Option (Grid 12) := box13172_1_gram6_run0Rows.map Grid.ofRows
private theorem box13172_1_gram6_run0_eq : (box13172_1_gram5_left.bind (run row13172Orientation.signs 11 0x321032a421742130321042a6a276a271427121303274)) = box13172_1_gram6_run0 := by decide +kernel

private theorem box13172_1_gram6_run : box13172_1_gram5_left.bind (run row13172Orientation.signs 11 0x321032a421742130321042a6a276a271427121303274) = box13172_1_gram6_run0 :=
  box13172_1_gram6_run0_eq

def box13172_1_gram6 : Tree 12 := .close 11 0x321032a421742130321042a6a276a271427121303274
private theorem box13172_1_gram6_checked : box13172_1_gram6.checkToFrom row13172Orientation.signs (fun _ => false) box13172_1_gram5_left = true :=
  Tree.checkToFrom_close_eq box13172_1_gram6_run (by decide +kernel)

private def box13172_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_1_gram5_right.bind (run row13172Orientation.signs 24 0x312021a732a6a296a9b39243a36263a0324093b863b8a2714271b341a0312170b340b140632060b8a0b47043b0414031))).map Grid.toRows)
private def box13172_1_gram7_run0 : Option (Grid 12) := box13172_1_gram7_run0Rows.map Grid.ofRows
private theorem box13172_1_gram7_run0_eq : (box13172_1_gram5_right.bind (run row13172Orientation.signs 24 0x312021a732a6a296a9b39243a36263a0324093b863b8a2714271b341a0312170b340b140632060b8a0b47043b0414031)) = box13172_1_gram7_run0 := by decide +kernel

private theorem box13172_1_gram7_run : box13172_1_gram5_right.bind (run row13172Orientation.signs 24 0x312021a732a6a296a9b39243a36263a0324093b863b8a2714271b341a0312170b340b140632060b8a0b47043b0414031) = box13172_1_gram7_run0 :=
  box13172_1_gram7_run0_eq

def box13172_1_gram7 : Tree 12 := .close 24 0x312021a732a6a296a9b39243a36263a0324093b863b8a2714271b341a0312170b340b140632060b8a0b47043b0414031
private theorem box13172_1_gram7_checked : box13172_1_gram7.checkToFrom row13172Orientation.signs (fun _ => false) box13172_1_gram5_right = true :=
  Tree.checkToFrom_close_eq box13172_1_gram7_run (by decide +kernel)

def box13172_1_gram5 : Tree 12 := .split 0 0x0 3 4 (62142239410324) box13172_1_gram6 box13172_1_gram7
private theorem box13172_1_gram5_checked : box13172_1_gram5.checkToFrom row13172Orientation.signs (fun _ => false) box13172_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box13172_1_gram5_run box13172_1_gram5_left_eq box13172_1_gram5_right_eq box13172_1_gram6_checked box13172_1_gram7_checked

def box13172_1_gram1 : Tree 12 := .split 0 0x0 3 10 (-111889208237961) box13172_1_gram2 box13172_1_gram5
private theorem box13172_1_gram1_checked : box13172_1_gram1.checkToFrom row13172Orientation.signs (fun _ => false) box13172_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box13172_1_gram1_run box13172_1_gram1_left_eq box13172_1_gram1_right_eq box13172_1_gram2_checked box13172_1_gram5_checked

private def box13172_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_1_gram0_right.bind (run row13172Orientation.signs 1 0x3041))).map Grid.toRows)
private def box13172_1_gram8_run0 : Option (Grid 12) := box13172_1_gram8_run0Rows.map Grid.ofRows
private theorem box13172_1_gram8_run0_eq : (box13172_1_gram0_right.bind (run row13172Orientation.signs 1 0x3041)) = box13172_1_gram8_run0 := by decide +kernel

private theorem box13172_1_gram8_run : box13172_1_gram0_right.bind (run row13172Orientation.signs 1 0x3041) = box13172_1_gram8_run0 :=
  box13172_1_gram8_run0_eq

def box13172_1_gram8 : Tree 12 := .close 1 0x3041
private theorem box13172_1_gram8_checked : box13172_1_gram8.checkToFrom row13172Orientation.signs (fun _ => false) box13172_1_gram0_right = true :=
  Tree.checkToFrom_close_eq box13172_1_gram8_run (by decide +kernel)

def box13172_1_gram0 : Tree 12 := .split 11 0x42b5b2969286b086213086b964b942a7a9b6b0853270 3 4 (109603744591009) box13172_1_gram1 box13172_1_gram8
private theorem box13172_1_gram0_checked : box13172_1_gram0.checkToFrom row13172Orientation.signs (fun _ => false) box13172_1_start = true :=
  Tree.checkToFrom_split_eq box13172_1_gram0_run box13172_1_gram0_left_eq box13172_1_gram0_right_eq box13172_1_gram1_checked box13172_1_gram8_checked

def box13172_1 : CoherenceTree 12 := .box box13172_1_gram0

theorem box13172_1_checked : box13172_1.withAngles row13172Pattern row13172Orientation.signs row13172Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13172Pattern) (s := row13172Orientation.signs) (cuts := row13172Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box13172_1_gram0)
    box13172_1_start_eq box13172_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
