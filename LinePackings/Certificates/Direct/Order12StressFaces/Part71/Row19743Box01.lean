module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19743Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19743Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19743 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19743_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19743Pattern row19743Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box19743_1_start : Option (Grid 12) := box19743_1_startRows.map Grid.ofRows
private theorem box19743_1_start_eq : (some (angleStart row19743Pattern row19743Cuts (204157319045446, 204526754952379))) = box19743_1_start := by decide +kernel

private def box19743_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_1_start.bind (run row19743Orientation.signs 24 0x21303210439821539843213032102153705150212130321043982153213032102153984365a243813251814021303210))).map Grid.toRows)
private def box19743_1_gram0_run0 : Option (Grid 12) := box19743_1_gram0_run0Rows.map Grid.ofRows
private theorem box19743_1_gram0_run0_eq : (box19743_1_start.bind (run row19743Orientation.signs 24 0x21303210439821539843213032102153705150212130321043982153213032102153984365a243813251814021303210)) = box19743_1_gram0_run0 := by decide +kernel

private theorem box19743_1_gram0_run : box19743_1_start.bind (run row19743Orientation.signs 24 0x21303210439821539843213032102153705150212130321043982153213032102153984365a243813251814021303210) = box19743_1_gram0_run0 :=
  box19743_1_gram0_run0_eq

private def box19743_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19743Orientation.signs box19743_1_gram0_run0 0 0 1 10 (109603744591009) false).map Grid.toRows)
private def box19743_1_gram0_left : Option (Grid 12) := box19743_1_gram0_leftRows.map Grid.ofRows
private theorem box19743_1_gram0_left_eq : splitChild? row19743Orientation.signs box19743_1_gram0_run0 0 0 1 10 (109603744591009) false = box19743_1_gram0_left := by decide +kernel

private def box19743_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19743Orientation.signs box19743_1_gram0_run0 0 0 1 10 (109603744591009) true).map Grid.toRows)
private def box19743_1_gram0_right : Option (Grid 12) := box19743_1_gram0_rightRows.map Grid.ofRows
private theorem box19743_1_gram0_right_eq : splitChild? row19743Orientation.signs box19743_1_gram0_run0 0 0 1 10 (109603744591009) true = box19743_1_gram0_right := by decide +kernel

private def box19743_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_1_gram0_left.bind (run row19743Orientation.signs 19 0x64a565326320a26560525021213032102153213032102153745121303210215354a121303210))).map Grid.toRows)
private def box19743_1_gram1_run0 : Option (Grid 12) := box19743_1_gram1_run0Rows.map Grid.ofRows
private theorem box19743_1_gram1_run0_eq : (box19743_1_gram0_left.bind (run row19743Orientation.signs 19 0x64a565326320a26560525021213032102153213032102153745121303210215354a121303210)) = box19743_1_gram1_run0 := by decide +kernel

private theorem box19743_1_gram1_run : box19743_1_gram0_left.bind (run row19743Orientation.signs 19 0x64a565326320a26560525021213032102153213032102153745121303210215354a121303210) = box19743_1_gram1_run0 :=
  box19743_1_gram1_run0_eq

private def box19743_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19743Orientation.signs box19743_1_gram1_run0 0 0 3 10 (-112501335201617) false).map Grid.toRows)
private def box19743_1_gram1_left : Option (Grid 12) := box19743_1_gram1_leftRows.map Grid.ofRows
private theorem box19743_1_gram1_left_eq : splitChild? row19743Orientation.signs box19743_1_gram1_run0 0 0 3 10 (-112501335201617) false = box19743_1_gram1_left := by decide +kernel

private def box19743_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19743Orientation.signs box19743_1_gram1_run0 0 0 3 10 (-112501335201617) true).map Grid.toRows)
private def box19743_1_gram1_right : Option (Grid 12) := box19743_1_gram1_rightRows.map Grid.ofRows
private theorem box19743_1_gram1_right_eq : splitChild? row19743Orientation.signs box19743_1_gram1_run0 0 0 3 10 (-112501335201617) true = box19743_1_gram1_right := by decide +kernel

private def box19743_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_1_gram1_left.bind (run row19743Orientation.signs 4 0x6497965395a4a943))).map Grid.toRows)
private def box19743_1_gram2_run0 : Option (Grid 12) := box19743_1_gram2_run0Rows.map Grid.ofRows
private theorem box19743_1_gram2_run0_eq : (box19743_1_gram1_left.bind (run row19743Orientation.signs 4 0x6497965395a4a943)) = box19743_1_gram2_run0 := by decide +kernel

private theorem box19743_1_gram2_run : box19743_1_gram1_left.bind (run row19743Orientation.signs 4 0x6497965395a4a943) = box19743_1_gram2_run0 :=
  box19743_1_gram2_run0_eq

private def box19743_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19743Orientation.signs box19743_1_gram2_run0 0 0 1 10 (62142239410324) false).map Grid.toRows)
private def box19743_1_gram2_left : Option (Grid 12) := box19743_1_gram2_leftRows.map Grid.ofRows
private theorem box19743_1_gram2_left_eq : splitChild? row19743Orientation.signs box19743_1_gram2_run0 0 0 1 10 (62142239410324) false = box19743_1_gram2_left := by decide +kernel

private def box19743_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19743Orientation.signs box19743_1_gram2_run0 0 0 1 10 (62142239410324) true).map Grid.toRows)
private def box19743_1_gram2_right : Option (Grid 12) := box19743_1_gram2_rightRows.map Grid.ofRows
private theorem box19743_1_gram2_right_eq : splitChild? row19743Orientation.signs box19743_1_gram2_run0 0 0 1 10 (62142239410324) true = box19743_1_gram2_right := by decide +kernel

private def box19743_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_1_gram2_left.bind (run row19743Orientation.signs 7 0xa652659795a4965365a254a1a251))).map Grid.toRows)
private def box19743_1_gram3_run0 : Option (Grid 12) := box19743_1_gram3_run0Rows.map Grid.ofRows
private theorem box19743_1_gram3_run0_eq : (box19743_1_gram2_left.bind (run row19743Orientation.signs 7 0xa652659795a4965365a254a1a251)) = box19743_1_gram3_run0 := by decide +kernel

private theorem box19743_1_gram3_run : box19743_1_gram2_left.bind (run row19743Orientation.signs 7 0xa652659795a4965365a254a1a251) = box19743_1_gram3_run0 :=
  box19743_1_gram3_run0_eq

def box19743_1_gram3 : Tree 12 := .close 7 0xa652659795a4965365a254a1a251
private theorem box19743_1_gram3_checked : box19743_1_gram3.checkToFrom row19743Orientation.signs (fun _ => false) box19743_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box19743_1_gram3_run (by decide +kernel)

private def box19743_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_1_gram2_right.bind (run row19743Orientation.signs 32 0x536263516541619791a496a1a961612091a460a4a961649791a496a1a961612091a460a4a961649791a496a1a961612060a4649796a17451612061a791a460a4a07354a1a371))).map Grid.toRows)
private def box19743_1_gram4_run0 : Option (Grid 12) := box19743_1_gram4_run0Rows.map Grid.ofRows
private theorem box19743_1_gram4_run0_eq : (box19743_1_gram2_right.bind (run row19743Orientation.signs 32 0x536263516541619791a496a1a961612091a460a4a961649791a496a1a961612091a460a4a961649791a496a1a961612060a4649796a17451612061a791a460a4a07354a1a371)) = box19743_1_gram4_run0 := by decide +kernel

private def box19743_1_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_1_gram4_run0.bind (run row19743Orientation.signs 3 0x536263516541))).map Grid.toRows)
private def box19743_1_gram4_run32 : Option (Grid 12) := box19743_1_gram4_run32Rows.map Grid.ofRows
private theorem box19743_1_gram4_run32_eq : (box19743_1_gram4_run0.bind (run row19743Orientation.signs 3 0x536263516541)) = box19743_1_gram4_run32 := by decide +kernel

private theorem box19743_1_gram4_run : box19743_1_gram2_right.bind (run row19743Orientation.signs 35 0x536263516541619791a496a1a961612091a460a4a961649791a496a1a961612091a460a4a961649791a496a1a961612060a4649796a17451612061a791a460a4a07354a1a371) = box19743_1_gram4_run32 :=
  run_from_eq row19743Orientation.signs 32 3 0x536263516541619791a496a1a961612091a460a4a961649791a496a1a961612091a460a4a961649791a496a1a961612060a4649796a17451612061a791a460a4a07354a1a371 box19743_1_gram4_run0_eq (box19743_1_gram4_run32_eq)

def box19743_1_gram4 : Tree 12 := .close 35 0x536263516541619791a496a1a961612091a460a4a961649791a496a1a961612091a460a4a961649791a496a1a961612060a4649796a17451612061a791a460a4a07354a1a371
private theorem box19743_1_gram4_checked : box19743_1_gram4.checkToFrom row19743Orientation.signs (fun _ => false) box19743_1_gram2_right = true :=
  Tree.checkToFrom_close_eq box19743_1_gram4_run (by decide +kernel)

def box19743_1_gram2 : Tree 12 := .split 4 0x6497965395a4a943 1 10 (62142239410324) box19743_1_gram3 box19743_1_gram4
private theorem box19743_1_gram2_checked : box19743_1_gram2.checkToFrom row19743Orientation.signs (fun _ => false) box19743_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box19743_1_gram2_run box19743_1_gram2_left_eq box19743_1_gram2_right_eq box19743_1_gram3_checked box19743_1_gram4_checked

private def box19743_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_1_gram1_right.bind (run row19743Orientation.signs 19 0xa064a0737063a65363a2a3625362a06265326032648063a886a763a7649787a396a3a983a253))).map Grid.toRows)
private def box19743_1_gram5_run0 : Option (Grid 12) := box19743_1_gram5_run0Rows.map Grid.ofRows
private theorem box19743_1_gram5_run0_eq : (box19743_1_gram1_right.bind (run row19743Orientation.signs 19 0xa064a0737063a65363a2a3625362a06265326032648063a886a763a7649787a396a3a983a253)) = box19743_1_gram5_run0 := by decide +kernel

private theorem box19743_1_gram5_run : box19743_1_gram1_right.bind (run row19743Orientation.signs 19 0xa064a0737063a65363a2a3625362a06265326032648063a886a763a7649787a396a3a983a253) = box19743_1_gram5_run0 :=
  box19743_1_gram5_run0_eq

def box19743_1_gram5 : Tree 12 := .close 19 0xa064a0737063a65363a2a3625362a06265326032648063a886a763a7649787a396a3a983a253
private theorem box19743_1_gram5_checked : box19743_1_gram5.checkToFrom row19743Orientation.signs (fun _ => false) box19743_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box19743_1_gram5_run (by decide +kernel)

def box19743_1_gram1 : Tree 12 := .split 19 0x64a565326320a26560525021213032102153213032102153745121303210215354a121303210 3 10 (-112501335201617) box19743_1_gram2 box19743_1_gram5
private theorem box19743_1_gram1_checked : box19743_1_gram1.checkToFrom row19743Orientation.signs (fun _ => false) box19743_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box19743_1_gram1_run box19743_1_gram1_left_eq box19743_1_gram1_right_eq box19743_1_gram2_checked box19743_1_gram5_checked

private def box19743_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_1_gram0_right.bind (run row19743Orientation.signs 29 0x9231213032109276927372532153536296818671726121306120321063a761a791a472532153984381436052603287a1a971a351502121303210))).map Grid.toRows)
private def box19743_1_gram6_run0 : Option (Grid 12) := box19743_1_gram6_run0Rows.map Grid.ofRows
private theorem box19743_1_gram6_run0_eq : (box19743_1_gram0_right.bind (run row19743Orientation.signs 29 0x9231213032109276927372532153536296818671726121306120321063a761a791a472532153984381436052603287a1a971a351502121303210)) = box19743_1_gram6_run0 := by decide +kernel

private theorem box19743_1_gram6_run : box19743_1_gram0_right.bind (run row19743Orientation.signs 29 0x9231213032109276927372532153536296818671726121306120321063a761a791a472532153984381436052603287a1a971a351502121303210) = box19743_1_gram6_run0 :=
  box19743_1_gram6_run0_eq

def box19743_1_gram6 : Tree 12 := .close 29 0x9231213032109276927372532153536296818671726121306120321063a761a791a472532153984381436052603287a1a971a351502121303210
private theorem box19743_1_gram6_checked : box19743_1_gram6.checkToFrom row19743Orientation.signs (fun _ => false) box19743_1_gram0_right = true :=
  Tree.checkToFrom_close_eq box19743_1_gram6_run (by decide +kernel)

def box19743_1_gram0 : Tree 12 := .split 24 0x21303210439821539843213032102153705150212130321043982153213032102153984365a243813251814021303210 1 10 (109603744591009) box19743_1_gram1 box19743_1_gram6
private theorem box19743_1_gram0_checked : box19743_1_gram0.checkToFrom row19743Orientation.signs (fun _ => false) box19743_1_start = true :=
  Tree.checkToFrom_split_eq box19743_1_gram0_run box19743_1_gram0_left_eq box19743_1_gram0_right_eq box19743_1_gram1_checked box19743_1_gram6_checked

def box19743_1 : CoherenceTree 12 := .box box19743_1_gram0

theorem box19743_1_checked : box19743_1.withAngles row19743Pattern row19743Orientation.signs row19743Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19743Pattern) (s := row19743Orientation.signs) (cuts := row19743Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box19743_1_gram0)
    box19743_1_start_eq box19743_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
