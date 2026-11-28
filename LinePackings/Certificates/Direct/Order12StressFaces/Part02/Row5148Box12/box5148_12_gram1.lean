module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5148Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5148Box12.Bounds

/-! # Gram checks for row 5148 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5148_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram0_left.bind (run row5148Orientation.signs 8 0xb3623210213032106032326121303210326121303210326121303210326121303210326121303210))).map Grid.toRows)
private def box5148_12_gram1_run0 : Option (Grid 12) := box5148_12_gram1_run0Rows.map Grid.ofRows
private theorem box5148_12_gram1_run0_eq : (box5148_12_gram0_left.bind (run row5148Orientation.signs 8 0xb3623210213032106032326121303210326121303210326121303210326121303210326121303210)) = box5148_12_gram1_run0 := by decide +kernel

private def box5148_12_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram1_run0.bind (run row5148Orientation.signs 8 0xb36232102130321060323261213032103261213032103261))).map Grid.toRows)
private def box5148_12_gram1_run8 : Option (Grid 12) := box5148_12_gram1_run8Rows.map Grid.ofRows
private theorem box5148_12_gram1_run8_eq : (box5148_12_gram1_run0.bind (run row5148Orientation.signs 8 0xb36232102130321060323261213032103261213032103261)) = box5148_12_gram1_run8 := by decide +kernel

private def box5148_12_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram1_run8.bind (run row5148Orientation.signs 4 0xb362321021303210))).map Grid.toRows)
private def box5148_12_gram1_run16 : Option (Grid 12) := box5148_12_gram1_run16Rows.map Grid.ofRows
private theorem box5148_12_gram1_run16_eq : (box5148_12_gram1_run8.bind (run row5148Orientation.signs 4 0xb362321021303210)) = box5148_12_gram1_run16 := by decide +kernel

private theorem box5148_12_gram1_run : box5148_12_gram0_left.bind (run row5148Orientation.signs 20 0xb3623210213032106032326121303210326121303210326121303210326121303210326121303210) = box5148_12_gram1_run16 :=
  run_from_eq row5148Orientation.signs 8 12 0xb3623210213032106032326121303210326121303210326121303210326121303210326121303210 box5148_12_gram1_run0_eq (run_from_eq row5148Orientation.signs 8 4 0xb36232102130321060323261213032103261213032103261 box5148_12_gram1_run8_eq (box5148_12_gram1_run16_eq))

private def box5148_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_12_gram1_run16 0 0 3 10 (-85982480814152) false).map Grid.toRows)
private def box5148_12_gram1_left : Option (Grid 12) := box5148_12_gram1_leftRows.map Grid.ofRows
private theorem box5148_12_gram1_left_eq : splitChild? row5148Orientation.signs box5148_12_gram1_run16 0 0 3 10 (-85982480814152) false = box5148_12_gram1_left := by decide +kernel

private def box5148_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_12_gram1_run16 0 0 3 10 (-85982480814152) true).map Grid.toRows)
private def box5148_12_gram1_right : Option (Grid 12) := box5148_12_gram1_rightRows.map Grid.ofRows
private theorem box5148_12_gram1_right_eq : splitChild? row5148Orientation.signs box5148_12_gram1_run16 0 0 3 10 (-85982480814152) true = box5148_12_gram1_right := by decide +kernel

private def box5148_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram1_left.bind (run row5148Orientation.signs 8 0xa38787a3a162a38787a3a683a38787a3a387))).map Grid.toRows)
private def box5148_12_gram2_run0 : Option (Grid 12) := box5148_12_gram2_run0Rows.map Grid.ofRows
private theorem box5148_12_gram2_run0_eq : (box5148_12_gram1_left.bind (run row5148Orientation.signs 8 0xa38787a3a162a38787a3a683a38787a3a387)) = box5148_12_gram2_run0 := by decide +kernel

private def box5148_12_gram2_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram2_run0.bind (run row5148Orientation.signs 1 0xa387))).map Grid.toRows)
private def box5148_12_gram2_run8 : Option (Grid 12) := box5148_12_gram2_run8Rows.map Grid.ofRows
private theorem box5148_12_gram2_run8_eq : (box5148_12_gram2_run0.bind (run row5148Orientation.signs 1 0xa387)) = box5148_12_gram2_run8 := by decide +kernel

private theorem box5148_12_gram2_run : box5148_12_gram1_left.bind (run row5148Orientation.signs 9 0xa38787a3a162a38787a3a683a38787a3a387) = box5148_12_gram2_run8 :=
  run_from_eq row5148Orientation.signs 8 1 0xa38787a3a162a38787a3a683a38787a3a387 box5148_12_gram2_run0_eq (box5148_12_gram2_run8_eq)

private def box5148_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_12_gram2_run8 0 0 2 10 (72088758595503) false).map Grid.toRows)
private def box5148_12_gram2_left : Option (Grid 12) := box5148_12_gram2_leftRows.map Grid.ofRows
private theorem box5148_12_gram2_left_eq : splitChild? row5148Orientation.signs box5148_12_gram2_run8 0 0 2 10 (72088758595503) false = box5148_12_gram2_left := by decide +kernel

private def box5148_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_12_gram2_run8 0 0 2 10 (72088758595503) true).map Grid.toRows)
private def box5148_12_gram2_right : Option (Grid 12) := box5148_12_gram2_rightRows.map Grid.ofRows
private theorem box5148_12_gram2_right_eq : splitChild? row5148Orientation.signs box5148_12_gram2_run8 0 0 2 10 (72088758595503) true = box5148_12_gram2_right := by decide +kernel

private def box5148_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram2_left.bind (run row5148Orientation.signs 8 0xa321213032bab2a3ba73b3a2ba62a132a621))).map Grid.toRows)
private def box5148_12_gram3_run0 : Option (Grid 12) := box5148_12_gram3_run0Rows.map Grid.ofRows
private theorem box5148_12_gram3_run0_eq : (box5148_12_gram2_left.bind (run row5148Orientation.signs 8 0xa321213032bab2a3ba73b3a2ba62a132a621)) = box5148_12_gram3_run0 := by decide +kernel

private def box5148_12_gram3_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram3_run0.bind (run row5148Orientation.signs 1 0xa321))).map Grid.toRows)
private def box5148_12_gram3_run8 : Option (Grid 12) := box5148_12_gram3_run8Rows.map Grid.ofRows
private theorem box5148_12_gram3_run8_eq : (box5148_12_gram3_run0.bind (run row5148Orientation.signs 1 0xa321)) = box5148_12_gram3_run8 := by decide +kernel

private theorem box5148_12_gram3_run : box5148_12_gram2_left.bind (run row5148Orientation.signs 9 0xa321213032bab2a3ba73b3a2ba62a132a621) = box5148_12_gram3_run8 :=
  run_from_eq row5148Orientation.signs 8 1 0xa321213032bab2a3ba73b3a2ba62a132a621 box5148_12_gram3_run0_eq (box5148_12_gram3_run8_eq)

def box5148_12_gram3 : Tree 12 := .close 9 0xa321213032bab2a3ba73b3a2ba62a132a621
private theorem box5148_12_gram3_checked : box5148_12_gram3.checkToFrom row5148Orientation.signs (fun _ => false) box5148_12_gram2_left = true :=
  Tree.checkToFrom_close_eq box5148_12_gram3_run (by decide +kernel)

private def box5148_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram2_right.bind (run row5148Orientation.signs 3 0xa031a132a162))).map Grid.toRows)
private def box5148_12_gram4_run0 : Option (Grid 12) := box5148_12_gram4_run0Rows.map Grid.ofRows
private theorem box5148_12_gram4_run0_eq : (box5148_12_gram2_right.bind (run row5148Orientation.signs 3 0xa031a132a162)) = box5148_12_gram4_run0 := by decide +kernel

private theorem box5148_12_gram4_run : box5148_12_gram2_right.bind (run row5148Orientation.signs 3 0xa031a132a162) = box5148_12_gram4_run0 :=
  box5148_12_gram4_run0_eq

private def box5148_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_12_gram4_run0 0 0 2 3 (85844007664289) false).map Grid.toRows)
private def box5148_12_gram4_left : Option (Grid 12) := box5148_12_gram4_leftRows.map Grid.ofRows
private theorem box5148_12_gram4_left_eq : splitChild? row5148Orientation.signs box5148_12_gram4_run0 0 0 2 3 (85844007664289) false = box5148_12_gram4_left := by decide +kernel

private def box5148_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_12_gram4_run0 0 0 2 3 (85844007664289) true).map Grid.toRows)
private def box5148_12_gram4_right : Option (Grid 12) := box5148_12_gram4_rightRows.map Grid.ofRows
private theorem box5148_12_gram4_right_eq : splitChild? row5148Orientation.signs box5148_12_gram4_run0 0 0 2 3 (85844007664289) true = box5148_12_gram4_right := by decide +kernel

private def box5148_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram4_left.bind (run row5148Orientation.signs 7 0xb0a7b063b362a062ba32a6326032))).map Grid.toRows)
private def box5148_12_gram5_run0 : Option (Grid 12) := box5148_12_gram5_run0Rows.map Grid.ofRows
private theorem box5148_12_gram5_run0_eq : (box5148_12_gram4_left.bind (run row5148Orientation.signs 7 0xb0a7b063b362a062ba32a6326032)) = box5148_12_gram5_run0 := by decide +kernel

private theorem box5148_12_gram5_run : box5148_12_gram4_left.bind (run row5148Orientation.signs 7 0xb0a7b063b362a062ba32a6326032) = box5148_12_gram5_run0 :=
  box5148_12_gram5_run0_eq

def box5148_12_gram5 : Tree 12 := .close 7 0xb0a7b063b362a062ba32a6326032
private theorem box5148_12_gram5_checked : box5148_12_gram5.checkToFrom row5148Orientation.signs (fun _ => false) box5148_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box5148_12_gram5_run (by decide +kernel)

private def box5148_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram4_right.bind (run row5148Orientation.signs 8 0xa062a6326032a231a031a621a32121303210a1322130))).map Grid.toRows)
private def box5148_12_gram6_run0 : Option (Grid 12) := box5148_12_gram6_run0Rows.map Grid.ofRows
private theorem box5148_12_gram6_run0_eq : (box5148_12_gram4_right.bind (run row5148Orientation.signs 8 0xa062a6326032a231a031a621a32121303210a1322130)) = box5148_12_gram6_run0 := by decide +kernel

private def box5148_12_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram6_run0.bind (run row5148Orientation.signs 3 0xa062a6326032))).map Grid.toRows)
private def box5148_12_gram6_run8 : Option (Grid 12) := box5148_12_gram6_run8Rows.map Grid.ofRows
private theorem box5148_12_gram6_run8_eq : (box5148_12_gram6_run0.bind (run row5148Orientation.signs 3 0xa062a6326032)) = box5148_12_gram6_run8 := by decide +kernel

private theorem box5148_12_gram6_run : box5148_12_gram4_right.bind (run row5148Orientation.signs 11 0xa062a6326032a231a031a621a32121303210a1322130) = box5148_12_gram6_run8 :=
  run_from_eq row5148Orientation.signs 8 3 0xa062a6326032a231a031a621a32121303210a1322130 box5148_12_gram6_run0_eq (box5148_12_gram6_run8_eq)

def box5148_12_gram6 : Tree 12 := .close 11 0xa062a6326032a231a031a621a32121303210a1322130
private theorem box5148_12_gram6_checked : box5148_12_gram6.checkToFrom row5148Orientation.signs (fun _ => false) box5148_12_gram4_right = true :=
  Tree.checkToFrom_close_eq box5148_12_gram6_run (by decide +kernel)

def box5148_12_gram4 : Tree 12 := .split 3 0xa031a132a162 2 3 (85844007664289) box5148_12_gram5 box5148_12_gram6
private theorem box5148_12_gram4_checked : box5148_12_gram4.checkToFrom row5148Orientation.signs (fun _ => false) box5148_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box5148_12_gram4_run box5148_12_gram4_left_eq box5148_12_gram4_right_eq box5148_12_gram5_checked box5148_12_gram6_checked

def box5148_12_gram2 : Tree 12 := .split 9 0xa38787a3a162a38787a3a683a38787a3a387 2 10 (72088758595503) box5148_12_gram3 box5148_12_gram4
private theorem box5148_12_gram2_checked : box5148_12_gram2.checkToFrom row5148Orientation.signs (fun _ => false) box5148_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box5148_12_gram2_run box5148_12_gram2_left_eq box5148_12_gram2_right_eq box5148_12_gram3_checked box5148_12_gram4_checked

private def box5148_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram1_right.bind (run row5148Orientation.signs 8 0xba62ba3232a0a230a620a0b7b0a6b063a6b2b362a062ba326032326132a0a2302130a6b2b362a062ba32326132a0a2302130a6b2b362a062ba32326132a0a2302130a6b2b362a062ba3232612130a6b2b362ba3232a0a062a073a6b2ba32))).map Grid.toRows)
private def box5148_12_gram7_run0 : Option (Grid 12) := box5148_12_gram7_run0Rows.map Grid.ofRows
private theorem box5148_12_gram7_run0_eq : (box5148_12_gram1_right.bind (run row5148Orientation.signs 8 0xba62ba3232a0a230a620a0b7b0a6b063a6b2b362a062ba326032326132a0a2302130a6b2b362a062ba32326132a0a2302130a6b2b362a062ba32326132a0a2302130a6b2b362a062ba3232612130a6b2b362ba3232a0a062a073a6b2ba32)) = box5148_12_gram7_run0 := by decide +kernel

private def box5148_12_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram7_run0.bind (run row5148Orientation.signs 8 0xba62ba3232a0a230a620a0b7b0a6b063a6b2b362a062ba326032326132a0a2302130a6b2b362a062ba32326132a0a2302130a6b2b362a062ba32326132a0a2302130a6b2b362a062ba3232612130))).map Grid.toRows)
private def box5148_12_gram7_run8 : Option (Grid 12) := box5148_12_gram7_run8Rows.map Grid.ofRows
private theorem box5148_12_gram7_run8_eq : (box5148_12_gram7_run0.bind (run row5148Orientation.signs 8 0xba62ba3232a0a230a620a0b7b0a6b063a6b2b362a062ba326032326132a0a2302130a6b2b362a062ba32326132a0a2302130a6b2b362a062ba32326132a0a2302130a6b2b362a062ba3232612130)) = box5148_12_gram7_run8 := by decide +kernel

private def box5148_12_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram7_run8.bind (run row5148Orientation.signs 8 0xba62ba3232a0a230a620a0b7b0a6b063a6b2b362a062ba326032326132a0a2302130a6b2b362a062ba32326132a0a2302130a6b2b362a062ba32326132a0))).map Grid.toRows)
private def box5148_12_gram7_run16 : Option (Grid 12) := box5148_12_gram7_run16Rows.map Grid.ofRows
private theorem box5148_12_gram7_run16_eq : (box5148_12_gram7_run8.bind (run row5148Orientation.signs 8 0xba62ba3232a0a230a620a0b7b0a6b063a6b2b362a062ba326032326132a0a2302130a6b2b362a062ba32326132a0a2302130a6b2b362a062ba32326132a0)) = box5148_12_gram7_run16 := by decide +kernel

private def box5148_12_gram7_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram7_run16.bind (run row5148Orientation.signs 8 0xba62ba3232a0a230a620a0b7b0a6b063a6b2b362a062ba326032326132a0a2302130a6b2b362a062ba32326132a0))).map Grid.toRows)
private def box5148_12_gram7_run24 : Option (Grid 12) := box5148_12_gram7_run24Rows.map Grid.ofRows
private theorem box5148_12_gram7_run24_eq : (box5148_12_gram7_run16.bind (run row5148Orientation.signs 8 0xba62ba3232a0a230a620a0b7b0a6b063a6b2b362a062ba326032326132a0a2302130a6b2b362a062ba32326132a0)) = box5148_12_gram7_run24 := by decide +kernel

private def box5148_12_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram7_run24.bind (run row5148Orientation.signs 8 0xba62ba3232a0a230a620a0b7b0a6b063a6b2b362a062ba326032326132a0))).map Grid.toRows)
private def box5148_12_gram7_run32 : Option (Grid 12) := box5148_12_gram7_run32Rows.map Grid.ofRows
private theorem box5148_12_gram7_run32_eq : (box5148_12_gram7_run24.bind (run row5148Orientation.signs 8 0xba62ba3232a0a230a620a0b7b0a6b063a6b2b362a062ba326032326132a0)) = box5148_12_gram7_run32 := by decide +kernel

private def box5148_12_gram7_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram7_run32.bind (run row5148Orientation.signs 7 0xba62ba3232a0a230a620a0b7b0a6))).map Grid.toRows)
private def box5148_12_gram7_run40 : Option (Grid 12) := box5148_12_gram7_run40Rows.map Grid.ofRows
private theorem box5148_12_gram7_run40_eq : (box5148_12_gram7_run32.bind (run row5148Orientation.signs 7 0xba62ba3232a0a230a620a0b7b0a6)) = box5148_12_gram7_run40 := by decide +kernel

private theorem box5148_12_gram7_run : box5148_12_gram1_right.bind (run row5148Orientation.signs 47 0xba62ba3232a0a230a620a0b7b0a6b063a6b2b362a062ba326032326132a0a2302130a6b2b362a062ba32326132a0a2302130a6b2b362a062ba32326132a0a2302130a6b2b362a062ba3232612130a6b2b362ba3232a0a062a073a6b2ba32) = box5148_12_gram7_run40 :=
  run_from_eq row5148Orientation.signs 8 39 0xba62ba3232a0a230a620a0b7b0a6b063a6b2b362a062ba326032326132a0a2302130a6b2b362a062ba32326132a0a2302130a6b2b362a062ba32326132a0a2302130a6b2b362a062ba3232612130a6b2b362ba3232a0a062a073a6b2ba32 box5148_12_gram7_run0_eq (run_from_eq row5148Orientation.signs 8 31 0xba62ba3232a0a230a620a0b7b0a6b063a6b2b362a062ba326032326132a0a2302130a6b2b362a062ba32326132a0a2302130a6b2b362a062ba32326132a0a2302130a6b2b362a062ba3232612130 box5148_12_gram7_run8_eq (run_from_eq row5148Orientation.signs 8 23 0xba62ba3232a0a230a620a0b7b0a6b063a6b2b362a062ba326032326132a0a2302130a6b2b362a062ba32326132a0a2302130a6b2b362a062ba32326132a0 box5148_12_gram7_run16_eq (run_from_eq row5148Orientation.signs 8 15 0xba62ba3232a0a230a620a0b7b0a6b063a6b2b362a062ba326032326132a0a2302130a6b2b362a062ba32326132a0 box5148_12_gram7_run24_eq (run_from_eq row5148Orientation.signs 8 7 0xba62ba3232a0a230a620a0b7b0a6b063a6b2b362a062ba326032326132a0 box5148_12_gram7_run32_eq (box5148_12_gram7_run40_eq)))))

def box5148_12_gram7 : Tree 12 := .close 47 0xba62ba3232a0a230a620a0b7b0a6b063a6b2b362a062ba326032326132a0a2302130a6b2b362a062ba32326132a0a2302130a6b2b362a062ba32326132a0a2302130a6b2b362a062ba3232612130a6b2b362ba3232a0a062a073a6b2ba32
private theorem box5148_12_gram7_checked : box5148_12_gram7.checkToFrom row5148Orientation.signs (fun _ => false) box5148_12_gram1_right = true :=
  Tree.checkToFrom_close_eq box5148_12_gram7_run (by decide +kernel)

def box5148_12_gram1 : Tree 12 := .split 20 0xb3623210213032106032326121303210326121303210326121303210326121303210326121303210 3 10 (-85982480814152) box5148_12_gram2 box5148_12_gram7
theorem box5148_12_gram1_checked : box5148_12_gram1.checkToFrom row5148Orientation.signs (fun _ => false) box5148_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box5148_12_gram1_run box5148_12_gram1_left_eq box5148_12_gram1_right_eq box5148_12_gram2_checked box5148_12_gram7_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
