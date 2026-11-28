module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27784Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27784Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27784 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27784_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27784Pattern row27784Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box27784_1_start : Option (Grid 12) := box27784_1_startRows.map Grid.ofRows
private theorem box27784_1_start_eq : (some (angleStart row27784Pattern row27784Cuts (204157319045446, 204526754952379))) = box27784_1_start := by decide +kernel

private def box27784_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_1_start.bind (run row27784Orientation.signs 10 0x76b24351954154a1b27661a571a4a18492b7a187))).map Grid.toRows)
private def box27784_1_gram0_run0 : Option (Grid 12) := box27784_1_gram0_run0Rows.map Grid.ofRows
private theorem box27784_1_gram0_run0_eq : (box27784_1_start.bind (run row27784Orientation.signs 10 0x76b24351954154a1b27661a571a4a18492b7a187)) = box27784_1_gram0_run0 := by decide +kernel

private theorem box27784_1_gram0_run : box27784_1_start.bind (run row27784Orientation.signs 10 0x76b24351954154a1b27661a571a4a18492b7a187) = box27784_1_gram0_run0 :=
  box27784_1_gram0_run0_eq

private def box27784_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_1_gram0_run0 0 0 3 4 (113652871031062) false).map Grid.toRows)
private def box27784_1_gram0_left : Option (Grid 12) := box27784_1_gram0_leftRows.map Grid.ofRows
private theorem box27784_1_gram0_left_eq : splitChild? row27784Orientation.signs box27784_1_gram0_run0 0 0 3 4 (113652871031062) false = box27784_1_gram0_left := by decide +kernel

private def box27784_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_1_gram0_run0 0 0 3 4 (113652871031062) true).map Grid.toRows)
private def box27784_1_gram0_right : Option (Grid 12) := box27784_1_gram0_rightRows.map Grid.ofRows
private theorem box27784_1_gram0_right_eq : splitChild? row27784Orientation.signs box27784_1_gram0_run0 0 0 3 4 (113652871031062) true = box27784_1_gram0_right := by decide +kernel

private def box27784_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_1_gram0_left.bind (run row27784Orientation.signs 12 0x8271b17552a3b57132a0b193a051b3757384914350435431))).map Grid.toRows)
private def box27784_1_gram1_run0 : Option (Grid 12) := box27784_1_gram1_run0Rows.map Grid.ofRows
private theorem box27784_1_gram1_run0_eq : (box27784_1_gram0_left.bind (run row27784Orientation.signs 12 0x8271b17552a3b57132a0b193a051b3757384914350435431)) = box27784_1_gram1_run0 := by decide +kernel

private theorem box27784_1_gram1_run : box27784_1_gram0_left.bind (run row27784Orientation.signs 12 0x8271b17552a3b57132a0b193a051b3757384914350435431) = box27784_1_gram1_run0 :=
  box27784_1_gram1_run0_eq

private def box27784_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_1_gram1_run0 0 0 3 4 (80422349900579) false).map Grid.toRows)
private def box27784_1_gram1_left : Option (Grid 12) := box27784_1_gram1_leftRows.map Grid.ofRows
private theorem box27784_1_gram1_left_eq : splitChild? row27784Orientation.signs box27784_1_gram1_run0 0 0 3 4 (80422349900579) false = box27784_1_gram1_left := by decide +kernel

private def box27784_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_1_gram1_run0 0 0 3 4 (80422349900579) true).map Grid.toRows)
private def box27784_1_gram1_right : Option (Grid 12) := box27784_1_gram1_rightRows.map Grid.ofRows
private theorem box27784_1_gram1_right_eq : splitChild? row27784Orientation.signs box27784_1_gram1_run0 0 0 3 4 (80422349900579) true = box27784_1_gram1_right := by decide +kernel

private def box27784_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_1_gram1_left.bind (run row27784Orientation.signs 3 0x85a485435431))).map Grid.toRows)
private def box27784_1_gram2_run0 : Option (Grid 12) := box27784_1_gram2_run0Rows.map Grid.ofRows
private theorem box27784_1_gram2_run0_eq : (box27784_1_gram1_left.bind (run row27784Orientation.signs 3 0x85a485435431)) = box27784_1_gram2_run0 := by decide +kernel

private theorem box27784_1_gram2_run : box27784_1_gram1_left.bind (run row27784Orientation.signs 3 0x85a485435431) = box27784_1_gram2_run0 :=
  box27784_1_gram2_run0_eq

def box27784_1_gram2 : Tree 12 := .close 3 0x85a485435431
private theorem box27784_1_gram2_checked : box27784_1_gram2.checkToFrom row27784Orientation.signs (fun _ => false) box27784_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box27784_1_gram2_run (by decide +kernel)

private def box27784_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_1_gram1_right.bind (run row27784Orientation.signs 30 0x85b995b7b597b57685a475a4978495a354a38543b562b28182715271762121808270a940984071a480a470a4a384a184a084b1939143814380434031))).map Grid.toRows)
private def box27784_1_gram3_run0 : Option (Grid 12) := box27784_1_gram3_run0Rows.map Grid.ofRows
private theorem box27784_1_gram3_run0_eq : (box27784_1_gram1_right.bind (run row27784Orientation.signs 30 0x85b995b7b597b57685a475a4978495a354a38543b562b28182715271762121808270a940984071a480a470a4a384a184a084b1939143814380434031)) = box27784_1_gram3_run0 := by decide +kernel

private theorem box27784_1_gram3_run : box27784_1_gram1_right.bind (run row27784Orientation.signs 30 0x85b995b7b597b57685a475a4978495a354a38543b562b28182715271762121808270a940984071a480a470a4a384a184a084b1939143814380434031) = box27784_1_gram3_run0 :=
  box27784_1_gram3_run0_eq

def box27784_1_gram3 : Tree 12 := .close 30 0x85b995b7b597b57685a475a4978495a354a38543b562b28182715271762121808270a940984071a480a470a4a384a184a084b1939143814380434031
private theorem box27784_1_gram3_checked : box27784_1_gram3.checkToFrom row27784Orientation.signs (fun _ => false) box27784_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box27784_1_gram3_run (by decide +kernel)

def box27784_1_gram1 : Tree 12 := .split 12 0x8271b17552a3b57132a0b193a051b3757384914350435431 3 4 (80422349900579) box27784_1_gram2 box27784_1_gram3
private theorem box27784_1_gram1_checked : box27784_1_gram1.checkToFrom row27784Orientation.signs (fun _ => false) box27784_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box27784_1_gram1_run box27784_1_gram1_left_eq box27784_1_gram1_right_eq box27784_1_gram2_checked box27784_1_gram3_checked

private def box27784_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_1_gram0_right.bind (run row27784Orientation.signs 4 0xb175b193b38491a3))).map Grid.toRows)
private def box27784_1_gram4_run0 : Option (Grid 12) := box27784_1_gram4_run0Rows.map Grid.ofRows
private theorem box27784_1_gram4_run0_eq : (box27784_1_gram0_right.bind (run row27784Orientation.signs 4 0xb175b193b38491a3)) = box27784_1_gram4_run0 := by decide +kernel

private theorem box27784_1_gram4_run : box27784_1_gram0_right.bind (run row27784Orientation.signs 4 0xb175b193b38491a3) = box27784_1_gram4_run0 :=
  box27784_1_gram4_run0_eq

private def box27784_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_1_gram4_run0 0 0 3 4 (146883392161545) false).map Grid.toRows)
private def box27784_1_gram4_left : Option (Grid 12) := box27784_1_gram4_leftRows.map Grid.ofRows
private theorem box27784_1_gram4_left_eq : splitChild? row27784Orientation.signs box27784_1_gram4_run0 0 0 3 4 (146883392161545) false = box27784_1_gram4_left := by decide +kernel

private def box27784_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_1_gram4_run0 0 0 3 4 (146883392161545) true).map Grid.toRows)
private def box27784_1_gram4_right : Option (Grid 12) := box27784_1_gram4_rightRows.map Grid.ofRows
private theorem box27784_1_gram4_right_eq : splitChild? row27784Orientation.signs box27784_1_gram4_run0 0 0 3 4 (146883392161545) true = box27784_1_gram4_right := by decide +kernel

private def box27784_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_1_gram4_left.bind (run row27784Orientation.signs 32 0x312032a9a3b892b721b7b26597b4ba84b18452a3a253b562b271b49021303210b7a821b752b6b265ba84b18452a3b072b571b27132a0b490a3b8b7a8ba84b084ba74b072b490b265b07252b6b265b571213052b652a3b193b57192a032a0a940914070a4a084b193b0839143a0438043a341a0414031))).map Grid.toRows)
private def box27784_1_gram5_run0 : Option (Grid 12) := box27784_1_gram5_run0Rows.map Grid.ofRows
private theorem box27784_1_gram5_run0_eq : (box27784_1_gram4_left.bind (run row27784Orientation.signs 32 0x312032a9a3b892b721b7b26597b4ba84b18452a3a253b562b271b49021303210b7a821b752b6b265ba84b18452a3b072b571b27132a0b490a3b8b7a8ba84b084ba74b072b490b265b07252b6b265b571213052b652a3b193b57192a032a0a940914070a4a084b193b0839143a0438043a341a0414031)) = box27784_1_gram5_run0 := by decide +kernel

private def box27784_1_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_1_gram5_run0.bind (run row27784Orientation.signs 27 0x312032a9a3b892b721b7b26597b4ba84b18452a3a253b562b271b49021303210b7a821b752b6b265ba84b18452a3b072b571b27132a0))).map Grid.toRows)
private def box27784_1_gram5_run32 : Option (Grid 12) := box27784_1_gram5_run32Rows.map Grid.ofRows
private theorem box27784_1_gram5_run32_eq : (box27784_1_gram5_run0.bind (run row27784Orientation.signs 27 0x312032a9a3b892b721b7b26597b4ba84b18452a3a253b562b271b49021303210b7a821b752b6b265ba84b18452a3b072b571b27132a0)) = box27784_1_gram5_run32 := by decide +kernel

private theorem box27784_1_gram5_run : box27784_1_gram4_left.bind (run row27784Orientation.signs 59 0x312032a9a3b892b721b7b26597b4ba84b18452a3a253b562b271b49021303210b7a821b752b6b265ba84b18452a3b072b571b27132a0b490a3b8b7a8ba84b084ba74b072b490b265b07252b6b265b571213052b652a3b193b57192a032a0a940914070a4a084b193b0839143a0438043a341a0414031) = box27784_1_gram5_run32 :=
  run_from_eq row27784Orientation.signs 32 27 0x312032a9a3b892b721b7b26597b4ba84b18452a3a253b562b271b49021303210b7a821b752b6b265ba84b18452a3b072b571b27132a0b490a3b8b7a8ba84b084ba74b072b490b265b07252b6b265b571213052b652a3b193b57192a032a0a940914070a4a084b193b0839143a0438043a341a0414031 box27784_1_gram5_run0_eq (box27784_1_gram5_run32_eq)

def box27784_1_gram5 : Tree 12 := .close 59 0x312032a9a3b892b721b7b26597b4ba84b18452a3a253b562b271b49021303210b7a821b752b6b265ba84b18452a3b072b571b27132a0b490a3b8b7a8ba84b084ba74b072b490b265b07252b6b265b571213052b652a3b193b57192a032a0a940914070a4a084b193b0839143a0438043a341a0414031
private theorem box27784_1_gram5_checked : box27784_1_gram5.checkToFrom row27784Orientation.signs (fun _ => false) box27784_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box27784_1_gram5_run (by decide +kernel)

private def box27784_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_1_gram4_right.bind (run row27784Orientation.signs 1 0x8043))).map Grid.toRows)
private def box27784_1_gram6_run0 : Option (Grid 12) := box27784_1_gram6_run0Rows.map Grid.ofRows
private theorem box27784_1_gram6_run0_eq : (box27784_1_gram4_right.bind (run row27784Orientation.signs 1 0x8043)) = box27784_1_gram6_run0 := by decide +kernel

private theorem box27784_1_gram6_run : box27784_1_gram4_right.bind (run row27784Orientation.signs 1 0x8043) = box27784_1_gram6_run0 :=
  box27784_1_gram6_run0_eq

def box27784_1_gram6 : Tree 12 := .close 1 0x8043
private theorem box27784_1_gram6_checked : box27784_1_gram6.checkToFrom row27784Orientation.signs (fun _ => false) box27784_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box27784_1_gram6_run (by decide +kernel)

def box27784_1_gram4 : Tree 12 := .split 4 0xb175b193b38491a3 3 4 (146883392161545) box27784_1_gram5 box27784_1_gram6
private theorem box27784_1_gram4_checked : box27784_1_gram4.checkToFrom row27784Orientation.signs (fun _ => false) box27784_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box27784_1_gram4_run box27784_1_gram4_left_eq box27784_1_gram4_right_eq box27784_1_gram5_checked box27784_1_gram6_checked

def box27784_1_gram0 : Tree 12 := .split 10 0x76b24351954154a1b27661a571a4a18492b7a187 3 4 (113652871031062) box27784_1_gram1 box27784_1_gram4
private theorem box27784_1_gram0_checked : box27784_1_gram0.checkToFrom row27784Orientation.signs (fun _ => false) box27784_1_start = true :=
  Tree.checkToFrom_split_eq box27784_1_gram0_run box27784_1_gram0_left_eq box27784_1_gram0_right_eq box27784_1_gram1_checked box27784_1_gram4_checked

def box27784_1 : CoherenceTree 12 := .box box27784_1_gram0

theorem box27784_1_checked : box27784_1.withAngles row27784Pattern row27784Orientation.signs row27784Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27784Pattern) (s := row27784Orientation.signs) (cuts := row27784Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box27784_1_gram0)
    box27784_1_start_eq box27784_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
