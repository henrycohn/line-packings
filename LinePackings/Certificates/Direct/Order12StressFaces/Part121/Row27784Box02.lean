module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27784Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27784Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27784 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27784_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27784Pattern row27784Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box27784_2_start : Option (Grid 12) := box27784_2_startRows.map Grid.ofRows
private theorem box27784_2_start_eq : (some (angleStart row27784Pattern row27784Cuts (204526754952379, 204896190859312))) = box27784_2_start := by decide +kernel

private def box27784_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_2_start.bind (run row27784Orientation.signs 8 0x76b254a1547161a571a4a18492b7a187))).map Grid.toRows)
private def box27784_2_gram0_run0 : Option (Grid 12) := box27784_2_gram0_run0Rows.map Grid.ofRows
private theorem box27784_2_gram0_run0_eq : (box27784_2_start.bind (run row27784Orientation.signs 8 0x76b254a1547161a571a4a18492b7a187)) = box27784_2_gram0_run0 := by decide +kernel

private theorem box27784_2_gram0_run : box27784_2_start.bind (run row27784Orientation.signs 8 0x76b254a1547161a571a4a18492b7a187) = box27784_2_gram0_run0 :=
  box27784_2_gram0_run0_eq

private def box27784_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_2_gram0_run0 0 0 3 4 (113052901961875) false).map Grid.toRows)
private def box27784_2_gram0_left : Option (Grid 12) := box27784_2_gram0_leftRows.map Grid.ofRows
private theorem box27784_2_gram0_left_eq : splitChild? row27784Orientation.signs box27784_2_gram0_run0 0 0 3 4 (113052901961875) false = box27784_2_gram0_left := by decide +kernel

private def box27784_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_2_gram0_run0 0 0 3 4 (113052901961875) true).map Grid.toRows)
private def box27784_2_gram0_right : Option (Grid 12) := box27784_2_gram0_rightRows.map Grid.ofRows
private theorem box27784_2_gram0_right_eq : splitChild? row27784Orientation.signs box27784_2_gram0_run0 0 0 3 4 (113052901961875) true = box27784_2_gram0_right := by decide +kernel

private def box27784_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_2_gram0_left.bind (run row27784Orientation.signs 2 0xa0515043))).map Grid.toRows)
private def box27784_2_gram1_run0 : Option (Grid 12) := box27784_2_gram1_run0Rows.map Grid.ofRows
private theorem box27784_2_gram1_run0_eq : (box27784_2_gram0_left.bind (run row27784Orientation.signs 2 0xa0515043)) = box27784_2_gram1_run0 := by decide +kernel

private theorem box27784_2_gram1_run : box27784_2_gram0_left.bind (run row27784Orientation.signs 2 0xa0515043) = box27784_2_gram1_run0 :=
  box27784_2_gram1_run0_eq

private def box27784_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_2_gram1_run0 0 0 3 4 (79990654120832) false).map Grid.toRows)
private def box27784_2_gram1_left : Option (Grid 12) := box27784_2_gram1_leftRows.map Grid.ofRows
private theorem box27784_2_gram1_left_eq : splitChild? row27784Orientation.signs box27784_2_gram1_run0 0 0 3 4 (79990654120832) false = box27784_2_gram1_left := by decide +kernel

private def box27784_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_2_gram1_run0 0 0 3 4 (79990654120832) true).map Grid.toRows)
private def box27784_2_gram1_right : Option (Grid 12) := box27784_2_gram1_rightRows.map Grid.ofRows
private theorem box27784_2_gram1_right_eq : splitChild? row27784Orientation.signs box27784_2_gram1_run0 0 0 3 4 (79990654120832) true = box27784_2_gram1_right := by decide +kernel

private def box27784_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_2_gram1_left.bind (run row27784Orientation.signs 4 0x85a454a385435431))).map Grid.toRows)
private def box27784_2_gram2_run0 : Option (Grid 12) := box27784_2_gram2_run0Rows.map Grid.ofRows
private theorem box27784_2_gram2_run0_eq : (box27784_2_gram1_left.bind (run row27784Orientation.signs 4 0x85a454a385435431)) = box27784_2_gram2_run0 := by decide +kernel

private theorem box27784_2_gram2_run : box27784_2_gram1_left.bind (run row27784Orientation.signs 4 0x85a454a385435431) = box27784_2_gram2_run0 :=
  box27784_2_gram2_run0_eq

def box27784_2_gram2 : Tree 12 := .close 4 0x85a454a385435431
private theorem box27784_2_gram2_checked : box27784_2_gram2.checkToFrom row27784Orientation.signs (fun _ => false) box27784_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box27784_2_gram2_run (by decide +kernel)

private def box27784_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_2_gram1_right.bind (run row27784Orientation.signs 32 0xb072b76276b1b781b2818271b2612180b098b276b176617575a471a480a4a18454a390a3b1938193b0838271a051762121808270984071a480a470a4b384a384a184a0849143814380434031))).map Grid.toRows)
private def box27784_2_gram3_run0 : Option (Grid 12) := box27784_2_gram3_run0Rows.map Grid.ofRows
private theorem box27784_2_gram3_run0_eq : (box27784_2_gram1_right.bind (run row27784Orientation.signs 32 0xb072b76276b1b781b2818271b2612180b098b276b176617575a471a480a4a18454a390a3b1938193b0838271a051762121808270984071a480a470a4b384a384a184a0849143814380434031)) = box27784_2_gram3_run0 := by decide +kernel

private def box27784_2_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_2_gram3_run0.bind (run row27784Orientation.signs 6 0xb072b76276b1b781b2818271))).map Grid.toRows)
private def box27784_2_gram3_run32 : Option (Grid 12) := box27784_2_gram3_run32Rows.map Grid.ofRows
private theorem box27784_2_gram3_run32_eq : (box27784_2_gram3_run0.bind (run row27784Orientation.signs 6 0xb072b76276b1b781b2818271)) = box27784_2_gram3_run32 := by decide +kernel

private theorem box27784_2_gram3_run : box27784_2_gram1_right.bind (run row27784Orientation.signs 38 0xb072b76276b1b781b2818271b2612180b098b276b176617575a471a480a4a18454a390a3b1938193b0838271a051762121808270984071a480a470a4b384a384a184a0849143814380434031) = box27784_2_gram3_run32 :=
  run_from_eq row27784Orientation.signs 32 6 0xb072b76276b1b781b2818271b2612180b098b276b176617575a471a480a4a18454a390a3b1938193b0838271a051762121808270984071a480a470a4b384a384a184a0849143814380434031 box27784_2_gram3_run0_eq (box27784_2_gram3_run32_eq)

def box27784_2_gram3 : Tree 12 := .close 38 0xb072b76276b1b781b2818271b2612180b098b276b176617575a471a480a4a18454a390a3b1938193b0838271a051762121808270984071a480a470a4b384a384a184a0849143814380434031
private theorem box27784_2_gram3_checked : box27784_2_gram3.checkToFrom row27784Orientation.signs (fun _ => false) box27784_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box27784_2_gram3_run (by decide +kernel)

def box27784_2_gram1 : Tree 12 := .split 2 0xa0515043 3 4 (79990654120832) box27784_2_gram2 box27784_2_gram3
private theorem box27784_2_gram1_checked : box27784_2_gram1.checkToFrom row27784Orientation.signs (fun _ => false) box27784_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box27784_2_gram1_run box27784_2_gram1_left_eq box27784_2_gram1_right_eq box27784_2_gram2_checked box27784_2_gram3_checked

private def box27784_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_2_gram0_right.bind (run row27784Orientation.signs 1 0xb384))).map Grid.toRows)
private def box27784_2_gram4_run0 : Option (Grid 12) := box27784_2_gram4_run0Rows.map Grid.ofRows
private theorem box27784_2_gram4_run0_eq : (box27784_2_gram0_right.bind (run row27784Orientation.signs 1 0xb384)) = box27784_2_gram4_run0 := by decide +kernel

private theorem box27784_2_gram4_run : box27784_2_gram0_right.bind (run row27784Orientation.signs 1 0xb384) = box27784_2_gram4_run0 :=
  box27784_2_gram4_run0_eq

private def box27784_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_2_gram4_run0 0 0 3 4 (146115149802918) false).map Grid.toRows)
private def box27784_2_gram4_left : Option (Grid 12) := box27784_2_gram4_leftRows.map Grid.ofRows
private theorem box27784_2_gram4_left_eq : splitChild? row27784Orientation.signs box27784_2_gram4_run0 0 0 3 4 (146115149802918) false = box27784_2_gram4_left := by decide +kernel

private def box27784_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_2_gram4_run0 0 0 3 4 (146115149802918) true).map Grid.toRows)
private def box27784_2_gram4_right : Option (Grid 12) := box27784_2_gram4_rightRows.map Grid.ofRows
private theorem box27784_2_gram4_right_eq : splitChild? row27784Orientation.signs box27784_2_gram4_run0 0 0 3 4 (146115149802918) true = box27784_2_gram4_right := by decide +kernel

private def box27784_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_2_gram4_left.bind (run row27784Orientation.signs 17 0x76b2b26552b6b265b5712130b17552a3b19332a0a940a08491438043a341a0414031))).map Grid.toRows)
private def box27784_2_gram5_run0 : Option (Grid 12) := box27784_2_gram5_run0Rows.map Grid.ofRows
private theorem box27784_2_gram5_run0_eq : (box27784_2_gram4_left.bind (run row27784Orientation.signs 17 0x76b2b26552b6b265b5712130b17552a3b19332a0a940a08491438043a341a0414031)) = box27784_2_gram5_run0 := by decide +kernel

private theorem box27784_2_gram5_run : box27784_2_gram4_left.bind (run row27784Orientation.signs 17 0x76b2b26552b6b265b5712130b17552a3b19332a0a940a08491438043a341a0414031) = box27784_2_gram5_run0 :=
  box27784_2_gram5_run0_eq

private def box27784_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_2_gram5_run0 0 0 3 4 (129584025882396) false).map Grid.toRows)
private def box27784_2_gram5_left : Option (Grid 12) := box27784_2_gram5_leftRows.map Grid.ofRows
private theorem box27784_2_gram5_left_eq : splitChild? row27784Orientation.signs box27784_2_gram5_run0 0 0 3 4 (129584025882396) false = box27784_2_gram5_left := by decide +kernel

private def box27784_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_2_gram5_run0 0 0 3 4 (129584025882396) true).map Grid.toRows)
private def box27784_2_gram5_right : Option (Grid 12) := box27784_2_gram5_rightRows.map Grid.ofRows
private theorem box27784_2_gram5_right_eq : splitChild? row27784Orientation.signs box27784_2_gram5_run0 0 0 3 4 (129584025882396) true = box27784_2_gram5_right := by decide +kernel

private def box27784_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_2_gram5_left.bind (run row27784Orientation.signs 16 0x52b652a3a273b571b27121808270327073a470a4a3847384a084b19391438043))).map Grid.toRows)
private def box27784_2_gram6_run0 : Option (Grid 12) := box27784_2_gram6_run0Rows.map Grid.ofRows
private theorem box27784_2_gram6_run0_eq : (box27784_2_gram5_left.bind (run row27784Orientation.signs 16 0x52b652a3a273b571b27121808270327073a470a4a3847384a084b19391438043)) = box27784_2_gram6_run0 := by decide +kernel

private theorem box27784_2_gram6_run : box27784_2_gram5_left.bind (run row27784Orientation.signs 16 0x52b652a3a273b571b27121808270327073a470a4a3847384a084b19391438043) = box27784_2_gram6_run0 :=
  box27784_2_gram6_run0_eq

def box27784_2_gram6 : Tree 12 := .close 16 0x52b652a3a273b571b27121808270327073a470a4a3847384a084b19391438043
private theorem box27784_2_gram6_checked : box27784_2_gram6.checkToFrom row27784Orientation.signs (fun _ => false) box27784_2_gram5_left = true :=
  Tree.checkToFrom_close_eq box27784_2_gram6_run (by decide +kernel)

private def box27784_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_2_gram5_right.bind (run row27784Orientation.signs 32 0x10b6b0a6a096b176a6b561a560b4b194ba84a684b084a693769296726472637260729762b56286b176b1648196718671b5716371b27192a042a032a0b490a940b7a8b1756175b26597b471a470a4ba847384b084a08475a352a3ba93b493b193a1938193b0839843914390438043a341734153414031))).map Grid.toRows)
private def box27784_2_gram7_run0 : Option (Grid 12) := box27784_2_gram7_run0Rows.map Grid.ofRows
private theorem box27784_2_gram7_run0_eq : (box27784_2_gram5_right.bind (run row27784Orientation.signs 32 0x10b6b0a6a096b176a6b561a560b4b194ba84a684b084a693769296726472637260729762b56286b176b1648196718671b5716371b27192a042a032a0b490a940b7a8b1756175b26597b471a470a4ba847384b084a08475a352a3ba93b493b193a1938193b0839843914390438043a341734153414031)) = box27784_2_gram7_run0 := by decide +kernel

private def box27784_2_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_2_gram7_run0.bind (run row27784Orientation.signs 27 0x10b6b0a6a096b176a6b561a560b4b194ba84a684b084a693769296726472637260729762b56286b176b1648196718671b5716371b271))).map Grid.toRows)
private def box27784_2_gram7_run32 : Option (Grid 12) := box27784_2_gram7_run32Rows.map Grid.ofRows
private theorem box27784_2_gram7_run32_eq : (box27784_2_gram7_run0.bind (run row27784Orientation.signs 27 0x10b6b0a6a096b176a6b561a560b4b194ba84a684b084a693769296726472637260729762b56286b176b1648196718671b5716371b271)) = box27784_2_gram7_run32 := by decide +kernel

private theorem box27784_2_gram7_run : box27784_2_gram5_right.bind (run row27784Orientation.signs 59 0x10b6b0a6a096b176a6b561a560b4b194ba84a684b084a693769296726472637260729762b56286b176b1648196718671b5716371b27192a042a032a0b490a940b7a8b1756175b26597b471a470a4ba847384b084a08475a352a3ba93b493b193a1938193b0839843914390438043a341734153414031) = box27784_2_gram7_run32 :=
  run_from_eq row27784Orientation.signs 32 27 0x10b6b0a6a096b176a6b561a560b4b194ba84a684b084a693769296726472637260729762b56286b176b1648196718671b5716371b27192a042a032a0b490a940b7a8b1756175b26597b471a470a4ba847384b084a08475a352a3ba93b493b193a1938193b0839843914390438043a341734153414031 box27784_2_gram7_run0_eq (box27784_2_gram7_run32_eq)

def box27784_2_gram7 : Tree 12 := .close 59 0x10b6b0a6a096b176a6b561a560b4b194ba84a684b084a693769296726472637260729762b56286b176b1648196718671b5716371b27192a042a032a0b490a940b7a8b1756175b26597b471a470a4ba847384b084a08475a352a3ba93b493b193a1938193b0839843914390438043a341734153414031
private theorem box27784_2_gram7_checked : box27784_2_gram7.checkToFrom row27784Orientation.signs (fun _ => false) box27784_2_gram5_right = true :=
  Tree.checkToFrom_close_eq box27784_2_gram7_run (by decide +kernel)

def box27784_2_gram5 : Tree 12 := .split 17 0x76b2b26552b6b265b5712130b17552a3b19332a0a940a08491438043a341a0414031 3 4 (129584025882396) box27784_2_gram6 box27784_2_gram7
private theorem box27784_2_gram5_checked : box27784_2_gram5.checkToFrom row27784Orientation.signs (fun _ => false) box27784_2_gram4_left = true :=
  Tree.checkToFrom_split_eq box27784_2_gram5_run box27784_2_gram5_left_eq box27784_2_gram5_right_eq box27784_2_gram6_checked box27784_2_gram7_checked

private def box27784_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_2_gram4_right.bind (run row27784Orientation.signs 1 0x8043))).map Grid.toRows)
private def box27784_2_gram8_run0 : Option (Grid 12) := box27784_2_gram8_run0Rows.map Grid.ofRows
private theorem box27784_2_gram8_run0_eq : (box27784_2_gram4_right.bind (run row27784Orientation.signs 1 0x8043)) = box27784_2_gram8_run0 := by decide +kernel

private theorem box27784_2_gram8_run : box27784_2_gram4_right.bind (run row27784Orientation.signs 1 0x8043) = box27784_2_gram8_run0 :=
  box27784_2_gram8_run0_eq

def box27784_2_gram8 : Tree 12 := .close 1 0x8043
private theorem box27784_2_gram8_checked : box27784_2_gram8.checkToFrom row27784Orientation.signs (fun _ => false) box27784_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box27784_2_gram8_run (by decide +kernel)

def box27784_2_gram4 : Tree 12 := .split 1 0xb384 3 4 (146115149802918) box27784_2_gram5 box27784_2_gram8
private theorem box27784_2_gram4_checked : box27784_2_gram4.checkToFrom row27784Orientation.signs (fun _ => false) box27784_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box27784_2_gram4_run box27784_2_gram4_left_eq box27784_2_gram4_right_eq box27784_2_gram5_checked box27784_2_gram8_checked

def box27784_2_gram0 : Tree 12 := .split 8 0x76b254a1547161a571a4a18492b7a187 3 4 (113052901961875) box27784_2_gram1 box27784_2_gram4
private theorem box27784_2_gram0_checked : box27784_2_gram0.checkToFrom row27784Orientation.signs (fun _ => false) box27784_2_start = true :=
  Tree.checkToFrom_split_eq box27784_2_gram0_run box27784_2_gram0_left_eq box27784_2_gram0_right_eq box27784_2_gram1_checked box27784_2_gram4_checked

def box27784_2 : CoherenceTree 12 := .box box27784_2_gram0

theorem box27784_2_checked : box27784_2.withAngles row27784Pattern row27784Orientation.signs row27784Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27784Pattern) (s := row27784Orientation.signs) (cuts := row27784Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box27784_2_gram0)
    box27784_2_start_eq box27784_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
