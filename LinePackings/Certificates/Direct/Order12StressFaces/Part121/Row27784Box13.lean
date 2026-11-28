module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27784Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27784Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27784 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27784_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27784Pattern row27784Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box27784_13_start : Option (Grid 12) := box27784_13_startRows.map Grid.ofRows
private theorem box27784_13_start_eq : (some (angleStart row27784Pattern row27784Cuts (208590549928640, 208959985835573))) = box27784_13_start := by decide +kernel

private def box27784_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_13_start.bind (run row27784Orientation.signs 5 0x76b254a1a184a187b184))).map Grid.toRows)
private def box27784_13_gram0_run0 : Option (Grid 12) := box27784_13_gram0_run0Rows.map Grid.ofRows
private theorem box27784_13_gram0_run0_eq : (box27784_13_start.bind (run row27784Orientation.signs 5 0x76b254a1a184a187b184)) = box27784_13_gram0_run0 := by decide +kernel

private theorem box27784_13_gram0_run : box27784_13_start.bind (run row27784Orientation.signs 5 0x76b254a1a184a187b184) = box27784_13_gram0_run0 :=
  box27784_13_gram0_run0_eq

private def box27784_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_13_gram0_run0 0 0 3 4 (109258572370361) false).map Grid.toRows)
private def box27784_13_gram0_left : Option (Grid 12) := box27784_13_gram0_leftRows.map Grid.ofRows
private theorem box27784_13_gram0_left_eq : splitChild? row27784Orientation.signs box27784_13_gram0_run0 0 0 3 4 (109258572370361) false = box27784_13_gram0_left := by decide +kernel

private def box27784_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_13_gram0_run0 0 0 3 4 (109258572370361) true).map Grid.toRows)
private def box27784_13_gram0_right : Option (Grid 12) := box27784_13_gram0_rightRows.map Grid.ofRows
private theorem box27784_13_gram0_right_eq : splitChild? row27784Orientation.signs box27784_13_gram0_run0 0 0 3 4 (109258572370361) true = box27784_13_gram0_right := by decide +kernel

private def box27784_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_13_gram0_left.bind (run row27784Orientation.signs 4 0xa051439021305043))).map Grid.toRows)
private def box27784_13_gram1_run0 : Option (Grid 12) := box27784_13_gram1_run0Rows.map Grid.ofRows
private theorem box27784_13_gram1_run0_eq : (box27784_13_gram0_left.bind (run row27784Orientation.signs 4 0xa051439021305043)) = box27784_13_gram1_run0 := by decide +kernel

private theorem box27784_13_gram1_run : box27784_13_gram0_left.bind (run row27784Orientation.signs 4 0xa051439021305043) = box27784_13_gram1_run0 :=
  box27784_13_gram1_run0_eq

private def box27784_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_13_gram1_run0 0 0 3 4 (80156361389618) false).map Grid.toRows)
private def box27784_13_gram1_left : Option (Grid 12) := box27784_13_gram1_leftRows.map Grid.ofRows
private theorem box27784_13_gram1_left_eq : splitChild? row27784Orientation.signs box27784_13_gram1_run0 0 0 3 4 (80156361389618) false = box27784_13_gram1_left := by decide +kernel

private def box27784_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_13_gram1_run0 0 0 3 4 (80156361389618) true).map Grid.toRows)
private def box27784_13_gram1_right : Option (Grid 12) := box27784_13_gram1_rightRows.map Grid.ofRows
private theorem box27784_13_gram1_right_eq : splitChild? row27784Orientation.signs box27784_13_gram1_run0 0 0 3 4 (80156361389618) true = box27784_13_gram1_right := by decide +kernel

private def box27784_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_13_gram1_left.bind (run row27784Orientation.signs 7 0x40a550a4a0844093a08380435431))).map Grid.toRows)
private def box27784_13_gram2_run0 : Option (Grid 12) := box27784_13_gram2_run0Rows.map Grid.ofRows
private theorem box27784_13_gram2_run0_eq : (box27784_13_gram1_left.bind (run row27784Orientation.signs 7 0x40a550a4a0844093a08380435431)) = box27784_13_gram2_run0 := by decide +kernel

private theorem box27784_13_gram2_run : box27784_13_gram1_left.bind (run row27784Orientation.signs 7 0x40a550a4a0844093a08380435431) = box27784_13_gram2_run0 :=
  box27784_13_gram2_run0_eq

def box27784_13_gram2 : Tree 12 := .close 7 0x40a550a4a0844093a08380435431
private theorem box27784_13_gram2_checked : box27784_13_gram2.checkToFrom row27784Orientation.signs (fun _ => false) box27784_13_gram1_left = true :=
  Tree.checkToFrom_close_eq box27784_13_gram2_run (by decide +kernel)

private def box27784_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_13_gram1_right.bind (run row27784Orientation.signs 15 0x8271a05121a021808270984061a571a470a4b384a184a084814380434031))).map Grid.toRows)
private def box27784_13_gram3_run0 : Option (Grid 12) := box27784_13_gram3_run0Rows.map Grid.ofRows
private theorem box27784_13_gram3_run0_eq : (box27784_13_gram1_right.bind (run row27784Orientation.signs 15 0x8271a05121a021808270984061a571a470a4b384a184a084814380434031)) = box27784_13_gram3_run0 := by decide +kernel

private theorem box27784_13_gram3_run : box27784_13_gram1_right.bind (run row27784Orientation.signs 15 0x8271a05121a021808270984061a571a470a4b384a184a084814380434031) = box27784_13_gram3_run0 :=
  box27784_13_gram3_run0_eq

private def box27784_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_13_gram3_run0 0 0 3 4 (94707466879989) false).map Grid.toRows)
private def box27784_13_gram3_left : Option (Grid 12) := box27784_13_gram3_leftRows.map Grid.ofRows
private theorem box27784_13_gram3_left_eq : splitChild? row27784Orientation.signs box27784_13_gram3_run0 0 0 3 4 (94707466879989) false = box27784_13_gram3_left := by decide +kernel

private def box27784_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_13_gram3_run0 0 0 3 4 (94707466879989) true).map Grid.toRows)
private def box27784_13_gram3_right : Option (Grid 12) := box27784_13_gram3_rightRows.map Grid.ofRows
private theorem box27784_13_gram3_right_eq : splitChild? row27784Orientation.signs box27784_13_gram3_run0 0 0 3 4 (94707466879989) true = box27784_13_gram3_right := by decide +kernel

private def box27784_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_13_gram3_left.bind (run row27784Orientation.signs 24 0x21b6617575a454a3b193b2818271762121808270b398b19880a470a4a3847184a084b193984391438143804354314031))).map Grid.toRows)
private def box27784_13_gram4_run0 : Option (Grid 12) := box27784_13_gram4_run0Rows.map Grid.ofRows
private theorem box27784_13_gram4_run0_eq : (box27784_13_gram3_left.bind (run row27784Orientation.signs 24 0x21b6617575a454a3b193b2818271762121808270b398b19880a470a4a3847184a084b193984391438143804354314031)) = box27784_13_gram4_run0 := by decide +kernel

private theorem box27784_13_gram4_run : box27784_13_gram3_left.bind (run row27784Orientation.signs 24 0x21b6617575a454a3b193b2818271762121808270b398b19880a470a4a3847184a084b193984391438143804354314031) = box27784_13_gram4_run0 :=
  box27784_13_gram4_run0_eq

def box27784_13_gram4 : Tree 12 := .close 24 0x21b6617575a454a3b193b2818271762121808270b398b19880a470a4a3847184a084b193984391438143804354314031
private theorem box27784_13_gram4_checked : box27784_13_gram4.checkToFrom row27784Orientation.signs (fun _ => false) box27784_13_gram3_left = true :=
  Tree.checkToFrom_close_eq box27784_13_gram4_run (by decide +kernel)

private def box27784_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_13_gram3_right.bind (run row27784Orientation.signs 19 0x715252b675a454a1b281b5715471827152712180b19871a4a184b19381939843914380434031))).map Grid.toRows)
private def box27784_13_gram5_run0 : Option (Grid 12) := box27784_13_gram5_run0Rows.map Grid.ofRows
private theorem box27784_13_gram5_run0_eq : (box27784_13_gram3_right.bind (run row27784Orientation.signs 19 0x715252b675a454a1b281b5715471827152712180b19871a4a184b19381939843914380434031)) = box27784_13_gram5_run0 := by decide +kernel

private theorem box27784_13_gram5_run : box27784_13_gram3_right.bind (run row27784Orientation.signs 19 0x715252b675a454a1b281b5715471827152712180b19871a4a184b19381939843914380434031) = box27784_13_gram5_run0 :=
  box27784_13_gram5_run0_eq

def box27784_13_gram5 : Tree 12 := .close 19 0x715252b675a454a1b281b5715471827152712180b19871a4a184b19381939843914380434031
private theorem box27784_13_gram5_checked : box27784_13_gram5.checkToFrom row27784Orientation.signs (fun _ => false) box27784_13_gram3_right = true :=
  Tree.checkToFrom_close_eq box27784_13_gram5_run (by decide +kernel)

def box27784_13_gram3 : Tree 12 := .split 15 0x8271a05121a021808270984061a571a470a4b384a184a084814380434031 3 4 (94707466879989) box27784_13_gram4 box27784_13_gram5
private theorem box27784_13_gram3_checked : box27784_13_gram3.checkToFrom row27784Orientation.signs (fun _ => false) box27784_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box27784_13_gram3_run box27784_13_gram3_left_eq box27784_13_gram3_right_eq box27784_13_gram4_checked box27784_13_gram5_checked

def box27784_13_gram1 : Tree 12 := .split 4 0xa051439021305043 3 4 (80156361389618) box27784_13_gram2 box27784_13_gram3
private theorem box27784_13_gram1_checked : box27784_13_gram1.checkToFrom row27784Orientation.signs (fun _ => false) box27784_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box27784_13_gram1_run box27784_13_gram1_left_eq box27784_13_gram1_right_eq box27784_13_gram2_checked box27784_13_gram3_checked

private def box27784_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_13_gram0_right.bind (run row27784Orientation.signs 3 0xba73b3847384))).map Grid.toRows)
private def box27784_13_gram6_run0 : Option (Grid 12) := box27784_13_gram6_run0Rows.map Grid.ofRows
private theorem box27784_13_gram6_run0_eq : (box27784_13_gram0_right.bind (run row27784Orientation.signs 3 0xba73b3847384)) = box27784_13_gram6_run0 := by decide +kernel

private theorem box27784_13_gram6_run : box27784_13_gram0_right.bind (run row27784Orientation.signs 3 0xba73b3847384) = box27784_13_gram6_run0 :=
  box27784_13_gram6_run0_eq

private def box27784_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_13_gram6_run0 0 0 3 4 (131900673873188) false).map Grid.toRows)
private def box27784_13_gram6_left : Option (Grid 12) := box27784_13_gram6_leftRows.map Grid.ofRows
private theorem box27784_13_gram6_left_eq : splitChild? row27784Orientation.signs box27784_13_gram6_run0 0 0 3 4 (131900673873188) false = box27784_13_gram6_left := by decide +kernel

private def box27784_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_13_gram6_run0 0 0 3 4 (131900673873188) true).map Grid.toRows)
private def box27784_13_gram6_right : Option (Grid 12) := box27784_13_gram6_rightRows.map Grid.ofRows
private theorem box27784_13_gram6_right_eq : splitChild? row27784Orientation.signs box27784_13_gram6_run0 0 0 3 4 (131900673873188) true = box27784_13_gram6_right := by decide +kernel

private def box27784_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_13_gram6_left.bind (run row27784Orientation.signs 4 0xa3b8ba84b493a041))).map Grid.toRows)
private def box27784_13_gram7_run0 : Option (Grid 12) := box27784_13_gram7_run0Rows.map Grid.ofRows
private theorem box27784_13_gram7_run0_eq : (box27784_13_gram6_left.bind (run row27784Orientation.signs 4 0xa3b8ba84b493a041)) = box27784_13_gram7_run0 := by decide +kernel

private theorem box27784_13_gram7_run : box27784_13_gram6_left.bind (run row27784Orientation.signs 4 0xa3b8ba84b493a041) = box27784_13_gram7_run0 :=
  box27784_13_gram7_run0_eq

private def box27784_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_13_gram7_run0 0 0 3 4 (120579623121774) false).map Grid.toRows)
private def box27784_13_gram7_left : Option (Grid 12) := box27784_13_gram7_leftRows.map Grid.ofRows
private theorem box27784_13_gram7_left_eq : splitChild? row27784Orientation.signs box27784_13_gram7_run0 0 0 3 4 (120579623121774) false = box27784_13_gram7_left := by decide +kernel

private def box27784_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_13_gram7_run0 0 0 3 4 (120579623121774) true).map Grid.toRows)
private def box27784_13_gram7_right : Option (Grid 12) := box27784_13_gram7_rightRows.map Grid.ofRows
private theorem box27784_13_gram7_right_eq : splitChild? row27784Orientation.signs box27784_13_gram7_run0 0 0 3 4 (120579623121774) true = box27784_13_gram7_right := by decide +kernel

private def box27784_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_13_gram7_left.bind (run row27784Orientation.signs 32 0x52b652a3b273a273b5715371534132a0b7a8ba84b384738475a3a27354a1537132a0b49073a471a4a3847384a184a084b193b08391438143a043904380434031))).map Grid.toRows)
private def box27784_13_gram8_run0 : Option (Grid 12) := box27784_13_gram8_run0Rows.map Grid.ofRows
private theorem box27784_13_gram8_run0_eq : (box27784_13_gram7_left.bind (run row27784Orientation.signs 32 0x52b652a3b273a273b5715371534132a0b7a8ba84b384738475a3a27354a1537132a0b49073a471a4a3847384a184a084b193b08391438143a043904380434031)) = box27784_13_gram8_run0 := by decide +kernel

private theorem box27784_13_gram8_run : box27784_13_gram7_left.bind (run row27784Orientation.signs 32 0x52b652a3b273a273b5715371534132a0b7a8ba84b384738475a3a27354a1537132a0b49073a471a4a3847384a184a084b193b08391438143a043904380434031) = box27784_13_gram8_run0 :=
  box27784_13_gram8_run0_eq

def box27784_13_gram8 : Tree 12 := .close 32 0x52b652a3b273a273b5715371534132a0b7a8ba84b384738475a3a27354a1537132a0b49073a471a4a3847384a184a084b193b08391438143a043904380434031
private theorem box27784_13_gram8_checked : box27784_13_gram8.checkToFrom row27784Orientation.signs (fun _ => false) box27784_13_gram7_left = true :=
  Tree.checkToFrom_close_eq box27784_13_gram8_run (by decide +kernel)

private def box27784_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_13_gram7_right.bind (run row27784Orientation.signs 22 0x52b652a3b273a273b571537132a0a3b8b7a871a4b394b194ba84b4907384b084a0849143b043904380434031))).map Grid.toRows)
private def box27784_13_gram9_run0 : Option (Grid 12) := box27784_13_gram9_run0Rows.map Grid.ofRows
private theorem box27784_13_gram9_run0_eq : (box27784_13_gram7_right.bind (run row27784Orientation.signs 22 0x52b652a3b273a273b571537132a0a3b8b7a871a4b394b194ba84b4907384b084a0849143b043904380434031)) = box27784_13_gram9_run0 := by decide +kernel

private theorem box27784_13_gram9_run : box27784_13_gram7_right.bind (run row27784Orientation.signs 22 0x52b652a3b273a273b571537132a0a3b8b7a871a4b394b194ba84b4907384b084a0849143b043904380434031) = box27784_13_gram9_run0 :=
  box27784_13_gram9_run0_eq

def box27784_13_gram9 : Tree 12 := .close 22 0x52b652a3b273a273b571537132a0a3b8b7a871a4b394b194ba84b4907384b084a0849143b043904380434031
private theorem box27784_13_gram9_checked : box27784_13_gram9.checkToFrom row27784Orientation.signs (fun _ => false) box27784_13_gram7_right = true :=
  Tree.checkToFrom_close_eq box27784_13_gram9_run (by decide +kernel)

def box27784_13_gram7 : Tree 12 := .split 4 0xa3b8ba84b493a041 3 4 (120579623121774) box27784_13_gram8 box27784_13_gram9
private theorem box27784_13_gram7_checked : box27784_13_gram7.checkToFrom row27784Orientation.signs (fun _ => false) box27784_13_gram6_left = true :=
  Tree.checkToFrom_split_eq box27784_13_gram7_run box27784_13_gram7_left_eq box27784_13_gram7_right_eq box27784_13_gram8_checked box27784_13_gram9_checked

private def box27784_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_13_gram6_right.bind (run row27784Orientation.signs 1 0x8043))).map Grid.toRows)
private def box27784_13_gram10_run0 : Option (Grid 12) := box27784_13_gram10_run0Rows.map Grid.ofRows
private theorem box27784_13_gram10_run0_eq : (box27784_13_gram6_right.bind (run row27784Orientation.signs 1 0x8043)) = box27784_13_gram10_run0 := by decide +kernel

private theorem box27784_13_gram10_run : box27784_13_gram6_right.bind (run row27784Orientation.signs 1 0x8043) = box27784_13_gram10_run0 :=
  box27784_13_gram10_run0_eq

def box27784_13_gram10 : Tree 12 := .close 1 0x8043
private theorem box27784_13_gram10_checked : box27784_13_gram10.checkToFrom row27784Orientation.signs (fun _ => false) box27784_13_gram6_right = true :=
  Tree.checkToFrom_close_eq box27784_13_gram10_run (by decide +kernel)

def box27784_13_gram6 : Tree 12 := .split 3 0xba73b3847384 3 4 (131900673873188) box27784_13_gram7 box27784_13_gram10
private theorem box27784_13_gram6_checked : box27784_13_gram6.checkToFrom row27784Orientation.signs (fun _ => false) box27784_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box27784_13_gram6_run box27784_13_gram6_left_eq box27784_13_gram6_right_eq box27784_13_gram7_checked box27784_13_gram10_checked

def box27784_13_gram0 : Tree 12 := .split 5 0x76b254a1a184a187b184 3 4 (109258572370361) box27784_13_gram1 box27784_13_gram6
private theorem box27784_13_gram0_checked : box27784_13_gram0.checkToFrom row27784Orientation.signs (fun _ => false) box27784_13_start = true :=
  Tree.checkToFrom_split_eq box27784_13_gram0_run box27784_13_gram0_left_eq box27784_13_gram0_right_eq box27784_13_gram1_checked box27784_13_gram6_checked

def box27784_13 : CoherenceTree 12 := .box box27784_13_gram0

theorem box27784_13_checked : box27784_13.withAngles row27784Pattern row27784Orientation.signs row27784Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27784Pattern) (s := row27784Orientation.signs) (cuts := row27784Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box27784_13_gram0)
    box27784_13_start_eq box27784_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
