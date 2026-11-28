module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19925Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19925Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19925 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19925_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19925Pattern row19925Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box19925_7_start : Option (Grid 12) := box19925_7_startRows.map Grid.ofRows
private theorem box19925_7_start_eq : (some (angleStart row19925Pattern row19925Cuts (208959985835573, 209329421742506))) = box19925_7_start := by decide +kernel

private def box19925_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19925_7_start.bind (run row19925Orientation.signs 32 0x215321303210215321303210215321303210215321303210a387a18781a5a175a5b372a3a17321532130321086b995b8a3b893b863b8b9a864a863a7b2659574917485b375b385732153547121303210))).map Grid.toRows)
private def box19925_7_gram0_run0 : Option (Grid 12) := box19925_7_gram0_run0Rows.map Grid.ofRows
private theorem box19925_7_gram0_run0_eq : (box19925_7_start.bind (run row19925Orientation.signs 32 0x215321303210215321303210215321303210215321303210a387a18781a5a175a5b372a3a17321532130321086b995b8a3b893b863b8b9a864a863a7b2659574917485b375b385732153547121303210)) = box19925_7_gram0_run0 := by decide +kernel

private def box19925_7_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19925_7_gram0_run0.bind (run row19925Orientation.signs 8 0x21532130321021532130321021532130))).map Grid.toRows)
private def box19925_7_gram0_run32 : Option (Grid 12) := box19925_7_gram0_run32Rows.map Grid.ofRows
private theorem box19925_7_gram0_run32_eq : (box19925_7_gram0_run0.bind (run row19925Orientation.signs 8 0x21532130321021532130321021532130)) = box19925_7_gram0_run32 := by decide +kernel

private theorem box19925_7_gram0_run : box19925_7_start.bind (run row19925Orientation.signs 40 0x215321303210215321303210215321303210215321303210a387a18781a5a175a5b372a3a17321532130321086b995b8a3b893b863b8b9a864a863a7b2659574917485b375b385732153547121303210) = box19925_7_gram0_run32 :=
  run_from_eq row19925Orientation.signs 32 8 0x215321303210215321303210215321303210215321303210a387a18781a5a175a5b372a3a17321532130321086b995b8a3b893b863b8b9a864a863a7b2659574917485b375b385732153547121303210 box19925_7_gram0_run0_eq (box19925_7_gram0_run32_eq)

private def box19925_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19925Orientation.signs box19925_7_gram0_run32 0 0 0 9 (13256931147179) false).map Grid.toRows)
private def box19925_7_gram0_left : Option (Grid 12) := box19925_7_gram0_leftRows.map Grid.ofRows
private theorem box19925_7_gram0_left_eq : splitChild? row19925Orientation.signs box19925_7_gram0_run32 0 0 0 9 (13256931147179) false = box19925_7_gram0_left := by decide +kernel

private def box19925_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19925Orientation.signs box19925_7_gram0_run32 0 0 0 9 (13256931147179) true).map Grid.toRows)
private def box19925_7_gram0_right : Option (Grid 12) := box19925_7_gram0_rightRows.map Grid.ofRows
private theorem box19925_7_gram0_right_eq : splitChild? row19925Orientation.signs box19925_7_gram0_run32 0 0 0 9 (13256931147179) true = box19925_7_gram0_right := by decide +kernel

private def box19925_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19925_7_gram0_left.bind (run row19925Orientation.signs 3 0x5021b253a253))).map Grid.toRows)
private def box19925_7_gram1_run0 : Option (Grid 12) := box19925_7_gram1_run0Rows.map Grid.ofRows
private theorem box19925_7_gram1_run0_eq : (box19925_7_gram0_left.bind (run row19925Orientation.signs 3 0x5021b253a253)) = box19925_7_gram1_run0 := by decide +kernel

private theorem box19925_7_gram1_run : box19925_7_gram0_left.bind (run row19925Orientation.signs 3 0x5021b253a253) = box19925_7_gram1_run0 :=
  box19925_7_gram1_run0_eq

private def box19925_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19925Orientation.signs box19925_7_gram1_run0 0 0 5 9 (-92656149269545) false).map Grid.toRows)
private def box19925_7_gram1_left : Option (Grid 12) := box19925_7_gram1_leftRows.map Grid.ofRows
private theorem box19925_7_gram1_left_eq : splitChild? row19925Orientation.signs box19925_7_gram1_run0 0 0 5 9 (-92656149269545) false = box19925_7_gram1_left := by decide +kernel

private def box19925_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19925Orientation.signs box19925_7_gram1_run0 0 0 5 9 (-92656149269545) true).map Grid.toRows)
private def box19925_7_gram1_right : Option (Grid 12) := box19925_7_gram1_rightRows.map Grid.ofRows
private theorem box19925_7_gram1_right_eq : splitChild? row19925Orientation.signs box19925_7_gram1_run0 0 0 5 9 (-92656149269545) true = box19925_7_gram1_right := by decide +kernel

private def box19925_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19925_7_gram1_left.bind (run row19925Orientation.signs 1 0x5497))).map Grid.toRows)
private def box19925_7_gram2_run0 : Option (Grid 12) := box19925_7_gram2_run0Rows.map Grid.ofRows
private theorem box19925_7_gram2_run0_eq : (box19925_7_gram1_left.bind (run row19925Orientation.signs 1 0x5497)) = box19925_7_gram2_run0 := by decide +kernel

private theorem box19925_7_gram2_run : box19925_7_gram1_left.bind (run row19925Orientation.signs 1 0x5497) = box19925_7_gram2_run0 :=
  box19925_7_gram2_run0_eq

private def box19925_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19925Orientation.signs box19925_7_gram2_run0 0 0 3 6 (-62764217834718) false).map Grid.toRows)
private def box19925_7_gram2_left : Option (Grid 12) := box19925_7_gram2_leftRows.map Grid.ofRows
private theorem box19925_7_gram2_left_eq : splitChild? row19925Orientation.signs box19925_7_gram2_run0 0 0 3 6 (-62764217834718) false = box19925_7_gram2_left := by decide +kernel

private def box19925_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19925Orientation.signs box19925_7_gram2_run0 0 0 3 6 (-62764217834718) true).map Grid.toRows)
private def box19925_7_gram2_right : Option (Grid 12) := box19925_7_gram2_rightRows.map Grid.ofRows
private theorem box19925_7_gram2_right_eq : splitChild? row19925Orientation.signs box19925_7_gram2_run0 0 0 3 6 (-62764217834718) true = box19925_7_gram2_right := by decide +kernel

private def box19925_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19925_7_gram2_left.bind (run row19925Orientation.signs 21 0x71969176917561a476a3a1636398957661a486a376a364806598639886b784b7957665b376a361a36032))).map Grid.toRows)
private def box19925_7_gram3_run0 : Option (Grid 12) := box19925_7_gram3_run0Rows.map Grid.ofRows
private theorem box19925_7_gram3_run0_eq : (box19925_7_gram2_left.bind (run row19925Orientation.signs 21 0x71969176917561a476a3a1636398957661a486a376a364806598639886b784b7957665b376a361a36032)) = box19925_7_gram3_run0 := by decide +kernel

private theorem box19925_7_gram3_run : box19925_7_gram2_left.bind (run row19925Orientation.signs 21 0x71969176917561a476a3a1636398957661a486a376a364806598639886b784b7957665b376a361a36032) = box19925_7_gram3_run0 :=
  box19925_7_gram3_run0_eq

def box19925_7_gram3 : Tree 12 := .close 21 0x71969176917561a476a3a1636398957661a486a376a364806598639886b784b7957665b376a361a36032
private theorem box19925_7_gram3_checked : box19925_7_gram3.checkToFrom row19925Orientation.signs (fun _ => false) box19925_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box19925_7_gram3_run (by decide +kernel)

private def box19925_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19925_7_gram2_right.bind (run row19925Orientation.signs 6 0x4321213042a632a643a5a263))).map Grid.toRows)
private def box19925_7_gram4_run0 : Option (Grid 12) := box19925_7_gram4_run0Rows.map Grid.ofRows
private theorem box19925_7_gram4_run0_eq : (box19925_7_gram2_right.bind (run row19925Orientation.signs 6 0x4321213042a632a643a5a263)) = box19925_7_gram4_run0 := by decide +kernel

private theorem box19925_7_gram4_run : box19925_7_gram2_right.bind (run row19925Orientation.signs 6 0x4321213042a632a643a5a263) = box19925_7_gram4_run0 :=
  box19925_7_gram4_run0_eq

def box19925_7_gram4 : Tree 12 := .close 6 0x4321213042a632a643a5a263
private theorem box19925_7_gram4_checked : box19925_7_gram4.checkToFrom row19925Orientation.signs (fun _ => false) box19925_7_gram2_right = true :=
  Tree.checkToFrom_close_eq box19925_7_gram4_run (by decide +kernel)

def box19925_7_gram2 : Tree 12 := .split 1 0x5497 3 6 (-62764217834718) box19925_7_gram3 box19925_7_gram4
private theorem box19925_7_gram2_checked : box19925_7_gram2.checkToFrom row19925Orientation.signs (fun _ => false) box19925_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box19925_7_gram2_run box19925_7_gram2_left_eq box19925_7_gram2_right_eq box19925_7_gram3_checked box19925_7_gram4_checked

private def box19925_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19925_7_gram1_right.bind (run row19925Orientation.signs 10 0x952092a695b3b983a98393b29052b9a892a6a975))).map Grid.toRows)
private def box19925_7_gram5_run0 : Option (Grid 12) := box19925_7_gram5_run0Rows.map Grid.ofRows
private theorem box19925_7_gram5_run0_eq : (box19925_7_gram1_right.bind (run row19925Orientation.signs 10 0x952092a695b3b983a98393b29052b9a892a6a975)) = box19925_7_gram5_run0 := by decide +kernel

private theorem box19925_7_gram5_run : box19925_7_gram1_right.bind (run row19925Orientation.signs 10 0x952092a695b3b983a98393b29052b9a892a6a975) = box19925_7_gram5_run0 :=
  box19925_7_gram5_run0_eq

def box19925_7_gram5 : Tree 12 := .close 10 0x952092a695b3b983a98393b29052b9a892a6a975
private theorem box19925_7_gram5_checked : box19925_7_gram5.checkToFrom row19925Orientation.signs (fun _ => false) box19925_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box19925_7_gram5_run (by decide +kernel)

def box19925_7_gram1 : Tree 12 := .split 3 0x5021b253a253 5 9 (-92656149269545) box19925_7_gram2 box19925_7_gram5
private theorem box19925_7_gram1_checked : box19925_7_gram1.checkToFrom row19925Orientation.signs (fun _ => false) box19925_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box19925_7_gram1_run box19925_7_gram1_left_eq box19925_7_gram1_right_eq box19925_7_gram2_checked box19925_7_gram5_checked

private def box19925_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19925_7_gram0_right.bind (run row19925Orientation.signs 21 0x321072b3b253a25321303210215321303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box19925_7_gram6_run0 : Option (Grid 12) := box19925_7_gram6_run0Rows.map Grid.ofRows
private theorem box19925_7_gram6_run0_eq : (box19925_7_gram0_right.bind (run row19925Orientation.signs 21 0x321072b3b253a25321303210215321303210215321303210215321303210215321303210215321303210)) = box19925_7_gram6_run0 := by decide +kernel

private theorem box19925_7_gram6_run : box19925_7_gram0_right.bind (run row19925Orientation.signs 21 0x321072b3b253a25321303210215321303210215321303210215321303210215321303210215321303210) = box19925_7_gram6_run0 :=
  box19925_7_gram6_run0_eq

private def box19925_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19925Orientation.signs box19925_7_gram6_run0 0 0 5 9 (-89271194628816) false).map Grid.toRows)
private def box19925_7_gram6_left : Option (Grid 12) := box19925_7_gram6_leftRows.map Grid.ofRows
private theorem box19925_7_gram6_left_eq : splitChild? row19925Orientation.signs box19925_7_gram6_run0 0 0 5 9 (-89271194628816) false = box19925_7_gram6_left := by decide +kernel

private def box19925_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19925Orientation.signs box19925_7_gram6_run0 0 0 5 9 (-89271194628816) true).map Grid.toRows)
private def box19925_7_gram6_right : Option (Grid 12) := box19925_7_gram6_rightRows.map Grid.ofRows
private theorem box19925_7_gram6_right_eq : splitChild? row19925Orientation.signs box19925_7_gram6_run0 0 0 5 9 (-89271194628816) true = box19925_7_gram6_right := by decide +kernel

private def box19925_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19925_7_gram6_left.bind (run row19925Orientation.signs 1 0x5497))).map Grid.toRows)
private def box19925_7_gram7_run0 : Option (Grid 12) := box19925_7_gram7_run0Rows.map Grid.ofRows
private theorem box19925_7_gram7_run0_eq : (box19925_7_gram6_left.bind (run row19925Orientation.signs 1 0x5497)) = box19925_7_gram7_run0 := by decide +kernel

private theorem box19925_7_gram7_run : box19925_7_gram6_left.bind (run row19925Orientation.signs 1 0x5497) = box19925_7_gram7_run0 :=
  box19925_7_gram7_run0_eq

private def box19925_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19925Orientation.signs box19925_7_gram7_run0 0 0 3 6 (-62764217834718) false).map Grid.toRows)
private def box19925_7_gram7_left : Option (Grid 12) := box19925_7_gram7_leftRows.map Grid.ofRows
private theorem box19925_7_gram7_left_eq : splitChild? row19925Orientation.signs box19925_7_gram7_run0 0 0 3 6 (-62764217834718) false = box19925_7_gram7_left := by decide +kernel

private def box19925_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19925Orientation.signs box19925_7_gram7_run0 0 0 3 6 (-62764217834718) true).map Grid.toRows)
private def box19925_7_gram7_right : Option (Grid 12) := box19925_7_gram7_rightRows.map Grid.ofRows
private theorem box19925_7_gram7_right_eq : splitChild? row19925Orientation.signs box19925_7_gram7_run0 0 0 3 6 (-62764217834718) true = box19925_7_gram7_right := by decide +kernel

private def box19925_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19925_7_gram7_left.bind (run row19925Orientation.signs 19 0x71969176917561a476a3a1636398957661a486a376a36598639886b79576647565b376a361a3))).map Grid.toRows)
private def box19925_7_gram8_run0 : Option (Grid 12) := box19925_7_gram8_run0Rows.map Grid.ofRows
private theorem box19925_7_gram8_run0_eq : (box19925_7_gram7_left.bind (run row19925Orientation.signs 19 0x71969176917561a476a3a1636398957661a486a376a36598639886b79576647565b376a361a3)) = box19925_7_gram8_run0 := by decide +kernel

private theorem box19925_7_gram8_run : box19925_7_gram7_left.bind (run row19925Orientation.signs 19 0x71969176917561a476a3a1636398957661a486a376a36598639886b79576647565b376a361a3) = box19925_7_gram8_run0 :=
  box19925_7_gram8_run0_eq

def box19925_7_gram8 : Tree 12 := .close 19 0x71969176917561a476a3a1636398957661a486a376a36598639886b79576647565b376a361a3
private theorem box19925_7_gram8_checked : box19925_7_gram8.checkToFrom row19925Orientation.signs (fun _ => false) box19925_7_gram7_left = true :=
  Tree.checkToFrom_close_eq box19925_7_gram8_run (by decide +kernel)

private def box19925_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19925_7_gram7_right.bind (run row19925Orientation.signs 6 0x4321213042a632a643a5a263))).map Grid.toRows)
private def box19925_7_gram9_run0 : Option (Grid 12) := box19925_7_gram9_run0Rows.map Grid.ofRows
private theorem box19925_7_gram9_run0_eq : (box19925_7_gram7_right.bind (run row19925Orientation.signs 6 0x4321213042a632a643a5a263)) = box19925_7_gram9_run0 := by decide +kernel

private theorem box19925_7_gram9_run : box19925_7_gram7_right.bind (run row19925Orientation.signs 6 0x4321213042a632a643a5a263) = box19925_7_gram9_run0 :=
  box19925_7_gram9_run0_eq

def box19925_7_gram9 : Tree 12 := .close 6 0x4321213042a632a643a5a263
private theorem box19925_7_gram9_checked : box19925_7_gram9.checkToFrom row19925Orientation.signs (fun _ => false) box19925_7_gram7_right = true :=
  Tree.checkToFrom_close_eq box19925_7_gram9_run (by decide +kernel)

def box19925_7_gram7 : Tree 12 := .split 1 0x5497 3 6 (-62764217834718) box19925_7_gram8 box19925_7_gram9
private theorem box19925_7_gram7_checked : box19925_7_gram7.checkToFrom row19925Orientation.signs (fun _ => false) box19925_7_gram6_left = true :=
  Tree.checkToFrom_split_eq box19925_7_gram7_run box19925_7_gram7_left_eq box19925_7_gram7_right_eq box19925_7_gram8_checked box19925_7_gram9_checked

private def box19925_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19925_7_gram6_right.bind (run row19925Orientation.signs 20 0x724142312130321032b9219792a642a6a29643a591a492b3b983a98393b29271b9a892a6a9759175))).map Grid.toRows)
private def box19925_7_gram10_run0 : Option (Grid 12) := box19925_7_gram10_run0Rows.map Grid.ofRows
private theorem box19925_7_gram10_run0_eq : (box19925_7_gram6_right.bind (run row19925Orientation.signs 20 0x724142312130321032b9219792a642a6a29643a591a492b3b983a98393b29271b9a892a6a9759175)) = box19925_7_gram10_run0 := by decide +kernel

private theorem box19925_7_gram10_run : box19925_7_gram6_right.bind (run row19925Orientation.signs 20 0x724142312130321032b9219792a642a6a29643a591a492b3b983a98393b29271b9a892a6a9759175) = box19925_7_gram10_run0 :=
  box19925_7_gram10_run0_eq

def box19925_7_gram10 : Tree 12 := .close 20 0x724142312130321032b9219792a642a6a29643a591a492b3b983a98393b29271b9a892a6a9759175
private theorem box19925_7_gram10_checked : box19925_7_gram10.checkToFrom row19925Orientation.signs (fun _ => false) box19925_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box19925_7_gram10_run (by decide +kernel)

def box19925_7_gram6 : Tree 12 := .split 21 0x321072b3b253a25321303210215321303210215321303210215321303210215321303210215321303210 5 9 (-89271194628816) box19925_7_gram7 box19925_7_gram10
private theorem box19925_7_gram6_checked : box19925_7_gram6.checkToFrom row19925Orientation.signs (fun _ => false) box19925_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box19925_7_gram6_run box19925_7_gram6_left_eq box19925_7_gram6_right_eq box19925_7_gram7_checked box19925_7_gram10_checked

def box19925_7_gram0 : Tree 12 := .split 40 0x215321303210215321303210215321303210215321303210a387a18781a5a175a5b372a3a17321532130321086b995b8a3b893b863b8b9a864a863a7b2659574917485b375b385732153547121303210 0 9 (13256931147179) box19925_7_gram1 box19925_7_gram6
private theorem box19925_7_gram0_checked : box19925_7_gram0.checkToFrom row19925Orientation.signs (fun _ => false) box19925_7_start = true :=
  Tree.checkToFrom_split_eq box19925_7_gram0_run box19925_7_gram0_left_eq box19925_7_gram0_right_eq box19925_7_gram1_checked box19925_7_gram6_checked

def box19925_7 : CoherenceTree 12 := .box box19925_7_gram0

theorem box19925_7_checked : box19925_7.withAngles row19925Pattern row19925Orientation.signs row19925Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19925Pattern) (s := row19925Orientation.signs) (cuts := row19925Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box19925_7_gram0)
    box19925_7_start_eq box19925_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
