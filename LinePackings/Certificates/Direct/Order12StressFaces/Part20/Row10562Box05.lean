module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10562Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10562Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10562 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10562_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10562Pattern row10562Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box10562_5_start : Option (Grid 12) := box10562_5_startRows.map Grid.ofRows
private theorem box10562_5_start_eq : (some (angleStart row10562Pattern row10562Cuts (205635062673177, 206004498580110))) = box10562_5_start := by decide +kernel

private def box10562_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_5_start.bind (run row10562Orientation.signs 13 0x40312130431040314380326060324031326072a842a865826032))).map Grid.toRows)
private def box10562_5_gram0_run0 : Option (Grid 12) := box10562_5_gram0_run0Rows.map Grid.ofRows
private theorem box10562_5_gram0_run0_eq : (box10562_5_start.bind (run row10562Orientation.signs 13 0x40312130431040314380326060324031326072a842a865826032)) = box10562_5_gram0_run0 := by decide +kernel

private theorem box10562_5_gram0_run : box10562_5_start.bind (run row10562Orientation.signs 13 0x40312130431040314380326060324031326072a842a865826032) = box10562_5_gram0_run0 :=
  box10562_5_gram0_run0_eq

private def box10562_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_5_gram0_run0 0 0 4 7 (-112494026408898) false).map Grid.toRows)
private def box10562_5_gram0_left : Option (Grid 12) := box10562_5_gram0_leftRows.map Grid.ofRows
private theorem box10562_5_gram0_left_eq : splitChild? row10562Orientation.signs box10562_5_gram0_run0 0 0 4 7 (-112494026408898) false = box10562_5_gram0_left := by decide +kernel

private def box10562_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_5_gram0_run0 0 0 4 7 (-112494026408898) true).map Grid.toRows)
private def box10562_5_gram0_right : Option (Grid 12) := box10562_5_gram0_rightRows.map Grid.ofRows
private theorem box10562_5_gram0_right_eq : splitChild? row10562Orientation.signs box10562_5_gram0_run0 0 0 4 7 (-112494026408898) true = box10562_5_gram0_right := by decide +kernel

private def box10562_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_5_gram0_left.bind (run row10562Orientation.signs 21 0x65b885b665b885b665b885b665b885b6438065b885b665b885b665b885b64031438065b8648785b64371))).map Grid.toRows)
private def box10562_5_gram1_run0 : Option (Grid 12) := box10562_5_gram1_run0Rows.map Grid.ofRows
private theorem box10562_5_gram1_run0_eq : (box10562_5_gram0_left.bind (run row10562Orientation.signs 21 0x65b885b665b885b665b885b665b885b6438065b885b665b885b665b885b64031438065b8648785b64371)) = box10562_5_gram1_run0 := by decide +kernel

private theorem box10562_5_gram1_run : box10562_5_gram0_left.bind (run row10562Orientation.signs 21 0x65b885b665b885b665b885b665b885b6438065b885b665b885b665b885b64031438065b8648785b64371) = box10562_5_gram1_run0 :=
  box10562_5_gram1_run0_eq

private def box10562_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_5_gram1_run0 0 0 3 4 (89912503218963) false).map Grid.toRows)
private def box10562_5_gram1_left : Option (Grid 12) := box10562_5_gram1_leftRows.map Grid.ofRows
private theorem box10562_5_gram1_left_eq : splitChild? row10562Orientation.signs box10562_5_gram1_run0 0 0 3 4 (89912503218963) false = box10562_5_gram1_left := by decide +kernel

private def box10562_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_5_gram1_run0 0 0 3 4 (89912503218963) true).map Grid.toRows)
private def box10562_5_gram1_right : Option (Grid 12) := box10562_5_gram1_rightRows.map Grid.ofRows
private theorem box10562_5_gram1_right_eq : splitChild? row10562Orientation.signs box10562_5_gram1_run0 0 0 3 4 (89912503218963) true = box10562_5_gram1_right := by decide +kernel

private def box10562_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_5_gram1_left.bind (run row10562Orientation.signs 32 0x318281328231213032102183213032102183324021304210814340314380425032402130421080434031548043803260425021306084804350825062603240314380326085b66084648380434031))).map Grid.toRows)
private def box10562_5_gram2_run0 : Option (Grid 12) := box10562_5_gram2_run0Rows.map Grid.ofRows
private theorem box10562_5_gram2_run0_eq : (box10562_5_gram1_left.bind (run row10562Orientation.signs 32 0x318281328231213032102183213032102183324021304210814340314380425032402130421080434031548043803260425021306084804350825062603240314380326085b66084648380434031)) = box10562_5_gram2_run0 := by decide +kernel

private def box10562_5_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_5_gram2_run0.bind (run row10562Orientation.signs 7 0x3182813282312130321021832130))).map Grid.toRows)
private def box10562_5_gram2_run32 : Option (Grid 12) := box10562_5_gram2_run32Rows.map Grid.ofRows
private theorem box10562_5_gram2_run32_eq : (box10562_5_gram2_run0.bind (run row10562Orientation.signs 7 0x3182813282312130321021832130)) = box10562_5_gram2_run32 := by decide +kernel

private theorem box10562_5_gram2_run : box10562_5_gram1_left.bind (run row10562Orientation.signs 39 0x318281328231213032102183213032102183324021304210814340314380425032402130421080434031548043803260425021306084804350825062603240314380326085b66084648380434031) = box10562_5_gram2_run32 :=
  run_from_eq row10562Orientation.signs 32 7 0x318281328231213032102183213032102183324021304210814340314380425032402130421080434031548043803260425021306084804350825062603240314380326085b66084648380434031 box10562_5_gram2_run0_eq (box10562_5_gram2_run32_eq)

def box10562_5_gram2 : Tree 12 := .close 39 0x318281328231213032102183213032102183324021304210814340314380425032402130421080434031548043803260425021306084804350825062603240314380326085b66084648380434031
private theorem box10562_5_gram2_checked : box10562_5_gram2.checkToFrom row10562Orientation.signs (fun _ => false) box10562_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box10562_5_gram2_run (by decide +kernel)

private def box10562_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_5_gram1_right.bind (run row10562Orientation.signs 21 0x821021838143804242314250213043104210321021878743814350825062403172304310608470434031))).map Grid.toRows)
private def box10562_5_gram3_run0 : Option (Grid 12) := box10562_5_gram3_run0Rows.map Grid.ofRows
private theorem box10562_5_gram3_run0_eq : (box10562_5_gram1_right.bind (run row10562Orientation.signs 21 0x821021838143804242314250213043104210321021878743814350825062403172304310608470434031)) = box10562_5_gram3_run0 := by decide +kernel

private theorem box10562_5_gram3_run : box10562_5_gram1_right.bind (run row10562Orientation.signs 21 0x821021838143804242314250213043104210321021878743814350825062403172304310608470434031) = box10562_5_gram3_run0 :=
  box10562_5_gram3_run0_eq

def box10562_5_gram3 : Tree 12 := .close 21 0x821021838143804242314250213043104210321021878743814350825062403172304310608470434031
private theorem box10562_5_gram3_checked : box10562_5_gram3.checkToFrom row10562Orientation.signs (fun _ => false) box10562_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box10562_5_gram3_run (by decide +kernel)

def box10562_5_gram1 : Tree 12 := .split 21 0x65b885b665b885b665b885b665b885b6438065b885b665b885b665b885b64031438065b8648785b64371 3 4 (89912503218963) box10562_5_gram2 box10562_5_gram3
private theorem box10562_5_gram1_checked : box10562_5_gram1.checkToFrom row10562Orientation.signs (fun _ => false) box10562_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box10562_5_gram1_run box10562_5_gram1_left_eq box10562_5_gram1_right_eq box10562_5_gram2_checked box10562_5_gram3_checked

private def box10562_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_5_gram0_right.bind (run row10562Orientation.signs 32 0x65b885b6431065b885b640314380431065b885b640314380431065b885b640314380431065b885b640314380431065b885b640314380431065b885b640314380431065b885b640314380431065b885b640314380431065b885b640314380431065b885b640314380431065b885b6403143804310))).map Grid.toRows)
private def box10562_5_gram4_run0 : Option (Grid 12) := box10562_5_gram4_run0Rows.map Grid.ofRows
private theorem box10562_5_gram4_run0_eq : (box10562_5_gram0_right.bind (run row10562Orientation.signs 32 0x65b885b6431065b885b640314380431065b885b640314380431065b885b640314380431065b885b640314380431065b885b640314380431065b885b640314380431065b885b640314380431065b885b640314380431065b885b640314380431065b885b640314380431065b885b6403143804310)) = box10562_5_gram4_run0 := by decide +kernel

private def box10562_5_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_5_gram4_run0.bind (run row10562Orientation.signs 26 0x65b885b6431065b885b640314380431065b885b640314380431065b885b640314380431065b885b640314380431065b885b64031))).map Grid.toRows)
private def box10562_5_gram4_run32 : Option (Grid 12) := box10562_5_gram4_run32Rows.map Grid.ofRows
private theorem box10562_5_gram4_run32_eq : (box10562_5_gram4_run0.bind (run row10562Orientation.signs 26 0x65b885b6431065b885b640314380431065b885b640314380431065b885b640314380431065b885b640314380431065b885b64031)) = box10562_5_gram4_run32 := by decide +kernel

private theorem box10562_5_gram4_run : box10562_5_gram0_right.bind (run row10562Orientation.signs 58 0x65b885b6431065b885b640314380431065b885b640314380431065b885b640314380431065b885b640314380431065b885b640314380431065b885b640314380431065b885b640314380431065b885b640314380431065b885b640314380431065b885b640314380431065b885b6403143804310) = box10562_5_gram4_run32 :=
  run_from_eq row10562Orientation.signs 32 26 0x65b885b6431065b885b640314380431065b885b640314380431065b885b640314380431065b885b640314380431065b885b640314380431065b885b640314380431065b885b640314380431065b885b640314380431065b885b640314380431065b885b640314380431065b885b6403143804310 box10562_5_gram4_run0_eq (box10562_5_gram4_run32_eq)

private def box10562_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_5_gram4_run32 0 0 3 4 (91899337755125) false).map Grid.toRows)
private def box10562_5_gram4_left : Option (Grid 12) := box10562_5_gram4_leftRows.map Grid.ofRows
private theorem box10562_5_gram4_left_eq : splitChild? row10562Orientation.signs box10562_5_gram4_run32 0 0 3 4 (91899337755125) false = box10562_5_gram4_left := by decide +kernel

private def box10562_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_5_gram4_run32 0 0 3 4 (91899337755125) true).map Grid.toRows)
private def box10562_5_gram4_right : Option (Grid 12) := box10562_5_gram4_rightRows.map Grid.ofRows
private theorem box10562_5_gram4_right_eq : splitChild? row10562Orientation.signs box10562_5_gram4_run32 0 0 3 4 (91899337755125) true = box10562_5_gram4_right := by decide +kernel

private def box10562_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_5_gram4_left.bind (run row10562Orientation.signs 32 0x4321428021304210321021832130321021832130321021832130321021833240213042104031438042503240213080314031548043804250324042108143803140315480438042502130814350825062803140314380326085b66084648381438043603240314380326065b885b660434031))).map Grid.toRows)
private def box10562_5_gram5_run0 : Option (Grid 12) := box10562_5_gram5_run0Rows.map Grid.ofRows
private theorem box10562_5_gram5_run0_eq : (box10562_5_gram4_left.bind (run row10562Orientation.signs 32 0x4321428021304210321021832130321021832130321021832130321021833240213042104031438042503240213080314031548043804250324042108143803140315480438042502130814350825062803140314380326085b66084648381438043603240314380326065b885b660434031)) = box10562_5_gram5_run0 := by decide +kernel

private def box10562_5_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_5_gram5_run0.bind (run row10562Orientation.signs 25 0x4321428021304210321021832130321021832130321021832130321021833240213042104031438042503240213080314031))).map Grid.toRows)
private def box10562_5_gram5_run32 : Option (Grid 12) := box10562_5_gram5_run32Rows.map Grid.ofRows
private theorem box10562_5_gram5_run32_eq : (box10562_5_gram5_run0.bind (run row10562Orientation.signs 25 0x4321428021304210321021832130321021832130321021832130321021833240213042104031438042503240213080314031)) = box10562_5_gram5_run32 := by decide +kernel

private theorem box10562_5_gram5_run : box10562_5_gram4_left.bind (run row10562Orientation.signs 57 0x4321428021304210321021832130321021832130321021832130321021833240213042104031438042503240213080314031548043804250324042108143803140315480438042502130814350825062803140314380326085b66084648381438043603240314380326065b885b660434031) = box10562_5_gram5_run32 :=
  run_from_eq row10562Orientation.signs 32 25 0x4321428021304210321021832130321021832130321021832130321021833240213042104031438042503240213080314031548043804250324042108143803140315480438042502130814350825062803140314380326085b66084648381438043603240314380326065b885b660434031 box10562_5_gram5_run0_eq (box10562_5_gram5_run32_eq)

def box10562_5_gram5 : Tree 12 := .close 57 0x4321428021304210321021832130321021832130321021832130321021833240213042104031438042503240213080314031548043804250324042108143803140315480438042502130814350825062803140314380326085b66084648381438043603240314380326065b885b660434031
private theorem box10562_5_gram5_checked : box10562_5_gram5.checkToFrom row10562Orientation.signs (fun _ => false) box10562_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box10562_5_gram5_run (by decide +kernel)

private def box10562_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_5_gram4_right.bind (run row10562Orientation.signs 13 0x8321218021303210218381438043324043104210403143104031))).map Grid.toRows)
private def box10562_5_gram6_run0 : Option (Grid 12) := box10562_5_gram6_run0Rows.map Grid.ofRows
private theorem box10562_5_gram6_run0_eq : (box10562_5_gram4_right.bind (run row10562Orientation.signs 13 0x8321218021303210218381438043324043104210403143104031)) = box10562_5_gram6_run0 := by decide +kernel

private theorem box10562_5_gram6_run : box10562_5_gram4_right.bind (run row10562Orientation.signs 13 0x8321218021303210218381438043324043104210403143104031) = box10562_5_gram6_run0 :=
  box10562_5_gram6_run0_eq

def box10562_5_gram6 : Tree 12 := .close 13 0x8321218021303210218381438043324043104210403143104031
private theorem box10562_5_gram6_checked : box10562_5_gram6.checkToFrom row10562Orientation.signs (fun _ => false) box10562_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box10562_5_gram6_run (by decide +kernel)

def box10562_5_gram4 : Tree 12 := .split 58 0x65b885b6431065b885b640314380431065b885b640314380431065b885b640314380431065b885b640314380431065b885b640314380431065b885b640314380431065b885b640314380431065b885b640314380431065b885b640314380431065b885b640314380431065b885b6403143804310 3 4 (91899337755125) box10562_5_gram5 box10562_5_gram6
private theorem box10562_5_gram4_checked : box10562_5_gram4.checkToFrom row10562Orientation.signs (fun _ => false) box10562_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box10562_5_gram4_run box10562_5_gram4_left_eq box10562_5_gram4_right_eq box10562_5_gram5_checked box10562_5_gram6_checked

def box10562_5_gram0 : Tree 12 := .split 13 0x40312130431040314380326060324031326072a842a865826032 4 7 (-112494026408898) box10562_5_gram1 box10562_5_gram4
private theorem box10562_5_gram0_checked : box10562_5_gram0.checkToFrom row10562Orientation.signs (fun _ => false) box10562_5_start = true :=
  Tree.checkToFrom_split_eq box10562_5_gram0_run box10562_5_gram0_left_eq box10562_5_gram0_right_eq box10562_5_gram1_checked box10562_5_gram4_checked

def box10562_5 : CoherenceTree 12 := .box box10562_5_gram0

theorem box10562_5_checked : box10562_5.withAngles row10562Pattern row10562Orientation.signs row10562Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10562Pattern) (s := row10562Orientation.signs) (cuts := row10562Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box10562_5_gram0)
    box10562_5_start_eq box10562_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
