module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27645Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27645Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27645 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27645_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27645Pattern row27645Cuts (203787883138514, 205265626766245)))).map Grid.toRows)
private def box27645_0_start : Option (Grid 12) := box27645_0_startRows.map Grid.ofRows
private theorem box27645_0_start_eq : (some (angleStart row27645Pattern row27645Cuts (203787883138514, 205265626766245))) = box27645_0_start := by decide +kernel

private def box27645_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27645_0_start.bind (run row27645Orientation.signs 9 0x3210a092a0722160a29765b3709243616031))).map Grid.toRows)
private def box27645_0_gram0_run0 : Option (Grid 12) := box27645_0_gram0_run0Rows.map Grid.ofRows
private theorem box27645_0_gram0_run0_eq : (box27645_0_start.bind (run row27645Orientation.signs 9 0x3210a092a0722160a29765b3709243616031)) = box27645_0_gram0_run0 := by decide +kernel

private theorem box27645_0_gram0_run : box27645_0_start.bind (run row27645Orientation.signs 9 0x3210a092a0722160a29765b3709243616031) = box27645_0_gram0_run0 :=
  box27645_0_gram0_run0_eq

private def box27645_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27645Orientation.signs box27645_0_gram0_run0 0 0 3 4 (122437440162846) false).map Grid.toRows)
private def box27645_0_gram0_left : Option (Grid 12) := box27645_0_gram0_leftRows.map Grid.ofRows
private theorem box27645_0_gram0_left_eq : splitChild? row27645Orientation.signs box27645_0_gram0_run0 0 0 3 4 (122437440162846) false = box27645_0_gram0_left := by decide +kernel

private def box27645_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27645Orientation.signs box27645_0_gram0_run0 0 0 3 4 (122437440162846) true).map Grid.toRows)
private def box27645_0_gram0_right : Option (Grid 12) := box27645_0_gram0_rightRows.map Grid.ofRows
private theorem box27645_0_gram0_right_eq : splitChild? row27645Orientation.signs box27645_0_gram0_run0 0 0 3 4 (122437440162846) true = box27645_0_gram0_right := by decide +kernel

private def box27645_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27645_0_gram0_left.bind (run row27645Orientation.signs 32 0xa2512130521050a454b35263a1923261a051502121303210a192536152613261213032103261506121306120321032a96094a341a340a1402130321065b3408153614361a0518490a140213061206094804350434081436184903280612060944081849082908043))).map Grid.toRows)
private def box27645_0_gram1_run0 : Option (Grid 12) := box27645_0_gram1_run0Rows.map Grid.ofRows
private theorem box27645_0_gram1_run0_eq : (box27645_0_gram0_left.bind (run row27645Orientation.signs 32 0xa2512130521050a454b35263a1923261a051502121303210a192536152613261213032103261506121306120321032a96094a341a340a1402130321065b3408153614361a0518490a140213061206094804350434081436184903280612060944081849082908043)) = box27645_0_gram1_run0 := by decide +kernel

private def box27645_0_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27645_0_gram1_run0.bind (run row27645Orientation.signs 20 0xa2512130521050a454b35263a1923261a051502121303210a1925361526132612130321032615061))).map Grid.toRows)
private def box27645_0_gram1_run32 : Option (Grid 12) := box27645_0_gram1_run32Rows.map Grid.ofRows
private theorem box27645_0_gram1_run32_eq : (box27645_0_gram1_run0.bind (run row27645Orientation.signs 20 0xa2512130521050a454b35263a1923261a051502121303210a1925361526132612130321032615061)) = box27645_0_gram1_run32 := by decide +kernel

private theorem box27645_0_gram1_run : box27645_0_gram0_left.bind (run row27645Orientation.signs 52 0xa2512130521050a454b35263a1923261a051502121303210a192536152613261213032103261506121306120321032a96094a341a340a1402130321065b3408153614361a0518490a140213061206094804350434081436184903280612060944081849082908043) = box27645_0_gram1_run32 :=
  run_from_eq row27645Orientation.signs 32 20 0xa2512130521050a454b35263a1923261a051502121303210a192536152613261213032103261506121306120321032a96094a341a340a1402130321065b3408153614361a0518490a140213061206094804350434081436184903280612060944081849082908043 box27645_0_gram1_run0_eq (box27645_0_gram1_run32_eq)

def box27645_0_gram1 : Tree 12 := .close 52 0xa2512130521050a454b35263a1923261a051502121303210a192536152613261213032103261506121306120321032a96094a341a340a1402130321065b3408153614361a0518490a140213061206094804350434081436184903280612060944081849082908043
private theorem box27645_0_gram1_checked : box27645_0_gram1.checkToFrom row27645Orientation.signs (fun _ => false) box27645_0_gram0_left = true :=
  Tree.checkToFrom_close_eq box27645_0_gram1_run (by decide +kernel)

private theorem box27645_0_gram2_run : box27645_0_gram0_right.bind (run row27645Orientation.signs 0 0x0) = box27645_0_gram0_right :=
  run_from_zero row27645Orientation.signs 0 box27645_0_gram0_right

private def box27645_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27645Orientation.signs box27645_0_gram0_right 0 0 3 4 (163851533464545) false).map Grid.toRows)
private def box27645_0_gram2_left : Option (Grid 12) := box27645_0_gram2_leftRows.map Grid.ofRows
private theorem box27645_0_gram2_left_eq : splitChild? row27645Orientation.signs box27645_0_gram0_right 0 0 3 4 (163851533464545) false = box27645_0_gram2_left := by decide +kernel

private def box27645_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27645Orientation.signs box27645_0_gram0_right 0 0 3 4 (163851533464545) true).map Grid.toRows)
private def box27645_0_gram2_right : Option (Grid 12) := box27645_0_gram2_rightRows.map Grid.ofRows
private theorem box27645_0_gram2_right_eq : splitChild? row27645Orientation.signs box27645_0_gram0_right 0 0 3 4 (163851533464545) true = box27645_0_gram2_right := by decide +kernel

private def box27645_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27645_0_gram2_left.bind (run row27645Orientation.signs 20 0xa29792b6b976b276b7a476a4a264b2a3ba53a6535361a34174904290a340a1406120639460944031))).map Grid.toRows)
private def box27645_0_gram3_run0 : Option (Grid 12) := box27645_0_gram3_run0Rows.map Grid.ofRows
private theorem box27645_0_gram3_run0_eq : (box27645_0_gram2_left.bind (run row27645Orientation.signs 20 0xa29792b6b976b276b7a476a4a264b2a3ba53a6535361a34174904290a340a1406120639460944031)) = box27645_0_gram3_run0 := by decide +kernel

private theorem box27645_0_gram3_run : box27645_0_gram2_left.bind (run row27645Orientation.signs 20 0xa29792b6b976b276b7a476a4a264b2a3ba53a6535361a34174904290a340a1406120639460944031) = box27645_0_gram3_run0 :=
  box27645_0_gram3_run0_eq

def box27645_0_gram3 : Tree 12 := .close 20 0xa29792b6b976b276b7a476a4a264b2a3ba53a6535361a34174904290a340a1406120639460944031
private theorem box27645_0_gram3_checked : box27645_0_gram3.checkToFrom row27645Orientation.signs (fun _ => false) box27645_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box27645_0_gram3_run (by decide +kernel)

private def box27645_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27645_0_gram2_right.bind (run row27645Orientation.signs 14 0x21a552a35263a392a291a34121303210a19252613261219091849143))).map Grid.toRows)
private def box27645_0_gram4_run0 : Option (Grid 12) := box27645_0_gram4_run0Rows.map Grid.ofRows
private theorem box27645_0_gram4_run0_eq : (box27645_0_gram2_right.bind (run row27645Orientation.signs 14 0x21a552a35263a392a291a34121303210a19252613261219091849143)) = box27645_0_gram4_run0 := by decide +kernel

private theorem box27645_0_gram4_run : box27645_0_gram2_right.bind (run row27645Orientation.signs 14 0x21a552a35263a392a291a34121303210a19252613261219091849143) = box27645_0_gram4_run0 :=
  box27645_0_gram4_run0_eq

def box27645_0_gram4 : Tree 12 := .close 14 0x21a552a35263a392a291a34121303210a19252613261219091849143
private theorem box27645_0_gram4_checked : box27645_0_gram4.checkToFrom row27645Orientation.signs (fun _ => false) box27645_0_gram2_right = true :=
  Tree.checkToFrom_close_eq box27645_0_gram4_run (by decide +kernel)

def box27645_0_gram2 : Tree 12 := .split 0 0x0 3 4 (163851533464545) box27645_0_gram3 box27645_0_gram4
private theorem box27645_0_gram2_checked : box27645_0_gram2.checkToFrom row27645Orientation.signs (fun _ => false) box27645_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box27645_0_gram2_run box27645_0_gram2_left_eq box27645_0_gram2_right_eq box27645_0_gram3_checked box27645_0_gram4_checked

def box27645_0_gram0 : Tree 12 := .split 9 0x3210a092a0722160a29765b3709243616031 3 4 (122437440162846) box27645_0_gram1 box27645_0_gram2
private theorem box27645_0_gram0_checked : box27645_0_gram0.checkToFrom row27645Orientation.signs (fun _ => false) box27645_0_start = true :=
  Tree.checkToFrom_split_eq box27645_0_gram0_run box27645_0_gram0_left_eq box27645_0_gram0_right_eq box27645_0_gram1_checked box27645_0_gram2_checked

def box27645_0 : CoherenceTree 12 := .box box27645_0_gram0

theorem box27645_0_checked : box27645_0.withAngles row27645Pattern row27645Orientation.signs row27645Cuts
    (fun _ _ => false) (203787883138514, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27645Pattern) (s := row27645Orientation.signs) (cuts := row27645Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 205265626766245)) (t := box27645_0_gram0)
    box27645_0_start_eq box27645_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
