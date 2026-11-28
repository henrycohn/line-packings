module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10562Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10562Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10562 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10562_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10562Pattern row10562Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box10562_4_start : Option (Grid 12) := box10562_4_startRows.map Grid.ofRows
private theorem box10562_4_start_eq : (some (angleStart row10562Pattern row10562Cuts (205265626766245, 205635062673177))) = box10562_4_start := by decide +kernel

private def box10562_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_4_start.bind (run row10562Orientation.signs 6 0x213072a842a8658260323260))).map Grid.toRows)
private def box10562_4_gram0_run0 : Option (Grid 12) := box10562_4_gram0_run0Rows.map Grid.ofRows
private theorem box10562_4_gram0_run0_eq : (box10562_4_start.bind (run row10562Orientation.signs 6 0x213072a842a8658260323260)) = box10562_4_gram0_run0 := by decide +kernel

private theorem box10562_4_gram0_run : box10562_4_start.bind (run row10562Orientation.signs 6 0x213072a842a8658260323260) = box10562_4_gram0_run0 :=
  box10562_4_gram0_run0_eq

private def box10562_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_4_gram0_run0 0 0 4 7 (-111770001300544) false).map Grid.toRows)
private def box10562_4_gram0_left : Option (Grid 12) := box10562_4_gram0_leftRows.map Grid.ofRows
private theorem box10562_4_gram0_left_eq : splitChild? row10562Orientation.signs box10562_4_gram0_run0 0 0 4 7 (-111770001300544) false = box10562_4_gram0_left := by decide +kernel

private def box10562_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_4_gram0_run0 0 0 4 7 (-111770001300544) true).map Grid.toRows)
private def box10562_4_gram0_right : Option (Grid 12) := box10562_4_gram0_rightRows.map Grid.ofRows
private theorem box10562_4_gram0_right_eq : splitChild? row10562Orientation.signs box10562_4_gram0_run0 0 0 4 7 (-111770001300544) true = box10562_4_gram0_right := by decide +kernel

private def box10562_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_4_gram0_left.bind (run row10562Orientation.signs 14 0x65b8438085b64031438065b885b665b885b665b8648785b643714031))).map Grid.toRows)
private def box10562_4_gram1_run0 : Option (Grid 12) := box10562_4_gram1_run0Rows.map Grid.ofRows
private theorem box10562_4_gram1_run0_eq : (box10562_4_gram0_left.bind (run row10562Orientation.signs 14 0x65b8438085b64031438065b885b665b885b665b8648785b643714031)) = box10562_4_gram1_run0 := by decide +kernel

private theorem box10562_4_gram1_run : box10562_4_gram0_left.bind (run row10562Orientation.signs 14 0x65b8438085b64031438065b885b665b885b665b8648785b643714031) = box10562_4_gram1_run0 :=
  box10562_4_gram1_run0_eq

private def box10562_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_4_gram1_run0 0 0 3 4 (89990730561891) false).map Grid.toRows)
private def box10562_4_gram1_left : Option (Grid 12) := box10562_4_gram1_leftRows.map Grid.ofRows
private theorem box10562_4_gram1_left_eq : splitChild? row10562Orientation.signs box10562_4_gram1_run0 0 0 3 4 (89990730561891) false = box10562_4_gram1_left := by decide +kernel

private def box10562_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_4_gram1_run0 0 0 3 4 (89990730561891) true).map Grid.toRows)
private def box10562_4_gram1_right : Option (Grid 12) := box10562_4_gram1_rightRows.map Grid.ofRows
private theorem box10562_4_gram1_right_eq : splitChild? row10562Orientation.signs box10562_4_gram1_run0 0 0 3 4 (89990730561891) true = box10562_4_gram1_right := by decide +kernel

private def box10562_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_4_gram1_left.bind (run row10562Orientation.signs 25 0x8231213032102183213032102183814332404210403143804250213040315480438032605082506285b66084648380434031))).map Grid.toRows)
private def box10562_4_gram2_run0 : Option (Grid 12) := box10562_4_gram2_run0Rows.map Grid.ofRows
private theorem box10562_4_gram2_run0_eq : (box10562_4_gram1_left.bind (run row10562Orientation.signs 25 0x8231213032102183213032102183814332404210403143804250213040315480438032605082506285b66084648380434031)) = box10562_4_gram2_run0 := by decide +kernel

private theorem box10562_4_gram2_run : box10562_4_gram1_left.bind (run row10562Orientation.signs 25 0x8231213032102183213032102183814332404210403143804250213040315480438032605082506285b66084648380434031) = box10562_4_gram2_run0 :=
  box10562_4_gram2_run0_eq

def box10562_4_gram2 : Tree 12 := .close 25 0x8231213032102183213032102183814332404210403143804250213040315480438032605082506285b66084648380434031
private theorem box10562_4_gram2_checked : box10562_4_gram2.checkToFrom row10562Orientation.signs (fun _ => false) box10562_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box10562_4_gram2_run (by decide +kernel)

private def box10562_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_4_gram1_right.bind (run row10562Orientation.signs 22 0x40828042423140314250213043104210321021878743814380435082506240317230431085b6608470434031))).map Grid.toRows)
private def box10562_4_gram3_run0 : Option (Grid 12) := box10562_4_gram3_run0Rows.map Grid.ofRows
private theorem box10562_4_gram3_run0_eq : (box10562_4_gram1_right.bind (run row10562Orientation.signs 22 0x40828042423140314250213043104210321021878743814380435082506240317230431085b6608470434031)) = box10562_4_gram3_run0 := by decide +kernel

private theorem box10562_4_gram3_run : box10562_4_gram1_right.bind (run row10562Orientation.signs 22 0x40828042423140314250213043104210321021878743814380435082506240317230431085b6608470434031) = box10562_4_gram3_run0 :=
  box10562_4_gram3_run0_eq

def box10562_4_gram3 : Tree 12 := .close 22 0x40828042423140314250213043104210321021878743814380435082506240317230431085b6608470434031
private theorem box10562_4_gram3_checked : box10562_4_gram3.checkToFrom row10562Orientation.signs (fun _ => false) box10562_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box10562_4_gram3_run (by decide +kernel)

def box10562_4_gram1 : Tree 12 := .split 14 0x65b8438085b64031438065b885b665b885b665b8648785b643714031 3 4 (89990730561891) box10562_4_gram2 box10562_4_gram3
private theorem box10562_4_gram1_checked : box10562_4_gram1.checkToFrom row10562Orientation.signs (fun _ => false) box10562_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box10562_4_gram1_run box10562_4_gram1_left_eq box10562_4_gram1_right_eq box10562_4_gram2_checked box10562_4_gram3_checked

private def box10562_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_4_gram0_right.bind (run row10562Orientation.signs 21 0x65b885b640314380431065b885b640314380431065b885b640314380431065b885b64031438043104031))).map Grid.toRows)
private def box10562_4_gram4_run0 : Option (Grid 12) := box10562_4_gram4_run0Rows.map Grid.ofRows
private theorem box10562_4_gram4_run0_eq : (box10562_4_gram0_right.bind (run row10562Orientation.signs 21 0x65b885b640314380431065b885b640314380431065b885b640314380431065b885b64031438043104031)) = box10562_4_gram4_run0 := by decide +kernel

private theorem box10562_4_gram4_run : box10562_4_gram0_right.bind (run row10562Orientation.signs 21 0x65b885b640314380431065b885b640314380431065b885b640314380431065b885b64031438043104031) = box10562_4_gram4_run0 :=
  box10562_4_gram4_run0_eq

private def box10562_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_4_gram4_run0 0 0 3 4 (91021476941440) false).map Grid.toRows)
private def box10562_4_gram4_left : Option (Grid 12) := box10562_4_gram4_leftRows.map Grid.ofRows
private theorem box10562_4_gram4_left_eq : splitChild? row10562Orientation.signs box10562_4_gram4_run0 0 0 3 4 (91021476941440) false = box10562_4_gram4_left := by decide +kernel

private def box10562_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_4_gram4_run0 0 0 3 4 (91021476941440) true).map Grid.toRows)
private def box10562_4_gram4_right : Option (Grid 12) := box10562_4_gram4_rightRows.map Grid.ofRows
private theorem box10562_4_gram4_right_eq : splitChild? row10562Orientation.signs box10562_4_gram4_run0 0 0 3 4 (91021476941440) true = box10562_4_gram4_right := by decide +kernel

private def box10562_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_4_gram4_left.bind (run row10562Orientation.signs 29 0x823121303210218321303210218381433240421040314380425021305480326085b6608464838043508250624031438065b885b6608464834031))).map Grid.toRows)
private def box10562_4_gram5_run0 : Option (Grid 12) := box10562_4_gram5_run0Rows.map Grid.ofRows
private theorem box10562_4_gram5_run0_eq : (box10562_4_gram4_left.bind (run row10562Orientation.signs 29 0x823121303210218321303210218381433240421040314380425021305480326085b6608464838043508250624031438065b885b6608464834031)) = box10562_4_gram5_run0 := by decide +kernel

private theorem box10562_4_gram5_run : box10562_4_gram4_left.bind (run row10562Orientation.signs 29 0x823121303210218321303210218381433240421040314380425021305480326085b6608464838043508250624031438065b885b6608464834031) = box10562_4_gram5_run0 :=
  box10562_4_gram5_run0_eq

def box10562_4_gram5 : Tree 12 := .close 29 0x823121303210218321303210218381433240421040314380425021305480326085b6608464838043508250624031438065b885b6608464834031
private theorem box10562_4_gram5_checked : box10562_4_gram5.checkToFrom row10562Orientation.signs (fun _ => false) box10562_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box10562_4_gram5_run (by decide +kernel)

private def box10562_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_4_gram4_right.bind (run row10562Orientation.signs 26 0x42804250824042102183814380435082506242314031324021304310421085b68043604340313260431065b885b6604340314310))).map Grid.toRows)
private def box10562_4_gram6_run0 : Option (Grid 12) := box10562_4_gram6_run0Rows.map Grid.ofRows
private theorem box10562_4_gram6_run0_eq : (box10562_4_gram4_right.bind (run row10562Orientation.signs 26 0x42804250824042102183814380435082506242314031324021304310421085b68043604340313260431065b885b6604340314310)) = box10562_4_gram6_run0 := by decide +kernel

private theorem box10562_4_gram6_run : box10562_4_gram4_right.bind (run row10562Orientation.signs 26 0x42804250824042102183814380435082506242314031324021304310421085b68043604340313260431065b885b6604340314310) = box10562_4_gram6_run0 :=
  box10562_4_gram6_run0_eq

def box10562_4_gram6 : Tree 12 := .close 26 0x42804250824042102183814380435082506242314031324021304310421085b68043604340313260431065b885b6604340314310
private theorem box10562_4_gram6_checked : box10562_4_gram6.checkToFrom row10562Orientation.signs (fun _ => false) box10562_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box10562_4_gram6_run (by decide +kernel)

def box10562_4_gram4 : Tree 12 := .split 21 0x65b885b640314380431065b885b640314380431065b885b640314380431065b885b64031438043104031 3 4 (91021476941440) box10562_4_gram5 box10562_4_gram6
private theorem box10562_4_gram4_checked : box10562_4_gram4.checkToFrom row10562Orientation.signs (fun _ => false) box10562_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box10562_4_gram4_run box10562_4_gram4_left_eq box10562_4_gram4_right_eq box10562_4_gram5_checked box10562_4_gram6_checked

def box10562_4_gram0 : Tree 12 := .split 6 0x213072a842a8658260323260 4 7 (-111770001300544) box10562_4_gram1 box10562_4_gram4
private theorem box10562_4_gram0_checked : box10562_4_gram0.checkToFrom row10562Orientation.signs (fun _ => false) box10562_4_start = true :=
  Tree.checkToFrom_split_eq box10562_4_gram0_run box10562_4_gram0_left_eq box10562_4_gram0_right_eq box10562_4_gram1_checked box10562_4_gram4_checked

def box10562_4 : CoherenceTree 12 := .box box10562_4_gram0

theorem box10562_4_checked : box10562_4.withAngles row10562Pattern row10562Orientation.signs row10562Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10562Pattern) (s := row10562Orientation.signs) (cuts := row10562Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box10562_4_gram0)
    box10562_4_start_eq box10562_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
