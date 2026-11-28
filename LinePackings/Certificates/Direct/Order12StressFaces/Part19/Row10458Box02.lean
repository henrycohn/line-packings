module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10458 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10458_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10458Pattern row10458Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box10458_2_start : Option (Grid 12) := box10458_2_startRows.map Grid.ofRows
private theorem box10458_2_start_eq : (some (angleStart row10458Pattern row10458Cuts (205265626766245, 205635062673177))) = box10458_2_start := by decide +kernel

private def box10458_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_2_start.bind (run row10458Orientation.signs 8 0x82964271213086ba4297429692763270))).map Grid.toRows)
private def box10458_2_gram0_run0 : Option (Grid 12) := box10458_2_gram0_run0Rows.map Grid.ofRows
private theorem box10458_2_gram0_run0_eq : (box10458_2_start.bind (run row10458Orientation.signs 8 0x82964271213086ba4297429692763270)) = box10458_2_gram0_run0 := by decide +kernel

private theorem box10458_2_gram0_run : box10458_2_start.bind (run row10458Orientation.signs 8 0x82964271213086ba4297429692763270) = box10458_2_gram0_run0 :=
  box10458_2_gram0_run0_eq

private def box10458_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_2_gram0_run0 0 0 3 9 (-115189657114436) false).map Grid.toRows)
private def box10458_2_gram0_left : Option (Grid 12) := box10458_2_gram0_leftRows.map Grid.ofRows
private theorem box10458_2_gram0_left_eq : splitChild? row10458Orientation.signs box10458_2_gram0_run0 0 0 3 9 (-115189657114436) false = box10458_2_gram0_left := by decide +kernel

private def box10458_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_2_gram0_run0 0 0 3 9 (-115189657114436) true).map Grid.toRows)
private def box10458_2_gram0_right : Option (Grid 12) := box10458_2_gram0_rightRows.map Grid.ofRows
private theorem box10458_2_gram0_right_eq : splitChild? row10458Orientation.signs box10458_2_gram0_run0 0 0 3 9 (-115189657114436) true = box10458_2_gram0_right := by decide +kernel

private def box10458_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_2_gram0_left.bind (run row10458Orientation.signs 5 0x43804031438043914031))).map Grid.toRows)
private def box10458_2_gram1_run0 : Option (Grid 12) := box10458_2_gram1_run0Rows.map Grid.ofRows
private theorem box10458_2_gram1_run0_eq : (box10458_2_gram0_left.bind (run row10458Orientation.signs 5 0x43804031438043914031)) = box10458_2_gram1_run0 := by decide +kernel

private theorem box10458_2_gram1_run : box10458_2_gram0_left.bind (run row10458Orientation.signs 5 0x43804031438043914031) = box10458_2_gram1_run0 :=
  box10458_2_gram1_run0_eq

private def box10458_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_2_gram1_run0 0 0 3 4 (88544157718465) false).map Grid.toRows)
private def box10458_2_gram1_left : Option (Grid 12) := box10458_2_gram1_leftRows.map Grid.ofRows
private theorem box10458_2_gram1_left_eq : splitChild? row10458Orientation.signs box10458_2_gram1_run0 0 0 3 4 (88544157718465) false = box10458_2_gram1_left := by decide +kernel

private def box10458_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_2_gram1_run0 0 0 3 4 (88544157718465) true).map Grid.toRows)
private def box10458_2_gram1_right : Option (Grid 12) := box10458_2_gram1_rightRows.map Grid.ofRows
private theorem box10458_2_gram1_right_eq : splitChild? row10458Orientation.signs box10458_2_gram1_run0 0 0 3 4 (88544157718465) true = box10458_2_gram1_right := by decide +kernel

private def box10458_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_2_gram1_left.bind (run row10458Orientation.signs 16 0x9821217021988296928698738143704392718241438042702170874070434031))).map Grid.toRows)
private def box10458_2_gram2_run0 : Option (Grid 12) := box10458_2_gram2_run0Rows.map Grid.ofRows
private theorem box10458_2_gram2_run0_eq : (box10458_2_gram1_left.bind (run row10458Orientation.signs 16 0x9821217021988296928698738143704392718241438042702170874070434031)) = box10458_2_gram2_run0 := by decide +kernel

private theorem box10458_2_gram2_run : box10458_2_gram1_left.bind (run row10458Orientation.signs 16 0x9821217021988296928698738143704392718241438042702170874070434031) = box10458_2_gram2_run0 :=
  box10458_2_gram2_run0_eq

def box10458_2_gram2 : Tree 12 := .close 16 0x9821217021988296928698738143704392718241438042702170874070434031
private theorem box10458_2_gram2_checked : box10458_2_gram2.checkToFrom row10458Orientation.signs (fun _ => false) box10458_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box10458_2_gram2_run (by decide +kernel)

private def box10458_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_2_gram1_right.bind (run row10458Orientation.signs 18 0x829682919271217092867183987382738743814370438740324043107043403143104031))).map Grid.toRows)
private def box10458_2_gram3_run0 : Option (Grid 12) := box10458_2_gram3_run0Rows.map Grid.ofRows
private theorem box10458_2_gram3_run0_eq : (box10458_2_gram1_right.bind (run row10458Orientation.signs 18 0x829682919271217092867183987382738743814370438740324043107043403143104031)) = box10458_2_gram3_run0 := by decide +kernel

private theorem box10458_2_gram3_run : box10458_2_gram1_right.bind (run row10458Orientation.signs 18 0x829682919271217092867183987382738743814370438740324043107043403143104031) = box10458_2_gram3_run0 :=
  box10458_2_gram3_run0_eq

def box10458_2_gram3 : Tree 12 := .close 18 0x829682919271217092867183987382738743814370438740324043107043403143104031
private theorem box10458_2_gram3_checked : box10458_2_gram3.checkToFrom row10458Orientation.signs (fun _ => false) box10458_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box10458_2_gram3_run (by decide +kernel)

def box10458_2_gram1 : Tree 12 := .split 5 0x43804031438043914031 3 4 (88544157718465) box10458_2_gram2 box10458_2_gram3
private theorem box10458_2_gram1_checked : box10458_2_gram1.checkToFrom row10458Orientation.signs (fun _ => false) box10458_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box10458_2_gram1_run box10458_2_gram1_left_eq box10458_2_gram1_right_eq box10458_2_gram2_checked box10458_2_gram3_checked

private def box10458_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_2_gram0_right.bind (run row10458Orientation.signs 11 0x43804031431040314380431040314380431040314380))).map Grid.toRows)
private def box10458_2_gram4_run0 : Option (Grid 12) := box10458_2_gram4_run0Rows.map Grid.ofRows
private theorem box10458_2_gram4_run0_eq : (box10458_2_gram0_right.bind (run row10458Orientation.signs 11 0x43804031431040314380431040314380431040314380)) = box10458_2_gram4_run0 := by decide +kernel

private theorem box10458_2_gram4_run : box10458_2_gram0_right.bind (run row10458Orientation.signs 11 0x43804031431040314380431040314380431040314380) = box10458_2_gram4_run0 :=
  box10458_2_gram4_run0_eq

private def box10458_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_2_gram4_run0 0 0 3 4 (91021476941440) false).map Grid.toRows)
private def box10458_2_gram4_left : Option (Grid 12) := box10458_2_gram4_leftRows.map Grid.ofRows
private theorem box10458_2_gram4_left_eq : splitChild? row10458Orientation.signs box10458_2_gram4_run0 0 0 3 4 (91021476941440) false = box10458_2_gram4_left := by decide +kernel

private def box10458_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_2_gram4_run0 0 0 3 4 (91021476941440) true).map Grid.toRows)
private def box10458_2_gram4_right : Option (Grid 12) := box10458_2_gram4_rightRows.map Grid.ofRows
private theorem box10458_2_gram4_right_eq : splitChild? row10458Orientation.signs box10458_2_gram4_run0 0 0 3 4 (91021476941440) true = box10458_2_gram4_right := by decide +kernel

private def box10458_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_2_gram4_left.bind (run row10458Orientation.signs 32 0x428082408296429692869874806282314031438042702170874032408620642060a8829642969276a0949874814370437692a04292718241903140314380427021708740704390414031))).map Grid.toRows)
private def box10458_2_gram5_run0 : Option (Grid 12) := box10458_2_gram5_run0Rows.map Grid.ofRows
private theorem box10458_2_gram5_run0_eq : (box10458_2_gram4_left.bind (run row10458Orientation.signs 32 0x428082408296429692869874806282314031438042702170874032408620642060a8829642969276a0949874814370437692a04292718241903140314380427021708740704390414031)) = box10458_2_gram5_run0 := by decide +kernel

private def box10458_2_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_2_gram5_run0.bind (run row10458Orientation.signs 5 0x42808240829642969286))).map Grid.toRows)
private def box10458_2_gram5_run32 : Option (Grid 12) := box10458_2_gram5_run32Rows.map Grid.ofRows
private theorem box10458_2_gram5_run32_eq : (box10458_2_gram5_run0.bind (run row10458Orientation.signs 5 0x42808240829642969286)) = box10458_2_gram5_run32 := by decide +kernel

private theorem box10458_2_gram5_run : box10458_2_gram4_left.bind (run row10458Orientation.signs 37 0x428082408296429692869874806282314031438042702170874032408620642060a8829642969276a0949874814370437692a04292718241903140314380427021708740704390414031) = box10458_2_gram5_run32 :=
  run_from_eq row10458Orientation.signs 32 5 0x428082408296429692869874806282314031438042702170874032408620642060a8829642969276a0949874814370437692a04292718241903140314380427021708740704390414031 box10458_2_gram5_run0_eq (box10458_2_gram5_run32_eq)

def box10458_2_gram5 : Tree 12 := .close 37 0x428082408296429692869874806282314031438042702170874032408620642060a8829642969276a0949874814370437692a04292718241903140314380427021708740704390414031
private theorem box10458_2_gram5_checked : box10458_2_gram5.checkToFrom row10458Orientation.signs (fun _ => false) box10458_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box10458_2_gram5_run (by decide +kernel)

private def box10458_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_2_gram4_right.bind (run row10458Orientation.signs 19 0x8210219882968043987192718271213071838273874381438740324043107043403143104031))).map Grid.toRows)
private def box10458_2_gram6_run0 : Option (Grid 12) := box10458_2_gram6_run0Rows.map Grid.ofRows
private theorem box10458_2_gram6_run0_eq : (box10458_2_gram4_right.bind (run row10458Orientation.signs 19 0x8210219882968043987192718271213071838273874381438740324043107043403143104031)) = box10458_2_gram6_run0 := by decide +kernel

private theorem box10458_2_gram6_run : box10458_2_gram4_right.bind (run row10458Orientation.signs 19 0x8210219882968043987192718271213071838273874381438740324043107043403143104031) = box10458_2_gram6_run0 :=
  box10458_2_gram6_run0_eq

def box10458_2_gram6 : Tree 12 := .close 19 0x8210219882968043987192718271213071838273874381438740324043107043403143104031
private theorem box10458_2_gram6_checked : box10458_2_gram6.checkToFrom row10458Orientation.signs (fun _ => false) box10458_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box10458_2_gram6_run (by decide +kernel)

def box10458_2_gram4 : Tree 12 := .split 11 0x43804031431040314380431040314380431040314380 3 4 (91021476941440) box10458_2_gram5 box10458_2_gram6
private theorem box10458_2_gram4_checked : box10458_2_gram4.checkToFrom row10458Orientation.signs (fun _ => false) box10458_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box10458_2_gram4_run box10458_2_gram4_left_eq box10458_2_gram4_right_eq box10458_2_gram5_checked box10458_2_gram6_checked

def box10458_2_gram0 : Tree 12 := .split 8 0x82964271213086ba4297429692763270 3 9 (-115189657114436) box10458_2_gram1 box10458_2_gram4
private theorem box10458_2_gram0_checked : box10458_2_gram0.checkToFrom row10458Orientation.signs (fun _ => false) box10458_2_start = true :=
  Tree.checkToFrom_split_eq box10458_2_gram0_run box10458_2_gram0_left_eq box10458_2_gram0_right_eq box10458_2_gram1_checked box10458_2_gram4_checked

def box10458_2 : CoherenceTree 12 := .box box10458_2_gram0

theorem box10458_2_checked : box10458_2.withAngles row10458Pattern row10458Orientation.signs row10458Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10458Pattern) (s := row10458Orientation.signs) (cuts := row10458Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box10458_2_gram0)
    box10458_2_start_eq box10458_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
