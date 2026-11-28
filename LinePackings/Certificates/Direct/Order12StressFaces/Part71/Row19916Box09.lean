module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19916Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19916Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19916 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19916_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19916Pattern row19916Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box19916_9_start : Option (Grid 12) := box19916_9_startRows.map Grid.ofRows
private theorem box19916_9_start_eq : (some (angleStart row19916Pattern row19916Cuts (207112806300908, 207482242207841))) = box19916_9_start := by decide +kernel

private def box19916_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_9_start.bind (run row19916Orientation.signs 13 0x21303210215321303210215321303210b1757563215321303210))).map Grid.toRows)
private def box19916_9_gram0_run0 : Option (Grid 12) := box19916_9_gram0_run0Rows.map Grid.ofRows
private theorem box19916_9_gram0_run0_eq : (box19916_9_start.bind (run row19916Orientation.signs 13 0x21303210215321303210215321303210b1757563215321303210)) = box19916_9_gram0_run0 := by decide +kernel

private theorem box19916_9_gram0_run : box19916_9_start.bind (run row19916Orientation.signs 13 0x21303210215321303210215321303210b1757563215321303210) = box19916_9_gram0_run0 :=
  box19916_9_gram0_run0_eq

private def box19916_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_9_gram0_run0 0 0 1 9 (115399824534877) false).map Grid.toRows)
private def box19916_9_gram0_left : Option (Grid 12) := box19916_9_gram0_leftRows.map Grid.ofRows
private theorem box19916_9_gram0_left_eq : splitChild? row19916Orientation.signs box19916_9_gram0_run0 0 0 1 9 (115399824534877) false = box19916_9_gram0_left := by decide +kernel

private def box19916_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_9_gram0_run0 0 0 1 9 (115399824534877) true).map Grid.toRows)
private def box19916_9_gram0_right : Option (Grid 12) := box19916_9_gram0_rightRows.map Grid.ofRows
private theorem box19916_9_gram0_right_eq : splitChild? row19916Orientation.signs box19916_9_gram0_run0 0 0 1 9 (115399824534877) true = box19916_9_gram0_right := by decide +kernel

private def box19916_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_9_gram0_left.bind (run row19916Orientation.signs 7 0x21b52153b19292b1b29121303210))).map Grid.toRows)
private def box19916_9_gram1_run0 : Option (Grid 12) := box19916_9_gram1_run0Rows.map Grid.ofRows
private theorem box19916_9_gram1_run0_eq : (box19916_9_gram0_left.bind (run row19916Orientation.signs 7 0x21b52153b19292b1b29121303210)) = box19916_9_gram1_run0 := by decide +kernel

private theorem box19916_9_gram1_run : box19916_9_gram0_left.bind (run row19916Orientation.signs 7 0x21b52153b19292b1b29121303210) = box19916_9_gram1_run0 :=
  box19916_9_gram1_run0_eq

def box19916_9_gram1 : Tree 12 := .close 7 0x21b52153b19292b1b29121303210
private theorem box19916_9_gram1_checked : box19916_9_gram1.checkToFrom row19916Orientation.signs (fun _ => false) box19916_9_gram0_left = true :=
  Tree.checkToFrom_close_eq box19916_9_gram1_run (by decide +kernel)

private def box19916_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_9_gram0_right.bind (run row19916Orientation.signs 10 0xb265615265322130321021533210213032102153))).map Grid.toRows)
private def box19916_9_gram2_run0 : Option (Grid 12) := box19916_9_gram2_run0Rows.map Grid.ofRows
private theorem box19916_9_gram2_run0_eq : (box19916_9_gram0_right.bind (run row19916Orientation.signs 10 0xb265615265322130321021533210213032102153)) = box19916_9_gram2_run0 := by decide +kernel

private theorem box19916_9_gram2_run : box19916_9_gram0_right.bind (run row19916Orientation.signs 10 0xb265615265322130321021533210213032102153) = box19916_9_gram2_run0 :=
  box19916_9_gram2_run0_eq

private def box19916_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_9_gram2_run0 0 0 1 8 (117001101917044) false).map Grid.toRows)
private def box19916_9_gram2_left : Option (Grid 12) := box19916_9_gram2_leftRows.map Grid.ofRows
private theorem box19916_9_gram2_left_eq : splitChild? row19916Orientation.signs box19916_9_gram2_run0 0 0 1 8 (117001101917044) false = box19916_9_gram2_left := by decide +kernel

private def box19916_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_9_gram2_run0 0 0 1 8 (117001101917044) true).map Grid.toRows)
private def box19916_9_gram2_right : Option (Grid 12) := box19916_9_gram2_rightRows.map Grid.ofRows
private theorem box19916_9_gram2_right_eq : splitChild? row19916Orientation.signs box19916_9_gram2_run0 0 0 1 8 (117001101917044) true = box19916_9_gram2_right := by decide +kernel

private theorem box19916_9_gram3_run : box19916_9_gram2_left.bind (run row19916Orientation.signs 0 0x0) = box19916_9_gram2_left :=
  run_from_zero row19916Orientation.signs 0 box19916_9_gram2_left

private def box19916_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_9_gram2_left 0 0 1 9 (161441033371359) false).map Grid.toRows)
private def box19916_9_gram3_left : Option (Grid 12) := box19916_9_gram3_leftRows.map Grid.ofRows
private theorem box19916_9_gram3_left_eq : splitChild? row19916Orientation.signs box19916_9_gram2_left 0 0 1 9 (161441033371359) false = box19916_9_gram3_left := by decide +kernel

private def box19916_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_9_gram2_left 0 0 1 9 (161441033371359) true).map Grid.toRows)
private def box19916_9_gram3_right : Option (Grid 12) := box19916_9_gram3_rightRows.map Grid.ofRows
private theorem box19916_9_gram3_right_eq : splitChild? row19916Orientation.signs box19916_9_gram2_left 0 0 1 9 (161441033371359) true = box19916_9_gram3_right := by decide +kernel

private def box19916_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_9_gram3_left.bind (run row19916Orientation.signs 6 0x321021636152653232616198))).map Grid.toRows)
private def box19916_9_gram4_run0 : Option (Grid 12) := box19916_9_gram4_run0Rows.map Grid.ofRows
private theorem box19916_9_gram4_run0_eq : (box19916_9_gram3_left.bind (run row19916Orientation.signs 6 0x321021636152653232616198)) = box19916_9_gram4_run0 := by decide +kernel

private theorem box19916_9_gram4_run : box19916_9_gram3_left.bind (run row19916Orientation.signs 6 0x321021636152653232616198) = box19916_9_gram4_run0 :=
  box19916_9_gram4_run0_eq

def box19916_9_gram4 : Tree 12 := .close 6 0x321021636152653232616198
private theorem box19916_9_gram4_checked : box19916_9_gram4.checkToFrom row19916Orientation.signs (fun _ => false) box19916_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box19916_9_gram4_run (by decide +kernel)

private theorem box19916_9_gram5_run : box19916_9_gram3_right.bind (run row19916Orientation.signs 0 0x0) = box19916_9_gram3_right :=
  run_from_zero row19916Orientation.signs 0 box19916_9_gram3_right

private def box19916_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_9_gram3_right 0 0 1 8 (72287998934570) false).map Grid.toRows)
private def box19916_9_gram5_left : Option (Grid 12) := box19916_9_gram5_leftRows.map Grid.ofRows
private theorem box19916_9_gram5_left_eq : splitChild? row19916Orientation.signs box19916_9_gram3_right 0 0 1 8 (72287998934570) false = box19916_9_gram5_left := by decide +kernel

private def box19916_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_9_gram3_right 0 0 1 8 (72287998934570) true).map Grid.toRows)
private def box19916_9_gram5_right : Option (Grid 12) := box19916_9_gram5_rightRows.map Grid.ofRows
private theorem box19916_9_gram5_right_eq : splitChild? row19916Orientation.signs box19916_9_gram3_right 0 0 1 8 (72287998934570) true = box19916_9_gram5_right := by decide +kernel

private def box19916_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_9_gram5_left.bind (run row19916Orientation.signs 6 0x321021633261639861839381))).map Grid.toRows)
private def box19916_9_gram6_run0 : Option (Grid 12) := box19916_9_gram6_run0Rows.map Grid.ofRows
private theorem box19916_9_gram6_run0_eq : (box19916_9_gram5_left.bind (run row19916Orientation.signs 6 0x321021633261639861839381)) = box19916_9_gram6_run0 := by decide +kernel

private theorem box19916_9_gram6_run : box19916_9_gram5_left.bind (run row19916Orientation.signs 6 0x321021633261639861839381) = box19916_9_gram6_run0 :=
  box19916_9_gram6_run0_eq

def box19916_9_gram6 : Tree 12 := .close 6 0x321021633261639861839381
private theorem box19916_9_gram6_checked : box19916_9_gram6.checkToFrom row19916Orientation.signs (fun _ => false) box19916_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box19916_9_gram6_run (by decide +kernel)

private def box19916_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_9_gram5_right.bind (run row19916Orientation.signs 9 0x816363212130321021636132321021636198))).map Grid.toRows)
private def box19916_9_gram7_run0 : Option (Grid 12) := box19916_9_gram7_run0Rows.map Grid.ofRows
private theorem box19916_9_gram7_run0_eq : (box19916_9_gram5_right.bind (run row19916Orientation.signs 9 0x816363212130321021636132321021636198)) = box19916_9_gram7_run0 := by decide +kernel

private theorem box19916_9_gram7_run : box19916_9_gram5_right.bind (run row19916Orientation.signs 9 0x816363212130321021636132321021636198) = box19916_9_gram7_run0 :=
  box19916_9_gram7_run0_eq

def box19916_9_gram7 : Tree 12 := .close 9 0x816363212130321021636132321021636198
private theorem box19916_9_gram7_checked : box19916_9_gram7.checkToFrom row19916Orientation.signs (fun _ => false) box19916_9_gram5_right = true :=
  Tree.checkToFrom_close_eq box19916_9_gram7_run (by decide +kernel)

def box19916_9_gram5 : Tree 12 := .split 0 0x0 1 8 (72287998934570) box19916_9_gram6 box19916_9_gram7
private theorem box19916_9_gram5_checked : box19916_9_gram5.checkToFrom row19916Orientation.signs (fun _ => false) box19916_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box19916_9_gram5_run box19916_9_gram5_left_eq box19916_9_gram5_right_eq box19916_9_gram6_checked box19916_9_gram7_checked

def box19916_9_gram3 : Tree 12 := .split 0 0x0 1 9 (161441033371359) box19916_9_gram4 box19916_9_gram5
private theorem box19916_9_gram3_checked : box19916_9_gram3.checkToFrom row19916Orientation.signs (fun _ => false) box19916_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box19916_9_gram3_run box19916_9_gram3_left_eq box19916_9_gram3_right_eq box19916_9_gram4_checked box19916_9_gram5_checked

private theorem box19916_9_gram8_run : box19916_9_gram2_right.bind (run row19916Orientation.signs 0 0x0) = box19916_9_gram2_right :=
  run_from_zero row19916Orientation.signs 0 box19916_9_gram2_right

private def box19916_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_9_gram2_right 0 0 1 9 (161441033371359) false).map Grid.toRows)
private def box19916_9_gram8_left : Option (Grid 12) := box19916_9_gram8_leftRows.map Grid.ofRows
private theorem box19916_9_gram8_left_eq : splitChild? row19916Orientation.signs box19916_9_gram2_right 0 0 1 9 (161441033371359) false = box19916_9_gram8_left := by decide +kernel

private def box19916_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_9_gram2_right 0 0 1 9 (161441033371359) true).map Grid.toRows)
private def box19916_9_gram8_right : Option (Grid 12) := box19916_9_gram8_rightRows.map Grid.ofRows
private theorem box19916_9_gram8_right_eq : splitChild? row19916Orientation.signs box19916_9_gram2_right 0 0 1 9 (161441033371359) true = box19916_9_gram8_right := by decide +kernel

private def box19916_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_9_gram8_left.bind (run row19916Orientation.signs 18 0x81b7819691867183b192613287b1b291329193812130321081b921b9b198619881b7b192))).map Grid.toRows)
private def box19916_9_gram9_run0 : Option (Grid 12) := box19916_9_gram9_run0Rows.map Grid.ofRows
private theorem box19916_9_gram9_run0_eq : (box19916_9_gram8_left.bind (run row19916Orientation.signs 18 0x81b7819691867183b192613287b1b291329193812130321081b921b9b198619881b7b192)) = box19916_9_gram9_run0 := by decide +kernel

private theorem box19916_9_gram9_run : box19916_9_gram8_left.bind (run row19916Orientation.signs 18 0x81b7819691867183b192613287b1b291329193812130321081b921b9b198619881b7b192) = box19916_9_gram9_run0 :=
  box19916_9_gram9_run0_eq

def box19916_9_gram9 : Tree 12 := .close 18 0x81b7819691867183b192613287b1b291329193812130321081b921b9b198619881b7b192
private theorem box19916_9_gram9_checked : box19916_9_gram9.checkToFrom row19916Orientation.signs (fun _ => false) box19916_9_gram8_left = true :=
  Tree.checkToFrom_close_eq box19916_9_gram9_run (by decide +kernel)

private def box19916_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_9_gram8_right.bind (run row19916Orientation.signs 4 0x9541543143919341))).map Grid.toRows)
private def box19916_9_gram10_run0 : Option (Grid 12) := box19916_9_gram10_run0Rows.map Grid.ofRows
private theorem box19916_9_gram10_run0_eq : (box19916_9_gram8_right.bind (run row19916Orientation.signs 4 0x9541543143919341)) = box19916_9_gram10_run0 := by decide +kernel

private theorem box19916_9_gram10_run : box19916_9_gram8_right.bind (run row19916Orientation.signs 4 0x9541543143919341) = box19916_9_gram10_run0 :=
  box19916_9_gram10_run0_eq

private def box19916_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_9_gram10_run0 0 0 1 8 (161714204899518) false).map Grid.toRows)
private def box19916_9_gram10_left : Option (Grid 12) := box19916_9_gram10_leftRows.map Grid.ofRows
private theorem box19916_9_gram10_left_eq : splitChild? row19916Orientation.signs box19916_9_gram10_run0 0 0 1 8 (161714204899518) false = box19916_9_gram10_left := by decide +kernel

private def box19916_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_9_gram10_run0 0 0 1 8 (161714204899518) true).map Grid.toRows)
private def box19916_9_gram10_right : Option (Grid 12) := box19916_9_gram10_rightRows.map Grid.ofRows
private theorem box19916_9_gram10_right_eq : splitChild? row19916Orientation.signs box19916_9_gram10_run0 0 0 1 8 (161714204899518) true = box19916_9_gram10_right := by decide +kernel

private def box19916_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_9_gram10_left.bind (run row19916Orientation.signs 22 0x6321213032106398619893659183216393529532653261329541213032105463216343816498619884919381))).map Grid.toRows)
private def box19916_9_gram11_run0 : Option (Grid 12) := box19916_9_gram11_run0Rows.map Grid.ofRows
private theorem box19916_9_gram11_run0_eq : (box19916_9_gram10_left.bind (run row19916Orientation.signs 22 0x6321213032106398619893659183216393529532653261329541213032105463216343816498619884919381)) = box19916_9_gram11_run0 := by decide +kernel

private theorem box19916_9_gram11_run : box19916_9_gram10_left.bind (run row19916Orientation.signs 22 0x6321213032106398619893659183216393529532653261329541213032105463216343816498619884919381) = box19916_9_gram11_run0 :=
  box19916_9_gram11_run0_eq

def box19916_9_gram11 : Tree 12 := .close 22 0x6321213032106398619893659183216393529532653261329541213032105463216343816498619884919381
private theorem box19916_9_gram11_checked : box19916_9_gram11.checkToFrom row19916Orientation.signs (fun _ => false) box19916_9_gram10_left = true :=
  Tree.checkToFrom_close_eq box19916_9_gram11_run (by decide +kernel)

private def box19916_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_9_gram10_right.bind (run row19916Orientation.signs 12 0x809490529541903154939532849143919381508184318031))).map Grid.toRows)
private def box19916_9_gram12_run0 : Option (Grid 12) := box19916_9_gram12_run0Rows.map Grid.ofRows
private theorem box19916_9_gram12_run0_eq : (box19916_9_gram10_right.bind (run row19916Orientation.signs 12 0x809490529541903154939532849143919381508184318031)) = box19916_9_gram12_run0 := by decide +kernel

private theorem box19916_9_gram12_run : box19916_9_gram10_right.bind (run row19916Orientation.signs 12 0x809490529541903154939532849143919381508184318031) = box19916_9_gram12_run0 :=
  box19916_9_gram12_run0_eq

def box19916_9_gram12 : Tree 12 := .close 12 0x809490529541903154939532849143919381508184318031
private theorem box19916_9_gram12_checked : box19916_9_gram12.checkToFrom row19916Orientation.signs (fun _ => false) box19916_9_gram10_right = true :=
  Tree.checkToFrom_close_eq box19916_9_gram12_run (by decide +kernel)

def box19916_9_gram10 : Tree 12 := .split 4 0x9541543143919341 1 8 (161714204899518) box19916_9_gram11 box19916_9_gram12
private theorem box19916_9_gram10_checked : box19916_9_gram10.checkToFrom row19916Orientation.signs (fun _ => false) box19916_9_gram8_right = true :=
  Tree.checkToFrom_split_eq box19916_9_gram10_run box19916_9_gram10_left_eq box19916_9_gram10_right_eq box19916_9_gram11_checked box19916_9_gram12_checked

def box19916_9_gram8 : Tree 12 := .split 0 0x0 1 9 (161441033371359) box19916_9_gram9 box19916_9_gram10
private theorem box19916_9_gram8_checked : box19916_9_gram8.checkToFrom row19916Orientation.signs (fun _ => false) box19916_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box19916_9_gram8_run box19916_9_gram8_left_eq box19916_9_gram8_right_eq box19916_9_gram9_checked box19916_9_gram10_checked

def box19916_9_gram2 : Tree 12 := .split 10 0xb265615265322130321021533210213032102153 1 8 (117001101917044) box19916_9_gram3 box19916_9_gram8
private theorem box19916_9_gram2_checked : box19916_9_gram2.checkToFrom row19916Orientation.signs (fun _ => false) box19916_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box19916_9_gram2_run box19916_9_gram2_left_eq box19916_9_gram2_right_eq box19916_9_gram3_checked box19916_9_gram8_checked

def box19916_9_gram0 : Tree 12 := .split 13 0x21303210215321303210215321303210b1757563215321303210 1 9 (115399824534877) box19916_9_gram1 box19916_9_gram2
private theorem box19916_9_gram0_checked : box19916_9_gram0.checkToFrom row19916Orientation.signs (fun _ => false) box19916_9_start = true :=
  Tree.checkToFrom_split_eq box19916_9_gram0_run box19916_9_gram0_left_eq box19916_9_gram0_right_eq box19916_9_gram1_checked box19916_9_gram2_checked

def box19916_9 : CoherenceTree 12 := .box box19916_9_gram0

theorem box19916_9_checked : box19916_9.withAngles row19916Pattern row19916Orientation.signs row19916Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19916Pattern) (s := row19916Orientation.signs) (cuts := row19916Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box19916_9_gram0)
    box19916_9_start_eq box19916_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
