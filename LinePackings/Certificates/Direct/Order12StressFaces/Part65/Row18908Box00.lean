module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18908Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18908Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18908 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18908_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18908Pattern row18908Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box18908_0_start : Option (Grid 12) := box18908_0_startRows.map Grid.ofRows
private theorem box18908_0_start_eq : (some (angleStart row18908Pattern row18908Cuts (203787883138514, 204157319045446))) = box18908_0_start := by decide +kernel

private def box18908_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_0_start.bind (run row18908Orientation.signs 22 0xb1a572a5a285a17582532153754182302130321021532130321021532130321075b3b153215354a121303210))).map Grid.toRows)
private def box18908_0_gram0_run0 : Option (Grid 12) := box18908_0_gram0_run0Rows.map Grid.ofRows
private theorem box18908_0_gram0_run0_eq : (box18908_0_start.bind (run row18908Orientation.signs 22 0xb1a572a5a285a17582532153754182302130321021532130321021532130321075b3b153215354a121303210)) = box18908_0_gram0_run0 := by decide +kernel

private theorem box18908_0_gram0_run : box18908_0_start.bind (run row18908Orientation.signs 22 0xb1a572a5a285a17582532153754182302130321021532130321021532130321075b3b153215354a121303210) = box18908_0_gram0_run0 :=
  box18908_0_gram0_run0_eq

private def box18908_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18908Orientation.signs box18908_0_gram0_run0 0 0 2 7 (19402606386044) false).map Grid.toRows)
private def box18908_0_gram0_left : Option (Grid 12) := box18908_0_gram0_leftRows.map Grid.ofRows
private theorem box18908_0_gram0_left_eq : splitChild? row18908Orientation.signs box18908_0_gram0_run0 0 0 2 7 (19402606386044) false = box18908_0_gram0_left := by decide +kernel

private def box18908_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18908Orientation.signs box18908_0_gram0_run0 0 0 2 7 (19402606386044) true).map Grid.toRows)
private def box18908_0_gram0_right : Option (Grid 12) := box18908_0_gram0_rightRows.map Grid.ofRows
private theorem box18908_0_gram0_right_eq : splitChild? row18908Orientation.signs box18908_0_gram0_run0 0 0 2 7 (19402606386044) true = box18908_0_gram0_right := by decide +kernel

private def box18908_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_0_gram0_left.bind (run row18908Orientation.signs 10 0xb253825332102153213032102153b27121303210))).map Grid.toRows)
private def box18908_0_gram1_run0 : Option (Grid 12) := box18908_0_gram1_run0Rows.map Grid.ofRows
private theorem box18908_0_gram1_run0_eq : (box18908_0_gram0_left.bind (run row18908Orientation.signs 10 0xb253825332102153213032102153b27121303210)) = box18908_0_gram1_run0 := by decide +kernel

private theorem box18908_0_gram1_run : box18908_0_gram0_left.bind (run row18908Orientation.signs 10 0xb253825332102153213032102153b27121303210) = box18908_0_gram1_run0 :=
  box18908_0_gram1_run0_eq

private def box18908_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18908Orientation.signs box18908_0_gram1_run0 0 0 5 11 (106432906528973) false).map Grid.toRows)
private def box18908_0_gram1_left : Option (Grid 12) := box18908_0_gram1_leftRows.map Grid.ofRows
private theorem box18908_0_gram1_left_eq : splitChild? row18908Orientation.signs box18908_0_gram1_run0 0 0 5 11 (106432906528973) false = box18908_0_gram1_left := by decide +kernel

private def box18908_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18908Orientation.signs box18908_0_gram1_run0 0 0 5 11 (106432906528973) true).map Grid.toRows)
private def box18908_0_gram1_right : Option (Grid 12) := box18908_0_gram1_rightRows.map Grid.ofRows
private theorem box18908_0_gram1_right_eq : splitChild? row18908Orientation.signs box18908_0_gram1_run0 0 0 5 11 (106432906528973) true = box18908_0_gram1_right := by decide +kernel

private def box18908_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_0_gram1_left.bind (run row18908Orientation.signs 10 0x82baa2b8b2a88296927686b5a2b5b25365b2b532))).map Grid.toRows)
private def box18908_0_gram2_run0 : Option (Grid 12) := box18908_0_gram2_run0Rows.map Grid.ofRows
private theorem box18908_0_gram2_run0_eq : (box18908_0_gram1_left.bind (run row18908Orientation.signs 10 0x82baa2b8b2a88296927686b5a2b5b25365b2b532)) = box18908_0_gram2_run0 := by decide +kernel

private theorem box18908_0_gram2_run : box18908_0_gram1_left.bind (run row18908Orientation.signs 10 0x82baa2b8b2a88296927686b5a2b5b25365b2b532) = box18908_0_gram2_run0 :=
  box18908_0_gram2_run0_eq

def box18908_0_gram2 : Tree 12 := .close 10 0x82baa2b8b2a88296927686b5a2b5b25365b2b532
private theorem box18908_0_gram2_checked : box18908_0_gram2.checkToFrom row18908Orientation.signs (fun _ => false) box18908_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box18908_0_gram2_run (by decide +kernel)

private def box18908_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_0_gram1_right.bind (run row18908Orientation.signs 3 0x82baa2b5b532))).map Grid.toRows)
private def box18908_0_gram3_run0 : Option (Grid 12) := box18908_0_gram3_run0Rows.map Grid.ofRows
private theorem box18908_0_gram3_run0_eq : (box18908_0_gram1_right.bind (run row18908Orientation.signs 3 0x82baa2b5b532)) = box18908_0_gram3_run0 := by decide +kernel

private theorem box18908_0_gram3_run : box18908_0_gram1_right.bind (run row18908Orientation.signs 3 0x82baa2b5b532) = box18908_0_gram3_run0 :=
  box18908_0_gram3_run0_eq

def box18908_0_gram3 : Tree 12 := .close 3 0x82baa2b5b532
private theorem box18908_0_gram3_checked : box18908_0_gram3.checkToFrom row18908Orientation.signs (fun _ => false) box18908_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box18908_0_gram3_run (by decide +kernel)

def box18908_0_gram1 : Tree 12 := .split 10 0xb253825332102153213032102153b27121303210 5 11 (106432906528973) box18908_0_gram2 box18908_0_gram3
private theorem box18908_0_gram1_checked : box18908_0_gram1.checkToFrom row18908Orientation.signs (fun _ => false) box18908_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box18908_0_gram1_run box18908_0_gram1_left_eq box18908_0_gram1_right_eq box18908_0_gram2_checked box18908_0_gram3_checked

private def box18908_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_0_gram0_right.bind (run row18908Orientation.signs 13 0x852082bab2a8a285a273825382ba72b3b2737253a35250213210))).map Grid.toRows)
private def box18908_0_gram4_run0 : Option (Grid 12) := box18908_0_gram4_run0Rows.map Grid.ofRows
private theorem box18908_0_gram4_run0_eq : (box18908_0_gram0_right.bind (run row18908Orientation.signs 13 0x852082bab2a8a285a273825382ba72b3b2737253a35250213210)) = box18908_0_gram4_run0 := by decide +kernel

private theorem box18908_0_gram4_run : box18908_0_gram0_right.bind (run row18908Orientation.signs 13 0x852082bab2a8a285a273825382ba72b3b2737253a35250213210) = box18908_0_gram4_run0 :=
  box18908_0_gram4_run0_eq

def box18908_0_gram4 : Tree 12 := .close 13 0x852082bab2a8a285a273825382ba72b3b2737253a35250213210
private theorem box18908_0_gram4_checked : box18908_0_gram4.checkToFrom row18908Orientation.signs (fun _ => false) box18908_0_gram0_right = true :=
  Tree.checkToFrom_close_eq box18908_0_gram4_run (by decide +kernel)

def box18908_0_gram0 : Tree 12 := .split 22 0xb1a572a5a285a17582532153754182302130321021532130321021532130321075b3b153215354a121303210 2 7 (19402606386044) box18908_0_gram1 box18908_0_gram4
private theorem box18908_0_gram0_checked : box18908_0_gram0.checkToFrom row18908Orientation.signs (fun _ => false) box18908_0_start = true :=
  Tree.checkToFrom_split_eq box18908_0_gram0_run box18908_0_gram0_left_eq box18908_0_gram0_right_eq box18908_0_gram1_checked box18908_0_gram4_checked

def box18908_0 : CoherenceTree 12 := .box box18908_0_gram0

theorem box18908_0_checked : box18908_0.withAngles row18908Pattern row18908Orientation.signs row18908Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18908Pattern) (s := row18908Orientation.signs) (cuts := row18908Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box18908_0_gram0)
    box18908_0_start_eq box18908_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
