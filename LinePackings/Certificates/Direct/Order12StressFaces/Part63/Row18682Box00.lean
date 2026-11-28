module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part63.Row18682Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part63.Row18682Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18682 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18682_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18682Pattern row18682Cuts (203787883138514, 204526754952379)))).map Grid.toRows)
private def box18682_0_start : Option (Grid 12) := box18682_0_startRows.map Grid.ofRows
private theorem box18682_0_start_eq : (some (angleStart row18682Pattern row18682Cuts (203787883138514, 204526754952379))) = box18682_0_start := by decide +kernel

private def box18682_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18682_0_start.bind (run row18682Orientation.signs 21 0x72532153213032108793215321303210215321303210215321303210b163215363513251753121303210))).map Grid.toRows)
private def box18682_0_gram0_run0 : Option (Grid 12) := box18682_0_gram0_run0Rows.map Grid.ofRows
private theorem box18682_0_gram0_run0_eq : (box18682_0_start.bind (run row18682Orientation.signs 21 0x72532153213032108793215321303210215321303210215321303210b163215363513251753121303210)) = box18682_0_gram0_run0 := by decide +kernel

private theorem box18682_0_gram0_run : box18682_0_start.bind (run row18682Orientation.signs 21 0x72532153213032108793215321303210215321303210215321303210b163215363513251753121303210) = box18682_0_gram0_run0 :=
  box18682_0_gram0_run0_eq

private def box18682_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18682Orientation.signs box18682_0_gram0_run0 0 0 4 7 (-111601146937646) false).map Grid.toRows)
private def box18682_0_gram0_left : Option (Grid 12) := box18682_0_gram0_leftRows.map Grid.ofRows
private theorem box18682_0_gram0_left_eq : splitChild? row18682Orientation.signs box18682_0_gram0_run0 0 0 4 7 (-111601146937646) false = box18682_0_gram0_left := by decide +kernel

private def box18682_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18682Orientation.signs box18682_0_gram0_run0 0 0 4 7 (-111601146937646) true).map Grid.toRows)
private def box18682_0_gram0_right : Option (Grid 12) := box18682_0_gram0_rightRows.map Grid.ofRows
private theorem box18682_0_gram0_right_eq : splitChild? row18682Orientation.signs box18682_0_gram0_run0 0 0 4 7 (-111601146937646) true = box18682_0_gram0_right := by decide +kernel

private def box18682_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18682_0_gram0_left.bind (run row18682Orientation.signs 28 0xb480b420b0844082b062428082b6b284608460528642502182b68642b2717261824021303210b18421538231823021303210b48781434371))).map Grid.toRows)
private def box18682_0_gram1_run0 : Option (Grid 12) := box18682_0_gram1_run0Rows.map Grid.ofRows
private theorem box18682_0_gram1_run0_eq : (box18682_0_gram0_left.bind (run row18682Orientation.signs 28 0xb480b420b0844082b062428082b6b284608460528642502182b68642b2717261824021303210b18421538231823021303210b48781434371)) = box18682_0_gram1_run0 := by decide +kernel

private theorem box18682_0_gram1_run : box18682_0_gram0_left.bind (run row18682Orientation.signs 28 0xb480b420b0844082b062428082b6b284608460528642502182b68642b2717261824021303210b18421538231823021303210b48781434371) = box18682_0_gram1_run0 :=
  box18682_0_gram1_run0_eq

def box18682_0_gram1 : Tree 12 := .close 28 0xb480b420b0844082b062428082b6b284608460528642502182b68642b2717261824021303210b18421538231823021303210b48781434371
private theorem box18682_0_gram1_checked : box18682_0_gram1.checkToFrom row18682Orientation.signs (fun _ => false) box18682_0_gram0_left = true :=
  Tree.checkToFrom_close_eq box18682_0_gram1_run (by decide +kernel)

private def box18682_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18682_0_gram0_right.bind (run row18682Orientation.signs 21 0x40b8b0626052b284608486425021824082b6b274827372612130321086b9b47696747264215321303210))).map Grid.toRows)
private def box18682_0_gram2_run0 : Option (Grid 12) := box18682_0_gram2_run0Rows.map Grid.ofRows
private theorem box18682_0_gram2_run0_eq : (box18682_0_gram0_right.bind (run row18682Orientation.signs 21 0x40b8b0626052b284608486425021824082b6b274827372612130321086b9b47696747264215321303210)) = box18682_0_gram2_run0 := by decide +kernel

private theorem box18682_0_gram2_run : box18682_0_gram0_right.bind (run row18682Orientation.signs 21 0x40b8b0626052b284608486425021824082b6b274827372612130321086b9b47696747264215321303210) = box18682_0_gram2_run0 :=
  box18682_0_gram2_run0_eq

def box18682_0_gram2 : Tree 12 := .close 21 0x40b8b0626052b284608486425021824082b6b274827372612130321086b9b47696747264215321303210
private theorem box18682_0_gram2_checked : box18682_0_gram2.checkToFrom row18682Orientation.signs (fun _ => false) box18682_0_gram0_right = true :=
  Tree.checkToFrom_close_eq box18682_0_gram2_run (by decide +kernel)

def box18682_0_gram0 : Tree 12 := .split 21 0x72532153213032108793215321303210215321303210215321303210b163215363513251753121303210 4 7 (-111601146937646) box18682_0_gram1 box18682_0_gram2
private theorem box18682_0_gram0_checked : box18682_0_gram0.checkToFrom row18682Orientation.signs (fun _ => false) box18682_0_start = true :=
  Tree.checkToFrom_split_eq box18682_0_gram0_run box18682_0_gram0_left_eq box18682_0_gram0_right_eq box18682_0_gram1_checked box18682_0_gram2_checked

def box18682_0 : CoherenceTree 12 := .box box18682_0_gram0

theorem box18682_0_checked : box18682_0.withAngles row18682Pattern row18682Orientation.signs row18682Cuts
    (fun _ _ => false) (203787883138514, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18682Pattern) (s := row18682Orientation.signs) (cuts := row18682Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204526754952379)) (t := box18682_0_gram0)
    box18682_0_start_eq box18682_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
