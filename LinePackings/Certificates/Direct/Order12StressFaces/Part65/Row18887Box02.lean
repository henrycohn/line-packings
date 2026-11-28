module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18887Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18887Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18887 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18887_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18887Pattern row18887Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box18887_2_start : Option (Grid 12) := box18887_2_startRows.map Grid.ofRows
private theorem box18887_2_start_eq : (some (angleStart row18887Pattern row18887Cuts (204526754952379, 204896190859312))) = box18887_2_start := by decide +kernel

private def box18887_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18887_2_start.bind (run row18887Orientation.signs 18 0xa285825382303210215321303210215321303210215321303210b583b083215321303210))).map Grid.toRows)
private def box18887_2_gram0_run0 : Option (Grid 12) := box18887_2_gram0_run0Rows.map Grid.ofRows
private theorem box18887_2_gram0_run0_eq : (box18887_2_start.bind (run row18887Orientation.signs 18 0xa285825382303210215321303210215321303210215321303210b583b083215321303210)) = box18887_2_gram0_run0 := by decide +kernel

private theorem box18887_2_gram0_run : box18887_2_start.bind (run row18887Orientation.signs 18 0xa285825382303210215321303210215321303210215321303210b583b083215321303210) = box18887_2_gram0_run0 :=
  box18887_2_gram0_run0_eq

private def box18887_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18887Orientation.signs box18887_2_gram0_run0 0 0 3 10 (-127970888099349) false).map Grid.toRows)
private def box18887_2_gram0_left : Option (Grid 12) := box18887_2_gram0_leftRows.map Grid.ofRows
private theorem box18887_2_gram0_left_eq : splitChild? row18887Orientation.signs box18887_2_gram0_run0 0 0 3 10 (-127970888099349) false = box18887_2_gram0_left := by decide +kernel

private def box18887_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18887Orientation.signs box18887_2_gram0_run0 0 0 3 10 (-127970888099349) true).map Grid.toRows)
private def box18887_2_gram0_right : Option (Grid 12) := box18887_2_gram0_rightRows.map Grid.ofRows
private theorem box18887_2_gram0_right_eq : splitChild? row18887Orientation.signs box18887_2_gram0_run0 0 0 3 10 (-127970888099349) true = box18887_2_gram0_right := by decide +kernel

private def box18887_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18887_2_gram0_left.bind (run row18887Orientation.signs 10 0x61203210a0856052502121303210a17321532130))).map Grid.toRows)
private def box18887_2_gram1_run0 : Option (Grid 12) := box18887_2_gram1_run0Rows.map Grid.ofRows
private theorem box18887_2_gram1_run0_eq : (box18887_2_gram0_left.bind (run row18887Orientation.signs 10 0x61203210a0856052502121303210a17321532130)) = box18887_2_gram1_run0 := by decide +kernel

private theorem box18887_2_gram1_run : box18887_2_gram0_left.bind (run row18887Orientation.signs 10 0x61203210a0856052502121303210a17321532130) = box18887_2_gram1_run0 :=
  box18887_2_gram1_run0_eq

private def box18887_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18887Orientation.signs box18887_2_gram1_run0 0 0 1 10 (69131862444861) false).map Grid.toRows)
private def box18887_2_gram1_left : Option (Grid 12) := box18887_2_gram1_leftRows.map Grid.ofRows
private theorem box18887_2_gram1_left_eq : splitChild? row18887Orientation.signs box18887_2_gram1_run0 0 0 1 10 (69131862444861) false = box18887_2_gram1_left := by decide +kernel

private def box18887_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18887Orientation.signs box18887_2_gram1_run0 0 0 1 10 (69131862444861) true).map Grid.toRows)
private def box18887_2_gram1_right : Option (Grid 12) := box18887_2_gram1_rightRows.map Grid.ofRows
private theorem box18887_2_gram1_right_eq : splitChild? row18887Orientation.signs box18887_2_gram1_run0 0 0 1 10 (69131862444861) true = box18887_2_gram1_right := by decide +kernel

private def box18887_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18887_2_gram1_left.bind (run row18887Orientation.signs 3 0x75a154a163a1))).map Grid.toRows)
private def box18887_2_gram2_run0 : Option (Grid 12) := box18887_2_gram2_run0Rows.map Grid.ofRows
private theorem box18887_2_gram2_run0_eq : (box18887_2_gram1_left.bind (run row18887Orientation.signs 3 0x75a154a163a1)) = box18887_2_gram2_run0 := by decide +kernel

private theorem box18887_2_gram2_run : box18887_2_gram1_left.bind (run row18887Orientation.signs 3 0x75a154a163a1) = box18887_2_gram2_run0 :=
  box18887_2_gram2_run0_eq

private def box18887_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18887Orientation.signs box18887_2_gram2_run0 0 0 3 10 (-166433539479331) false).map Grid.toRows)
private def box18887_2_gram2_left : Option (Grid 12) := box18887_2_gram2_leftRows.map Grid.ofRows
private theorem box18887_2_gram2_left_eq : splitChild? row18887Orientation.signs box18887_2_gram2_run0 0 0 3 10 (-166433539479331) false = box18887_2_gram2_left := by decide +kernel

private def box18887_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18887Orientation.signs box18887_2_gram2_run0 0 0 3 10 (-166433539479331) true).map Grid.toRows)
private def box18887_2_gram2_right : Option (Grid 12) := box18887_2_gram2_rightRows.map Grid.ofRows
private theorem box18887_2_gram2_right_eq : splitChild? row18887Orientation.signs box18887_2_gram2_run0 0 0 3 10 (-166433539479331) true = box18887_2_gram2_right := by decide +kernel

private def box18887_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18887_2_gram2_left.bind (run row18887Orientation.signs 31 0x631063a860a8618780a6a0868176a06486a361a3876386526352605287a1612064b863a8658782a664a5867575a487a381a3b4935483603263a143a1a031))).map Grid.toRows)
private def box18887_2_gram3_run0 : Option (Grid 12) := box18887_2_gram3_run0Rows.map Grid.ofRows
private theorem box18887_2_gram3_run0_eq : (box18887_2_gram2_left.bind (run row18887Orientation.signs 31 0x631063a860a8618780a6a0868176a06486a361a3876386526352605287a1612064b863a8658782a664a5867575a487a381a3b4935483603263a143a1a031)) = box18887_2_gram3_run0 := by decide +kernel

private theorem box18887_2_gram3_run : box18887_2_gram2_left.bind (run row18887Orientation.signs 31 0x631063a860a8618780a6a0868176a06486a361a3876386526352605287a1612064b863a8658782a664a5867575a487a381a3b4935483603263a143a1a031) = box18887_2_gram3_run0 :=
  box18887_2_gram3_run0_eq

def box18887_2_gram3 : Tree 12 := .close 31 0x631063a860a8618780a6a0868176a06486a361a3876386526352605287a1612064b863a8658782a664a5867575a487a381a3b4935483603263a143a1a031
private theorem box18887_2_gram3_checked : box18887_2_gram3.checkToFrom row18887Orientation.signs (fun _ => false) box18887_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box18887_2_gram3_run (by decide +kernel)

private def box18887_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18887_2_gram2_right.bind (run row18887Orientation.signs 8 0x852082a68673635263a86587867587a3))).map Grid.toRows)
private def box18887_2_gram4_run0 : Option (Grid 12) := box18887_2_gram4_run0Rows.map Grid.ofRows
private theorem box18887_2_gram4_run0_eq : (box18887_2_gram2_right.bind (run row18887Orientation.signs 8 0x852082a68673635263a86587867587a3)) = box18887_2_gram4_run0 := by decide +kernel

private theorem box18887_2_gram4_run : box18887_2_gram2_right.bind (run row18887Orientation.signs 8 0x852082a68673635263a86587867587a3) = box18887_2_gram4_run0 :=
  box18887_2_gram4_run0_eq

def box18887_2_gram4 : Tree 12 := .close 8 0x852082a68673635263a86587867587a3
private theorem box18887_2_gram4_checked : box18887_2_gram4.checkToFrom row18887Orientation.signs (fun _ => false) box18887_2_gram2_right = true :=
  Tree.checkToFrom_close_eq box18887_2_gram4_run (by decide +kernel)

def box18887_2_gram2 : Tree 12 := .split 3 0x75a154a163a1 3 10 (-166433539479331) box18887_2_gram3 box18887_2_gram4
private theorem box18887_2_gram2_checked : box18887_2_gram2.checkToFrom row18887Orientation.signs (fun _ => false) box18887_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box18887_2_gram2_run box18887_2_gram2_left_eq box18887_2_gram2_right_eq box18887_2_gram3_checked box18887_2_gram4_checked

private def box18887_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18887_2_gram1_right.bind (run row18887Orientation.signs 3 0x438554a143a1))).map Grid.toRows)
private def box18887_2_gram5_run0 : Option (Grid 12) := box18887_2_gram5_run0Rows.map Grid.ofRows
private theorem box18887_2_gram5_run0_eq : (box18887_2_gram1_right.bind (run row18887Orientation.signs 3 0x438554a143a1)) = box18887_2_gram5_run0 := by decide +kernel

private theorem box18887_2_gram5_run : box18887_2_gram1_right.bind (run row18887Orientation.signs 3 0x438554a143a1) = box18887_2_gram5_run0 :=
  box18887_2_gram5_run0_eq

def box18887_2_gram5 : Tree 12 := .close 3 0x438554a143a1
private theorem box18887_2_gram5_checked : box18887_2_gram5.checkToFrom row18887Orientation.signs (fun _ => false) box18887_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box18887_2_gram5_run (by decide +kernel)

def box18887_2_gram1 : Tree 12 := .split 10 0x61203210a0856052502121303210a17321532130 1 10 (69131862444861) box18887_2_gram2 box18887_2_gram5
private theorem box18887_2_gram1_checked : box18887_2_gram1.checkToFrom row18887Orientation.signs (fun _ => false) box18887_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box18887_2_gram1_run box18887_2_gram1_left_eq box18887_2_gram1_right_eq box18887_2_gram2_checked box18887_2_gram5_checked

private def box18887_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18887_2_gram0_right.bind (run row18887Orientation.signs 22 0x82b6b2a686a5a265b2538253b562653263b0321063a886b7b08487a3b4a3ba83ba732153a352605250212130))).map Grid.toRows)
private def box18887_2_gram6_run0 : Option (Grid 12) := box18887_2_gram6_run0Rows.map Grid.ofRows
private theorem box18887_2_gram6_run0_eq : (box18887_2_gram0_right.bind (run row18887Orientation.signs 22 0x82b6b2a686a5a265b2538253b562653263b0321063a886b7b08487a3b4a3ba83ba732153a352605250212130)) = box18887_2_gram6_run0 := by decide +kernel

private theorem box18887_2_gram6_run : box18887_2_gram0_right.bind (run row18887Orientation.signs 22 0x82b6b2a686a5a265b2538253b562653263b0321063a886b7b08487a3b4a3ba83ba732153a352605250212130) = box18887_2_gram6_run0 :=
  box18887_2_gram6_run0_eq

def box18887_2_gram6 : Tree 12 := .close 22 0x82b6b2a686a5a265b2538253b562653263b0321063a886b7b08487a3b4a3ba83ba732153a352605250212130
private theorem box18887_2_gram6_checked : box18887_2_gram6.checkToFrom row18887Orientation.signs (fun _ => false) box18887_2_gram0_right = true :=
  Tree.checkToFrom_close_eq box18887_2_gram6_run (by decide +kernel)

def box18887_2_gram0 : Tree 12 := .split 18 0xa285825382303210215321303210215321303210215321303210b583b083215321303210 3 10 (-127970888099349) box18887_2_gram1 box18887_2_gram6
private theorem box18887_2_gram0_checked : box18887_2_gram0.checkToFrom row18887Orientation.signs (fun _ => false) box18887_2_start = true :=
  Tree.checkToFrom_split_eq box18887_2_gram0_run box18887_2_gram0_left_eq box18887_2_gram0_right_eq box18887_2_gram1_checked box18887_2_gram6_checked

def box18887_2 : CoherenceTree 12 := .box box18887_2_gram0

theorem box18887_2_checked : box18887_2.withAngles row18887Pattern row18887Orientation.signs row18887Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18887Pattern) (s := row18887Orientation.signs) (cuts := row18887Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box18887_2_gram0)
    box18887_2_start_eq box18887_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
