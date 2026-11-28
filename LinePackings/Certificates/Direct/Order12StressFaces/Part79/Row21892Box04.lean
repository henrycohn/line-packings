module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21892Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21892Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21892 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21892_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21892Pattern row21892Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box21892_4_start : Option (Grid 12) := box21892_4_startRows.map Grid.ofRows
private theorem box21892_4_start_eq : (some (angleStart row21892Pattern row21892Cuts (206004498580110, 206373934487043))) = box21892_4_start := by decide +kernel

private def box21892_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21892_4_start.bind (run row21892Orientation.signs 25 0xb2832153827121303210a26521532130321021534351213032105497b2a6b183957321539572957173513251946021303210))).map Grid.toRows)
private def box21892_4_gram0_run0 : Option (Grid 12) := box21892_4_gram0_run0Rows.map Grid.ofRows
private theorem box21892_4_gram0_run0_eq : (box21892_4_start.bind (run row21892Orientation.signs 25 0xb2832153827121303210a26521532130321021534351213032105497b2a6b183957321539572957173513251946021303210)) = box21892_4_gram0_run0 := by decide +kernel

private theorem box21892_4_gram0_run : box21892_4_start.bind (run row21892Orientation.signs 25 0xb2832153827121303210a26521532130321021534351213032105497b2a6b183957321539572957173513251946021303210) = box21892_4_gram0_run0 :=
  box21892_4_gram0_run0_eq

private def box21892_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21892Orientation.signs box21892_4_gram0_run0 0 0 2 11 (-101934762633288) false).map Grid.toRows)
private def box21892_4_gram0_left : Option (Grid 12) := box21892_4_gram0_leftRows.map Grid.ofRows
private theorem box21892_4_gram0_left_eq : splitChild? row21892Orientation.signs box21892_4_gram0_run0 0 0 2 11 (-101934762633288) false = box21892_4_gram0_left := by decide +kernel

private def box21892_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21892Orientation.signs box21892_4_gram0_run0 0 0 2 11 (-101934762633288) true).map Grid.toRows)
private def box21892_4_gram0_right : Option (Grid 12) := box21892_4_gram0_rightRows.map Grid.ofRows
private theorem box21892_4_gram0_right_eq : splitChild? row21892Orientation.signs box21892_4_gram0_run0 0 0 2 11 (-101934762633288) true = box21892_4_gram0_right := by decide +kernel

private def box21892_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21892_4_gram0_left.bind (run row21892Orientation.signs 3 0xb352b5323210))).map Grid.toRows)
private def box21892_4_gram1_run0 : Option (Grid 12) := box21892_4_gram1_run0Rows.map Grid.ofRows
private theorem box21892_4_gram1_run0_eq : (box21892_4_gram0_left.bind (run row21892Orientation.signs 3 0xb352b5323210)) = box21892_4_gram1_run0 := by decide +kernel

private theorem box21892_4_gram1_run : box21892_4_gram0_left.bind (run row21892Orientation.signs 3 0xb352b5323210) = box21892_4_gram1_run0 :=
  box21892_4_gram1_run0_eq

def box21892_4_gram1 : Tree 12 := .close 3 0xb352b5323210
private theorem box21892_4_gram1_checked : box21892_4_gram1.checkToFrom row21892Orientation.signs (fun _ => false) box21892_4_gram0_left = true :=
  Tree.checkToFrom_close_eq box21892_4_gram1_run (by decide +kernel)

private def box21892_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21892_4_gram0_right.bind (run row21892Orientation.signs 21 0xa18661b2b1a5a186b27361b2b732b532b132502121303210b1a592b3b273b2532153b53221303210a186))).map Grid.toRows)
private def box21892_4_gram2_run0 : Option (Grid 12) := box21892_4_gram2_run0Rows.map Grid.ofRows
private theorem box21892_4_gram2_run0_eq : (box21892_4_gram0_right.bind (run row21892Orientation.signs 21 0xa18661b2b1a5a186b27361b2b732b532b132502121303210b1a592b3b273b2532153b53221303210a186)) = box21892_4_gram2_run0 := by decide +kernel

private theorem box21892_4_gram2_run : box21892_4_gram0_right.bind (run row21892Orientation.signs 21 0xa18661b2b1a5a186b27361b2b732b532b132502121303210b1a592b3b273b2532153b53221303210a186) = box21892_4_gram2_run0 :=
  box21892_4_gram2_run0_eq

private def box21892_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21892Orientation.signs box21892_4_gram2_run0 0 0 3 10 (-12551416705150) false).map Grid.toRows)
private def box21892_4_gram2_left : Option (Grid 12) := box21892_4_gram2_leftRows.map Grid.ofRows
private theorem box21892_4_gram2_left_eq : splitChild? row21892Orientation.signs box21892_4_gram2_run0 0 0 3 10 (-12551416705150) false = box21892_4_gram2_left := by decide +kernel

private def box21892_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21892Orientation.signs box21892_4_gram2_run0 0 0 3 10 (-12551416705150) true).map Grid.toRows)
private def box21892_4_gram2_right : Option (Grid 12) := box21892_4_gram2_rightRows.map Grid.ofRows
private theorem box21892_4_gram2_right_eq : splitChild? row21892Orientation.signs box21892_4_gram2_run0 0 0 3 10 (-12551416705150) true = box21892_4_gram2_right := by decide +kernel

private def box21892_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21892_4_gram2_left.bind (run row21892Orientation.signs 14 0x32baa3b9a9b8b2a5a2b3a8b9a3b9a9b8a8b3a8b9a3b9a9b8a9b3a8b3))).map Grid.toRows)
private def box21892_4_gram3_run0 : Option (Grid 12) := box21892_4_gram3_run0Rows.map Grid.ofRows
private theorem box21892_4_gram3_run0_eq : (box21892_4_gram2_left.bind (run row21892Orientation.signs 14 0x32baa3b9a9b8b2a5a2b3a8b9a3b9a9b8a8b3a8b9a3b9a9b8a9b3a8b3)) = box21892_4_gram3_run0 := by decide +kernel

private theorem box21892_4_gram3_run : box21892_4_gram2_left.bind (run row21892Orientation.signs 14 0x32baa3b9a9b8b2a5a2b3a8b9a3b9a9b8a8b3a8b9a3b9a9b8a9b3a8b3) = box21892_4_gram3_run0 :=
  box21892_4_gram3_run0_eq

def box21892_4_gram3 : Tree 12 := .close 14 0x32baa3b9a9b8b2a5a2b3a8b9a3b9a9b8a8b3a8b9a3b9a9b8a9b3a8b3
private theorem box21892_4_gram3_checked : box21892_4_gram3.checkToFrom row21892Orientation.signs (fun _ => false) box21892_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box21892_4_gram3_run (by decide +kernel)

private def box21892_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21892_4_gram2_right.bind (run row21892Orientation.signs 2 0xa053a341))).map Grid.toRows)
private def box21892_4_gram4_run0 : Option (Grid 12) := box21892_4_gram4_run0Rows.map Grid.ofRows
private theorem box21892_4_gram4_run0_eq : (box21892_4_gram2_right.bind (run row21892Orientation.signs 2 0xa053a341)) = box21892_4_gram4_run0 := by decide +kernel

private theorem box21892_4_gram4_run : box21892_4_gram2_right.bind (run row21892Orientation.signs 2 0xa053a341) = box21892_4_gram4_run0 :=
  box21892_4_gram4_run0_eq

private def box21892_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21892Orientation.signs box21892_4_gram4_run0 0 0 0 10 (29223453912869) false).map Grid.toRows)
private def box21892_4_gram4_left : Option (Grid 12) := box21892_4_gram4_leftRows.map Grid.ofRows
private theorem box21892_4_gram4_left_eq : splitChild? row21892Orientation.signs box21892_4_gram4_run0 0 0 0 10 (29223453912869) false = box21892_4_gram4_left := by decide +kernel

private def box21892_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21892Orientation.signs box21892_4_gram4_run0 0 0 0 10 (29223453912869) true).map Grid.toRows)
private def box21892_4_gram4_right : Option (Grid 12) := box21892_4_gram4_rightRows.map Grid.ofRows
private theorem box21892_4_gram4_right_eq : splitChild? row21892Orientation.signs box21892_4_gram4_run0 0 0 0 10 (29223453912869) true = box21892_4_gram4_right := by decide +kernel

private def box21892_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21892_4_gram4_left.bind (run row21892Orientation.signs 4 0xa8b9a9b8a960a860))).map Grid.toRows)
private def box21892_4_gram5_run0 : Option (Grid 12) := box21892_4_gram5_run0Rows.map Grid.ofRows
private theorem box21892_4_gram5_run0_eq : (box21892_4_gram4_left.bind (run row21892Orientation.signs 4 0xa8b9a9b8a960a860)) = box21892_4_gram5_run0 := by decide +kernel

private theorem box21892_4_gram5_run : box21892_4_gram4_left.bind (run row21892Orientation.signs 4 0xa8b9a9b8a960a860) = box21892_4_gram5_run0 :=
  box21892_4_gram5_run0_eq

def box21892_4_gram5 : Tree 12 := .close 4 0xa8b9a9b8a960a860
private theorem box21892_4_gram5_checked : box21892_4_gram5.checkToFrom row21892Orientation.signs (fun _ => false) box21892_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box21892_4_gram5_run (by decide +kernel)

private theorem box21892_4_gram6_run : box21892_4_gram4_right.bind (run row21892Orientation.signs 0 0x0) = box21892_4_gram4_right :=
  run_from_zero row21892Orientation.signs 0 box21892_4_gram4_right

private def box21892_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21892Orientation.signs box21892_4_gram4_right 0 0 3 10 (84359841150244) false).map Grid.toRows)
private def box21892_4_gram6_left : Option (Grid 12) := box21892_4_gram6_leftRows.map Grid.ofRows
private theorem box21892_4_gram6_left_eq : splitChild? row21892Orientation.signs box21892_4_gram4_right 0 0 3 10 (84359841150244) false = box21892_4_gram6_left := by decide +kernel

private def box21892_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21892Orientation.signs box21892_4_gram4_right 0 0 3 10 (84359841150244) true).map Grid.toRows)
private def box21892_4_gram6_right : Option (Grid 12) := box21892_4_gram6_rightRows.map Grid.ofRows
private theorem box21892_4_gram6_right_eq : splitChild? row21892Orientation.signs box21892_4_gram4_right 0 0 3 10 (84359841150244) true = box21892_4_gram6_right := by decide +kernel

private def box21892_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21892_4_gram6_left.bind (run row21892Orientation.signs 2 0x32a5a2b3))).map Grid.toRows)
private def box21892_4_gram7_run0 : Option (Grid 12) := box21892_4_gram7_run0Rows.map Grid.ofRows
private theorem box21892_4_gram7_run0_eq : (box21892_4_gram6_left.bind (run row21892Orientation.signs 2 0x32a5a2b3)) = box21892_4_gram7_run0 := by decide +kernel

private theorem box21892_4_gram7_run : box21892_4_gram6_left.bind (run row21892Orientation.signs 2 0x32a5a2b3) = box21892_4_gram7_run0 :=
  box21892_4_gram7_run0_eq

def box21892_4_gram7 : Tree 12 := .close 2 0x32a5a2b3
private theorem box21892_4_gram7_checked : box21892_4_gram7.checkToFrom row21892Orientation.signs (fun _ => false) box21892_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box21892_4_gram7_run (by decide +kernel)

private def box21892_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21892_4_gram6_right.bind (run row21892Orientation.signs 7 0xa093a952a352a052a231a186a8b3))).map Grid.toRows)
private def box21892_4_gram8_run0 : Option (Grid 12) := box21892_4_gram8_run0Rows.map Grid.ofRows
private theorem box21892_4_gram8_run0_eq : (box21892_4_gram6_right.bind (run row21892Orientation.signs 7 0xa093a952a352a052a231a186a8b3)) = box21892_4_gram8_run0 := by decide +kernel

private theorem box21892_4_gram8_run : box21892_4_gram6_right.bind (run row21892Orientation.signs 7 0xa093a952a352a052a231a186a8b3) = box21892_4_gram8_run0 :=
  box21892_4_gram8_run0_eq

def box21892_4_gram8 : Tree 12 := .close 7 0xa093a952a352a052a231a186a8b3
private theorem box21892_4_gram8_checked : box21892_4_gram8.checkToFrom row21892Orientation.signs (fun _ => false) box21892_4_gram6_right = true :=
  Tree.checkToFrom_close_eq box21892_4_gram8_run (by decide +kernel)

def box21892_4_gram6 : Tree 12 := .split 0 0x0 3 10 (84359841150244) box21892_4_gram7 box21892_4_gram8
private theorem box21892_4_gram6_checked : box21892_4_gram6.checkToFrom row21892Orientation.signs (fun _ => false) box21892_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box21892_4_gram6_run box21892_4_gram6_left_eq box21892_4_gram6_right_eq box21892_4_gram7_checked box21892_4_gram8_checked

def box21892_4_gram4 : Tree 12 := .split 2 0xa053a341 0 10 (29223453912869) box21892_4_gram5 box21892_4_gram6
private theorem box21892_4_gram4_checked : box21892_4_gram4.checkToFrom row21892Orientation.signs (fun _ => false) box21892_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box21892_4_gram4_run box21892_4_gram4_left_eq box21892_4_gram4_right_eq box21892_4_gram5_checked box21892_4_gram6_checked

def box21892_4_gram2 : Tree 12 := .split 21 0xa18661b2b1a5a186b27361b2b732b532b132502121303210b1a592b3b273b2532153b53221303210a186 3 10 (-12551416705150) box21892_4_gram3 box21892_4_gram4
private theorem box21892_4_gram2_checked : box21892_4_gram2.checkToFrom row21892Orientation.signs (fun _ => false) box21892_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box21892_4_gram2_run box21892_4_gram2_left_eq box21892_4_gram2_right_eq box21892_4_gram3_checked box21892_4_gram4_checked

def box21892_4_gram0 : Tree 12 := .split 25 0xb2832153827121303210a26521532130321021534351213032105497b2a6b183957321539572957173513251946021303210 2 11 (-101934762633288) box21892_4_gram1 box21892_4_gram2
private theorem box21892_4_gram0_checked : box21892_4_gram0.checkToFrom row21892Orientation.signs (fun _ => false) box21892_4_start = true :=
  Tree.checkToFrom_split_eq box21892_4_gram0_run box21892_4_gram0_left_eq box21892_4_gram0_right_eq box21892_4_gram1_checked box21892_4_gram2_checked

def box21892_4 : CoherenceTree 12 := .box box21892_4_gram0

theorem box21892_4_checked : box21892_4.withAngles row21892Pattern row21892Orientation.signs row21892Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21892Pattern) (s := row21892Orientation.signs) (cuts := row21892Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box21892_4_gram0)
    box21892_4_start_eq box21892_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
