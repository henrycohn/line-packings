module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27775Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27775Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27775 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27775_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27775Pattern row27775Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box27775_3_start : Option (Grid 12) := box27775_3_startRows.map Grid.ofRows
private theorem box27775_3_start_eq : (some (angleStart row27775Pattern row27775Cuts (206373934487043, 206743370393976))) = box27775_3_start := by decide +kernel

private def box27775_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_3_start.bind (run row27775Orientation.signs 1 0x4381))).map Grid.toRows)
private def box27775_3_gram0_run0 : Option (Grid 12) := box27775_3_gram0_run0Rows.map Grid.ofRows
private theorem box27775_3_gram0_run0_eq : (box27775_3_start.bind (run row27775Orientation.signs 1 0x4381)) = box27775_3_gram0_run0 := by decide +kernel

private theorem box27775_3_gram0_run : box27775_3_start.bind (run row27775Orientation.signs 1 0x4381) = box27775_3_gram0_run0 :=
  box27775_3_gram0_run0_eq

private def box27775_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_3_gram0_run0 0 0 3 4 (128729686645062) false).map Grid.toRows)
private def box27775_3_gram0_left : Option (Grid 12) := box27775_3_gram0_leftRows.map Grid.ofRows
private theorem box27775_3_gram0_left_eq : splitChild? row27775Orientation.signs box27775_3_gram0_run0 0 0 3 4 (128729686645062) false = box27775_3_gram0_left := by decide +kernel

private def box27775_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_3_gram0_run0 0 0 3 4 (128729686645062) true).map Grid.toRows)
private def box27775_3_gram0_right : Option (Grid 12) := box27775_3_gram0_rightRows.map Grid.ofRows
private theorem box27775_3_gram0_right_eq : splitChild? row27775Orientation.signs box27775_3_gram0_run0 0 0 3 4 (128729686645062) true = box27775_3_gram0_right := by decide +kernel

private def box27775_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_3_gram0_left.bind (run row27775Orientation.signs 5 0x87a14081849040818043))).map Grid.toRows)
private def box27775_3_gram1_run0 : Option (Grid 12) := box27775_3_gram1_run0Rows.map Grid.ofRows
private theorem box27775_3_gram1_run0_eq : (box27775_3_gram0_left.bind (run row27775Orientation.signs 5 0x87a14081849040818043)) = box27775_3_gram1_run0 := by decide +kernel

private theorem box27775_3_gram1_run : box27775_3_gram0_left.bind (run row27775Orientation.signs 5 0x87a14081849040818043) = box27775_3_gram1_run0 :=
  box27775_3_gram1_run0_eq

private def box27775_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_3_gram1_run0 0 0 3 4 (89722844770605) false).map Grid.toRows)
private def box27775_3_gram1_left : Option (Grid 12) := box27775_3_gram1_leftRows.map Grid.ofRows
private theorem box27775_3_gram1_left_eq : splitChild? row27775Orientation.signs box27775_3_gram1_run0 0 0 3 4 (89722844770605) false = box27775_3_gram1_left := by decide +kernel

private def box27775_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_3_gram1_run0 0 0 3 4 (89722844770605) true).map Grid.toRows)
private def box27775_3_gram1_right : Option (Grid 12) := box27775_3_gram1_rightRows.map Grid.ofRows
private theorem box27775_3_gram1_right_eq : splitChild? row27775Orientation.signs box27775_3_gram1_run0 0 0 3 4 (89722844770605) true = box27775_3_gram1_right := by decide +kernel

private def box27775_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_3_gram1_left.bind (run row27775Orientation.signs 17 0x8074706287a176814081849060986194718464b38193b45386439143904380435341))).map Grid.toRows)
private def box27775_3_gram2_run0 : Option (Grid 12) := box27775_3_gram2_run0Rows.map Grid.ofRows
private theorem box27775_3_gram2_run0_eq : (box27775_3_gram1_left.bind (run row27775Orientation.signs 17 0x8074706287a176814081849060986194718464b38193b45386439143904380435341)) = box27775_3_gram2_run0 := by decide +kernel

private theorem box27775_3_gram2_run : box27775_3_gram1_left.bind (run row27775Orientation.signs 17 0x8074706287a176814081849060986194718464b38193b45386439143904380435341) = box27775_3_gram2_run0 :=
  box27775_3_gram2_run0_eq

def box27775_3_gram2 : Tree 12 := .close 17 0x8074706287a176814081849060986194718464b38193b45386439143904380435341
private theorem box27775_3_gram2_checked : box27775_3_gram2.checkToFrom row27775Orientation.signs (fun _ => false) box27775_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box27775_3_gram2_run (by decide +kernel)

private def box27775_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_3_gram1_right.bind (run row27775Orientation.signs 19 0x706276a16120a695619460947184708465b36453a6b56395ba8565b385938493914353414031))).map Grid.toRows)
private def box27775_3_gram3_run0 : Option (Grid 12) := box27775_3_gram3_run0Rows.map Grid.ofRows
private theorem box27775_3_gram3_run0_eq : (box27775_3_gram1_right.bind (run row27775Orientation.signs 19 0x706276a16120a695619460947184708465b36453a6b56395ba8565b385938493914353414031)) = box27775_3_gram3_run0 := by decide +kernel

private theorem box27775_3_gram3_run : box27775_3_gram1_right.bind (run row27775Orientation.signs 19 0x706276a16120a695619460947184708465b36453a6b56395ba8565b385938493914353414031) = box27775_3_gram3_run0 :=
  box27775_3_gram3_run0_eq

def box27775_3_gram3 : Tree 12 := .close 19 0x706276a16120a695619460947184708465b36453a6b56395ba8565b385938493914353414031
private theorem box27775_3_gram3_checked : box27775_3_gram3.checkToFrom row27775Orientation.signs (fun _ => false) box27775_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box27775_3_gram3_run (by decide +kernel)

def box27775_3_gram1 : Tree 12 := .split 5 0x87a14081849040818043 3 4 (89722844770605) box27775_3_gram2 box27775_3_gram3
private theorem box27775_3_gram1_checked : box27775_3_gram1.checkToFrom row27775Orientation.signs (fun _ => false) box27775_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box27775_3_gram1_run box27775_3_gram1_left_eq box27775_3_gram1_right_eq box27775_3_gram2_checked box27775_3_gram3_checked

private theorem box27775_3_gram4_run : box27775_3_gram0_right.bind (run row27775Orientation.signs 0 0x0) = box27775_3_gram0_right :=
  run_from_zero row27775Orientation.signs 0 box27775_3_gram0_right

private def box27775_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_3_gram0_right 0 0 3 4 (167736528519519) false).map Grid.toRows)
private def box27775_3_gram4_left : Option (Grid 12) := box27775_3_gram4_leftRows.map Grid.ofRows
private theorem box27775_3_gram4_left_eq : splitChild? row27775Orientation.signs box27775_3_gram0_right 0 0 3 4 (167736528519519) false = box27775_3_gram4_left := by decide +kernel

private def box27775_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_3_gram0_right 0 0 3 4 (167736528519519) true).map Grid.toRows)
private def box27775_3_gram4_right : Option (Grid 12) := box27775_3_gram4_rightRows.map Grid.ofRows
private theorem box27775_3_gram4_right_eq : splitChild? row27775Orientation.signs box27775_3_gram0_right 0 0 3 4 (167736528519519) true = box27775_3_gram4_right := by decide +kernel

private def box27775_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_3_gram4_left.bind (run row27775Orientation.signs 25 0x305450636053607276a1a69563956194718470846453615387a1a6b5ba8565b3859384938193915391438043504353414031))).map Grid.toRows)
private def box27775_3_gram5_run0 : Option (Grid 12) := box27775_3_gram5_run0Rows.map Grid.ofRows
private theorem box27775_3_gram5_run0_eq : (box27775_3_gram4_left.bind (run row27775Orientation.signs 25 0x305450636053607276a1a69563956194718470846453615387a1a6b5ba8565b3859384938193915391438043504353414031)) = box27775_3_gram5_run0 := by decide +kernel

private theorem box27775_3_gram5_run : box27775_3_gram4_left.bind (run row27775Orientation.signs 25 0x305450636053607276a1a69563956194718470846453615387a1a6b5ba8565b3859384938193915391438043504353414031) = box27775_3_gram5_run0 :=
  box27775_3_gram5_run0_eq

def box27775_3_gram5 : Tree 12 := .close 25 0x305450636053607276a1a69563956194718470846453615387a1a6b5ba8565b3859384938193915391438043504353414031
private theorem box27775_3_gram5_checked : box27775_3_gram5.checkToFrom row27775Orientation.signs (fun _ => false) box27775_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box27775_3_gram5_run (by decide +kernel)

private def box27775_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_3_gram4_right.bind (run row27775Orientation.signs 19 0x7054756370627620609576539053954073947094905397a1503165b391539143504353414031))).map Grid.toRows)
private def box27775_3_gram6_run0 : Option (Grid 12) := box27775_3_gram6_run0Rows.map Grid.ofRows
private theorem box27775_3_gram6_run0_eq : (box27775_3_gram4_right.bind (run row27775Orientation.signs 19 0x7054756370627620609576539053954073947094905397a1503165b391539143504353414031)) = box27775_3_gram6_run0 := by decide +kernel

private theorem box27775_3_gram6_run : box27775_3_gram4_right.bind (run row27775Orientation.signs 19 0x7054756370627620609576539053954073947094905397a1503165b391539143504353414031) = box27775_3_gram6_run0 :=
  box27775_3_gram6_run0_eq

def box27775_3_gram6 : Tree 12 := .close 19 0x7054756370627620609576539053954073947094905397a1503165b391539143504353414031
private theorem box27775_3_gram6_checked : box27775_3_gram6.checkToFrom row27775Orientation.signs (fun _ => false) box27775_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box27775_3_gram6_run (by decide +kernel)

def box27775_3_gram4 : Tree 12 := .split 0 0x0 3 4 (167736528519519) box27775_3_gram5 box27775_3_gram6
private theorem box27775_3_gram4_checked : box27775_3_gram4.checkToFrom row27775Orientation.signs (fun _ => false) box27775_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box27775_3_gram4_run box27775_3_gram4_left_eq box27775_3_gram4_right_eq box27775_3_gram5_checked box27775_3_gram6_checked

def box27775_3_gram0 : Tree 12 := .split 1 0x4381 3 4 (128729686645062) box27775_3_gram1 box27775_3_gram4
private theorem box27775_3_gram0_checked : box27775_3_gram0.checkToFrom row27775Orientation.signs (fun _ => false) box27775_3_start = true :=
  Tree.checkToFrom_split_eq box27775_3_gram0_run box27775_3_gram0_left_eq box27775_3_gram0_right_eq box27775_3_gram1_checked box27775_3_gram4_checked

def box27775_3 : CoherenceTree 12 := .box box27775_3_gram0

theorem box27775_3_checked : box27775_3.withAngles row27775Pattern row27775Orientation.signs row27775Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27775Pattern) (s := row27775Orientation.signs) (cuts := row27775Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box27775_3_gram0)
    box27775_3_start_eq box27775_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
