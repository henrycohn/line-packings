module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27775Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27775Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27775 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27775_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27775Pattern row27775Cuts (203787883138514, 205265626766245)))).map Grid.toRows)
private def box27775_0_start : Option (Grid 12) := box27775_0_startRows.map Grid.ofRows
private theorem box27775_0_start_eq : (some (angleStart row27775Pattern row27775Cuts (203787883138514, 205265626766245))) = box27775_0_start := by decide +kernel

private def box27775_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_0_start.bind (run row27775Orientation.signs 4 0x73a8a39565b387a1))).map Grid.toRows)
private def box27775_0_gram0_run0 : Option (Grid 12) := box27775_0_gram0_run0Rows.map Grid.ofRows
private theorem box27775_0_gram0_run0_eq : (box27775_0_start.bind (run row27775Orientation.signs 4 0x73a8a39565b387a1)) = box27775_0_gram0_run0 := by decide +kernel

private theorem box27775_0_gram0_run : box27775_0_start.bind (run row27775Orientation.signs 4 0x73a8a39565b387a1) = box27775_0_gram0_run0 :=
  box27775_0_gram0_run0_eq

private def box27775_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_0_gram0_run0 0 0 3 4 (122437440162846) false).map Grid.toRows)
private def box27775_0_gram0_left : Option (Grid 12) := box27775_0_gram0_leftRows.map Grid.ofRows
private theorem box27775_0_gram0_left_eq : splitChild? row27775Orientation.signs box27775_0_gram0_run0 0 0 3 4 (122437440162846) false = box27775_0_gram0_left := by decide +kernel

private def box27775_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_0_gram0_run0 0 0 3 4 (122437440162846) true).map Grid.toRows)
private def box27775_0_gram0_right : Option (Grid 12) := box27775_0_gram0_rightRows.map Grid.ofRows
private theorem box27775_0_gram0_right_eq : splitChild? row27775Orientation.signs box27775_0_gram0_run0 0 0 3 4 (122437440162846) true = box27775_0_gram0_right := by decide +kernel

private def box27775_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_0_gram0_left.bind (run row27775Orientation.signs 7 0x87a1718484904081849040818043))).map Grid.toRows)
private def box27775_0_gram1_run0 : Option (Grid 12) := box27775_0_gram1_run0Rows.map Grid.ofRows
private theorem box27775_0_gram1_run0_eq : (box27775_0_gram0_left.bind (run row27775Orientation.signs 7 0x87a1718484904081849040818043)) = box27775_0_gram1_run0 := by decide +kernel

private theorem box27775_0_gram1_run : box27775_0_gram0_left.bind (run row27775Orientation.signs 7 0x87a1718484904081849040818043) = box27775_0_gram1_run0 :=
  box27775_0_gram1_run0_eq

private def box27775_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_0_gram1_run0 0 0 3 4 (81023346861147) false).map Grid.toRows)
private def box27775_0_gram1_left : Option (Grid 12) := box27775_0_gram1_leftRows.map Grid.ofRows
private theorem box27775_0_gram1_left_eq : splitChild? row27775Orientation.signs box27775_0_gram1_run0 0 0 3 4 (81023346861147) false = box27775_0_gram1_left := by decide +kernel

private def box27775_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_0_gram1_run0 0 0 3 4 (81023346861147) true).map Grid.toRows)
private def box27775_0_gram1_right : Option (Grid 12) := box27775_0_gram1_rightRows.map Grid.ofRows
private theorem box27775_0_gram1_right_eq : splitChild? row27775Orientation.signs box27775_0_gram1_run0 0 0 3 4 (81023346861147) true = box27775_0_gram1_right := by decide +kernel

private def box27775_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_0_gram1_left.bind (run row27775Orientation.signs 9 0x706276817081619460947184819364539143))).map Grid.toRows)
private def box27775_0_gram2_run0 : Option (Grid 12) := box27775_0_gram2_run0Rows.map Grid.ofRows
private theorem box27775_0_gram2_run0_eq : (box27775_0_gram1_left.bind (run row27775Orientation.signs 9 0x706276817081619460947184819364539143)) = box27775_0_gram2_run0 := by decide +kernel

private theorem box27775_0_gram2_run : box27775_0_gram1_left.bind (run row27775Orientation.signs 9 0x706276817081619460947184819364539143) = box27775_0_gram2_run0 :=
  box27775_0_gram2_run0_eq

def box27775_0_gram2 : Tree 12 := .close 9 0x706276817081619460947184819364539143
private theorem box27775_0_gram2_checked : box27775_0_gram2.checkToFrom row27775Orientation.signs (fun _ => false) box27775_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box27775_0_gram2_run (by decide +kernel)

private def box27775_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_0_gram1_right.bind (run row27775Orientation.signs 32 0x768186716150762061205096906560947184708465b3506364536072706287a17681639561946094b3847184708465b364538490639565b3b45391438043504353414031))).map Grid.toRows)
private def box27775_0_gram3_run0 : Option (Grid 12) := box27775_0_gram3_run0Rows.map Grid.ofRows
private theorem box27775_0_gram3_run0_eq : (box27775_0_gram1_right.bind (run row27775Orientation.signs 32 0x768186716150762061205096906560947184708465b3506364536072706287a17681639561946094b3847184708465b364538490639565b3b45391438043504353414031)) = box27775_0_gram3_run0 := by decide +kernel

private def box27775_0_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_0_gram3_run0.bind (run row27775Orientation.signs 2 0x76818671))).map Grid.toRows)
private def box27775_0_gram3_run32 : Option (Grid 12) := box27775_0_gram3_run32Rows.map Grid.ofRows
private theorem box27775_0_gram3_run32_eq : (box27775_0_gram3_run0.bind (run row27775Orientation.signs 2 0x76818671)) = box27775_0_gram3_run32 := by decide +kernel

private theorem box27775_0_gram3_run : box27775_0_gram1_right.bind (run row27775Orientation.signs 34 0x768186716150762061205096906560947184708465b3506364536072706287a17681639561946094b3847184708465b364538490639565b3b45391438043504353414031) = box27775_0_gram3_run32 :=
  run_from_eq row27775Orientation.signs 32 2 0x768186716150762061205096906560947184708465b3506364536072706287a17681639561946094b3847184708465b364538490639565b3b45391438043504353414031 box27775_0_gram3_run0_eq (box27775_0_gram3_run32_eq)

def box27775_0_gram3 : Tree 12 := .close 34 0x768186716150762061205096906560947184708465b3506364536072706287a17681639561946094b3847184708465b364538490639565b3b45391438043504353414031
private theorem box27775_0_gram3_checked : box27775_0_gram3.checkToFrom row27775Orientation.signs (fun _ => false) box27775_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box27775_0_gram3_run (by decide +kernel)

def box27775_0_gram1 : Tree 12 := .split 7 0x87a1718484904081849040818043 3 4 (81023346861147) box27775_0_gram2 box27775_0_gram3
private theorem box27775_0_gram1_checked : box27775_0_gram1.checkToFrom row27775Orientation.signs (fun _ => false) box27775_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box27775_0_gram1_run box27775_0_gram1_left_eq box27775_0_gram1_right_eq box27775_0_gram2_checked box27775_0_gram3_checked

private theorem box27775_0_gram4_run : box27775_0_gram0_right.bind (run row27775Orientation.signs 0 0x0) = box27775_0_gram0_right :=
  run_from_zero row27775Orientation.signs 0 box27775_0_gram0_right

private def box27775_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_0_gram0_right 0 0 3 4 (163851533464545) false).map Grid.toRows)
private def box27775_0_gram4_left : Option (Grid 12) := box27775_0_gram4_leftRows.map Grid.ofRows
private theorem box27775_0_gram4_left_eq : splitChild? row27775Orientation.signs box27775_0_gram0_right 0 0 3 4 (163851533464545) false = box27775_0_gram4_left := by decide +kernel

private def box27775_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_0_gram0_right 0 0 3 4 (163851533464545) true).map Grid.toRows)
private def box27775_0_gram4_right : Option (Grid 12) := box27775_0_gram4_rightRows.map Grid.ofRows
private theorem box27775_0_gram4_right_eq : splitChild? row27775Orientation.signs box27775_0_gram0_right 0 0 3 4 (163851533464545) true = box27775_0_gram4_right := by decide +kernel

private def box27775_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_0_gram4_left.bind (run row27775Orientation.signs 18 0x9560951090655063607270627653605363957384708465b3849391438043504353414031))).map Grid.toRows)
private def box27775_0_gram5_run0 : Option (Grid 12) := box27775_0_gram5_run0Rows.map Grid.ofRows
private theorem box27775_0_gram5_run0_eq : (box27775_0_gram4_left.bind (run row27775Orientation.signs 18 0x9560951090655063607270627653605363957384708465b3849391438043504353414031)) = box27775_0_gram5_run0 := by decide +kernel

private theorem box27775_0_gram5_run : box27775_0_gram4_left.bind (run row27775Orientation.signs 18 0x9560951090655063607270627653605363957384708465b3849391438043504353414031) = box27775_0_gram5_run0 :=
  box27775_0_gram5_run0_eq

def box27775_0_gram5 : Tree 12 := .close 18 0x9560951090655063607270627653605363957384708465b3849391438043504353414031
private theorem box27775_0_gram5_checked : box27775_0_gram5.checkToFrom row27775Orientation.signs (fun _ => false) box27775_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box27775_0_gram5_run (by decide +kernel)

private def box27775_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_0_gram4_right.bind (run row27775Orientation.signs 29 0x50965074756390536072706250319540762070947653905360536072706297a150917384708465b3849376539153605391435043734153414031))).map Grid.toRows)
private def box27775_0_gram6_run0 : Option (Grid 12) := box27775_0_gram6_run0Rows.map Grid.ofRows
private theorem box27775_0_gram6_run0_eq : (box27775_0_gram4_right.bind (run row27775Orientation.signs 29 0x50965074756390536072706250319540762070947653905360536072706297a150917384708465b3849376539153605391435043734153414031)) = box27775_0_gram6_run0 := by decide +kernel

private theorem box27775_0_gram6_run : box27775_0_gram4_right.bind (run row27775Orientation.signs 29 0x50965074756390536072706250319540762070947653905360536072706297a150917384708465b3849376539153605391435043734153414031) = box27775_0_gram6_run0 :=
  box27775_0_gram6_run0_eq

def box27775_0_gram6 : Tree 12 := .close 29 0x50965074756390536072706250319540762070947653905360536072706297a150917384708465b3849376539153605391435043734153414031
private theorem box27775_0_gram6_checked : box27775_0_gram6.checkToFrom row27775Orientation.signs (fun _ => false) box27775_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box27775_0_gram6_run (by decide +kernel)

def box27775_0_gram4 : Tree 12 := .split 0 0x0 3 4 (163851533464545) box27775_0_gram5 box27775_0_gram6
private theorem box27775_0_gram4_checked : box27775_0_gram4.checkToFrom row27775Orientation.signs (fun _ => false) box27775_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box27775_0_gram4_run box27775_0_gram4_left_eq box27775_0_gram4_right_eq box27775_0_gram5_checked box27775_0_gram6_checked

def box27775_0_gram0 : Tree 12 := .split 4 0x73a8a39565b387a1 3 4 (122437440162846) box27775_0_gram1 box27775_0_gram4
private theorem box27775_0_gram0_checked : box27775_0_gram0.checkToFrom row27775Orientation.signs (fun _ => false) box27775_0_start = true :=
  Tree.checkToFrom_split_eq box27775_0_gram0_run box27775_0_gram0_left_eq box27775_0_gram0_right_eq box27775_0_gram1_checked box27775_0_gram4_checked

def box27775_0 : CoherenceTree 12 := .box box27775_0_gram0

theorem box27775_0_checked : box27775_0.withAngles row27775Pattern row27775Orientation.signs row27775Cuts
    (fun _ _ => false) (203787883138514, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27775Pattern) (s := row27775Orientation.signs) (cuts := row27775Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 205265626766245)) (t := box27775_0_gram0)
    box27775_0_start_eq box27775_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
