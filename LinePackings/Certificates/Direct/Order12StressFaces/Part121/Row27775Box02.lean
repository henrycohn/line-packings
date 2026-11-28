module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27775Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27775Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27775 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27775_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27775Pattern row27775Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box27775_2_start : Option (Grid 12) := box27775_2_startRows.map Grid.ofRows
private theorem box27775_2_start_eq : (some (angleStart row27775Pattern row27775Cuts (206004498580110, 206373934487043))) = box27775_2_start := by decide +kernel

private def box27775_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_2_start.bind (run row27775Orientation.signs 4 0x73a8a695a39565b3))).map Grid.toRows)
private def box27775_2_gram0_run0 : Option (Grid 12) := box27775_2_gram0_run0Rows.map Grid.ofRows
private theorem box27775_2_gram0_run0_eq : (box27775_2_start.bind (run row27775Orientation.signs 4 0x73a8a695a39565b3)) = box27775_2_gram0_run0 := by decide +kernel

private theorem box27775_2_gram0_run : box27775_2_start.bind (run row27775Orientation.signs 4 0x73a8a695a39565b3) = box27775_2_gram0_run0 :=
  box27775_2_gram0_run0_eq

private def box27775_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_2_gram0_run0 0 0 3 4 (128094201590957) false).map Grid.toRows)
private def box27775_2_gram0_left : Option (Grid 12) := box27775_2_gram0_leftRows.map Grid.ofRows
private theorem box27775_2_gram0_left_eq : splitChild? row27775Orientation.signs box27775_2_gram0_run0 0 0 3 4 (128094201590957) false = box27775_2_gram0_left := by decide +kernel

private def box27775_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_2_gram0_run0 0 0 3 4 (128094201590957) true).map Grid.toRows)
private def box27775_2_gram0_right : Option (Grid 12) := box27775_2_gram0_rightRows.map Grid.ofRows
private theorem box27775_2_gram0_right_eq : splitChild? row27775Orientation.signs box27775_2_gram0_run0 0 0 3 4 (128094201590957) true = box27775_2_gram0_right := by decide +kernel

private def box27775_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_2_gram0_left.bind (run row27775Orientation.signs 6 0x87a184904081849064538043))).map Grid.toRows)
private def box27775_2_gram1_run0 : Option (Grid 12) := box27775_2_gram1_run0Rows.map Grid.ofRows
private theorem box27775_2_gram1_run0_eq : (box27775_2_gram0_left.bind (run row27775Orientation.signs 6 0x87a184904081849064538043)) = box27775_2_gram1_run0 := by decide +kernel

private theorem box27775_2_gram1_run : box27775_2_gram0_left.bind (run row27775Orientation.signs 6 0x87a184904081849064538043) = box27775_2_gram1_run0 :=
  box27775_2_gram1_run0_eq

private def box27775_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_2_gram1_run0 0 0 3 4 (88954335142914) false).map Grid.toRows)
private def box27775_2_gram1_left : Option (Grid 12) := box27775_2_gram1_leftRows.map Grid.ofRows
private theorem box27775_2_gram1_left_eq : splitChild? row27775Orientation.signs box27775_2_gram1_run0 0 0 3 4 (88954335142914) false = box27775_2_gram1_left := by decide +kernel

private def box27775_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_2_gram1_run0 0 0 3 4 (88954335142914) true).map Grid.toRows)
private def box27775_2_gram1_right : Option (Grid 12) := box27775_2_gram1_rightRows.map Grid.ofRows
private theorem box27775_2_gram1_right_eq : splitChild? row27775Orientation.signs box27775_2_gram1_run0 0 0 3 4 (88954335142914) true = box27775_2_gram1_right := by decide +kernel

private def box27775_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_2_gram1_left.bind (run row27775Orientation.signs 14 0x8074706287a176814081849060986194718464b38193864391438043))).map Grid.toRows)
private def box27775_2_gram2_run0 : Option (Grid 12) := box27775_2_gram2_run0Rows.map Grid.ofRows
private theorem box27775_2_gram2_run0_eq : (box27775_2_gram1_left.bind (run row27775Orientation.signs 14 0x8074706287a176814081849060986194718464b38193864391438043)) = box27775_2_gram2_run0 := by decide +kernel

private theorem box27775_2_gram2_run : box27775_2_gram1_left.bind (run row27775Orientation.signs 14 0x8074706287a176814081849060986194718464b38193864391438043) = box27775_2_gram2_run0 :=
  box27775_2_gram2_run0_eq

def box27775_2_gram2 : Tree 12 := .close 14 0x8074706287a176814081849060986194718464b38193864391438043
private theorem box27775_2_gram2_checked : box27775_2_gram2.checkToFrom row27775Orientation.signs (fun _ => false) box27775_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box27775_2_gram2_run (by decide +kernel)

private def box27775_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_2_gram1_right.bind (run row27775Orientation.signs 27 0x9560509690656094506364536072706276a1a6b561b56095ba856194b1847184708465b3859384938193b45364539143504353414031))).map Grid.toRows)
private def box27775_2_gram3_run0 : Option (Grid 12) := box27775_2_gram3_run0Rows.map Grid.ofRows
private theorem box27775_2_gram3_run0_eq : (box27775_2_gram1_right.bind (run row27775Orientation.signs 27 0x9560509690656094506364536072706276a1a6b561b56095ba856194b1847184708465b3859384938193b45364539143504353414031)) = box27775_2_gram3_run0 := by decide +kernel

private theorem box27775_2_gram3_run : box27775_2_gram1_right.bind (run row27775Orientation.signs 27 0x9560509690656094506364536072706276a1a6b561b56095ba856194b1847184708465b3859384938193b45364539143504353414031) = box27775_2_gram3_run0 :=
  box27775_2_gram3_run0_eq

def box27775_2_gram3 : Tree 12 := .close 27 0x9560509690656094506364536072706276a1a6b561b56095ba856194b1847184708465b3859384938193b45364539143504353414031
private theorem box27775_2_gram3_checked : box27775_2_gram3.checkToFrom row27775Orientation.signs (fun _ => false) box27775_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box27775_2_gram3_run (by decide +kernel)

def box27775_2_gram1 : Tree 12 := .split 6 0x87a184904081849064538043 3 4 (88954335142914) box27775_2_gram2 box27775_2_gram3
private theorem box27775_2_gram1_checked : box27775_2_gram1.checkToFrom row27775Orientation.signs (fun _ => false) box27775_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box27775_2_gram1_run box27775_2_gram1_left_eq box27775_2_gram1_right_eq box27775_2_gram2_checked box27775_2_gram3_checked

private theorem box27775_2_gram4_run : box27775_2_gram0_right.bind (run row27775Orientation.signs 0 0x0) = box27775_2_gram0_right :=
  run_from_zero row27775Orientation.signs 0 box27775_2_gram0_right

private def box27775_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_2_gram0_right 0 0 3 4 (167234068039000) false).map Grid.toRows)
private def box27775_2_gram4_left : Option (Grid 12) := box27775_2_gram4_leftRows.map Grid.ofRows
private theorem box27775_2_gram4_left_eq : splitChild? row27775Orientation.signs box27775_2_gram0_right 0 0 3 4 (167234068039000) false = box27775_2_gram4_left := by decide +kernel

private def box27775_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_2_gram0_right 0 0 3 4 (167234068039000) true).map Grid.toRows)
private def box27775_2_gram4_right : Option (Grid 12) := box27775_2_gram4_rightRows.map Grid.ofRows
private theorem box27775_2_gram4_right_eq : splitChild? row27775Orientation.signs box27775_2_gram0_right 0 0 3 4 (167234068039000) true = box27775_2_gram4_right := by decide +kernel

private def box27775_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_2_gram4_left.bind (run row27775Orientation.signs 23 0x706276a1a6956194718470846153605387a1a6b56395ba8565b38593849381936453915391438043504353414031))).map Grid.toRows)
private def box27775_2_gram5_run0 : Option (Grid 12) := box27775_2_gram5_run0Rows.map Grid.ofRows
private theorem box27775_2_gram5_run0_eq : (box27775_2_gram4_left.bind (run row27775Orientation.signs 23 0x706276a1a6956194718470846153605387a1a6b56395ba8565b38593849381936453915391438043504353414031)) = box27775_2_gram5_run0 := by decide +kernel

private theorem box27775_2_gram5_run : box27775_2_gram4_left.bind (run row27775Orientation.signs 23 0x706276a1a6956194718470846153605387a1a6b56395ba8565b38593849381936453915391438043504353414031) = box27775_2_gram5_run0 :=
  box27775_2_gram5_run0_eq

def box27775_2_gram5 : Tree 12 := .close 23 0x706276a1a6956194718470846153605387a1a6b56395ba8565b38593849381936453915391438043504353414031
private theorem box27775_2_gram5_checked : box27775_2_gram5.checkToFrom row27775Orientation.signs (fun _ => false) box27775_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box27775_2_gram5_run (by decide +kernel)

private def box27775_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_2_gram4_right.bind (run row27775Orientation.signs 22 0x76507620609570547563905360727062954076207394709476539053605397a1503191435043734153414031))).map Grid.toRows)
private def box27775_2_gram6_run0 : Option (Grid 12) := box27775_2_gram6_run0Rows.map Grid.ofRows
private theorem box27775_2_gram6_run0_eq : (box27775_2_gram4_right.bind (run row27775Orientation.signs 22 0x76507620609570547563905360727062954076207394709476539053605397a1503191435043734153414031)) = box27775_2_gram6_run0 := by decide +kernel

private theorem box27775_2_gram6_run : box27775_2_gram4_right.bind (run row27775Orientation.signs 22 0x76507620609570547563905360727062954076207394709476539053605397a1503191435043734153414031) = box27775_2_gram6_run0 :=
  box27775_2_gram6_run0_eq

def box27775_2_gram6 : Tree 12 := .close 22 0x76507620609570547563905360727062954076207394709476539053605397a1503191435043734153414031
private theorem box27775_2_gram6_checked : box27775_2_gram6.checkToFrom row27775Orientation.signs (fun _ => false) box27775_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box27775_2_gram6_run (by decide +kernel)

def box27775_2_gram4 : Tree 12 := .split 0 0x0 3 4 (167234068039000) box27775_2_gram5 box27775_2_gram6
private theorem box27775_2_gram4_checked : box27775_2_gram4.checkToFrom row27775Orientation.signs (fun _ => false) box27775_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box27775_2_gram4_run box27775_2_gram4_left_eq box27775_2_gram4_right_eq box27775_2_gram5_checked box27775_2_gram6_checked

def box27775_2_gram0 : Tree 12 := .split 4 0x73a8a695a39565b3 3 4 (128094201590957) box27775_2_gram1 box27775_2_gram4
private theorem box27775_2_gram0_checked : box27775_2_gram0.checkToFrom row27775Orientation.signs (fun _ => false) box27775_2_start = true :=
  Tree.checkToFrom_split_eq box27775_2_gram0_run box27775_2_gram0_left_eq box27775_2_gram0_right_eq box27775_2_gram1_checked box27775_2_gram4_checked

def box27775_2 : CoherenceTree 12 := .box box27775_2_gram0

theorem box27775_2_checked : box27775_2.withAngles row27775Pattern row27775Orientation.signs row27775Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27775Pattern) (s := row27775Orientation.signs) (cuts := row27775Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box27775_2_gram0)
    box27775_2_start_eq box27775_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
