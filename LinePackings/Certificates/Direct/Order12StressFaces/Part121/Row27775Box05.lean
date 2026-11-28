module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27775Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27775Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27775 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27775_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27775Pattern row27775Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box27775_5_start : Option (Grid 12) := box27775_5_startRows.map Grid.ofRows
private theorem box27775_5_start_eq : (some (angleStart row27775Pattern row27775Cuts (207112806300908, 207482242207841))) = box27775_5_start := by decide +kernel

private def box27775_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_5_start.bind (run row27775Orientation.signs 1 0x4381))).map Grid.toRows)
private def box27775_5_gram0_run0 : Option (Grid 12) := box27775_5_gram0_run0Rows.map Grid.ofRows
private theorem box27775_5_gram0_run0_eq : (box27775_5_start.bind (run row27775Orientation.signs 1 0x4381)) = box27775_5_gram0_run0 := by decide +kernel

private theorem box27775_5_gram0_run : box27775_5_start.bind (run row27775Orientation.signs 1 0x4381) = box27775_5_gram0_run0 :=
  box27775_5_gram0_run0_eq

private def box27775_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_5_gram0_run0 0 0 3 4 (130003205782059) false).map Grid.toRows)
private def box27775_5_gram0_left : Option (Grid 12) := box27775_5_gram0_leftRows.map Grid.ofRows
private theorem box27775_5_gram0_left_eq : splitChild? row27775Orientation.signs box27775_5_gram0_run0 0 0 3 4 (130003205782059) false = box27775_5_gram0_left := by decide +kernel

private def box27775_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_5_gram0_run0 0 0 3 4 (130003205782059) true).map Grid.toRows)
private def box27775_5_gram0_right : Option (Grid 12) := box27775_5_gram0_rightRows.map Grid.ofRows
private theorem box27775_5_gram0_right_eq : splitChild? row27775Orientation.signs box27775_5_gram0_run0 0 0 3 4 (130003205782059) true = box27775_5_gram0_right := by decide +kernel

private def box27775_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_5_gram0_left.bind (run row27775Orientation.signs 2 0x40818043))).map Grid.toRows)
private def box27775_5_gram1_run0 : Option (Grid 12) := box27775_5_gram1_run0Rows.map Grid.ofRows
private theorem box27775_5_gram1_run0_eq : (box27775_5_gram0_left.bind (run row27775Orientation.signs 2 0x40818043)) = box27775_5_gram1_run0 := by decide +kernel

private theorem box27775_5_gram1_run : box27775_5_gram0_left.bind (run row27775Orientation.signs 2 0x40818043) = box27775_5_gram1_run0 :=
  box27775_5_gram1_run0_eq

private def box27775_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_5_gram1_run0 0 0 3 4 (91263687569168) false).map Grid.toRows)
private def box27775_5_gram1_left : Option (Grid 12) := box27775_5_gram1_leftRows.map Grid.ofRows
private theorem box27775_5_gram1_left_eq : splitChild? row27775Orientation.signs box27775_5_gram1_run0 0 0 3 4 (91263687569168) false = box27775_5_gram1_left := by decide +kernel

private def box27775_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_5_gram1_run0 0 0 3 4 (91263687569168) true).map Grid.toRows)
private def box27775_5_gram1_right : Option (Grid 12) := box27775_5_gram1_rightRows.map Grid.ofRows
private theorem box27775_5_gram1_right_eq : splitChild? row27775Orientation.signs box27775_5_gram1_run0 0 0 3 4 (91263687569168) true = box27775_5_gram1_right := by decide +kernel

private def box27775_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_5_gram1_left.bind (run row27775Orientation.signs 19 0x8074706287a176818490619460947184645387a143814081849065b381939143904380435341))).map Grid.toRows)
private def box27775_5_gram2_run0 : Option (Grid 12) := box27775_5_gram2_run0Rows.map Grid.ofRows
private theorem box27775_5_gram2_run0_eq : (box27775_5_gram1_left.bind (run row27775Orientation.signs 19 0x8074706287a176818490619460947184645387a143814081849065b381939143904380435341)) = box27775_5_gram2_run0 := by decide +kernel

private theorem box27775_5_gram2_run : box27775_5_gram1_left.bind (run row27775Orientation.signs 19 0x8074706287a176818490619460947184645387a143814081849065b381939143904380435341) = box27775_5_gram2_run0 :=
  box27775_5_gram2_run0_eq

def box27775_5_gram2 : Tree 12 := .close 19 0x8074706287a176818490619460947184645387a143814081849065b381939143904380435341
private theorem box27775_5_gram2_checked : box27775_5_gram2.checkToFrom row27775Orientation.signs (fun _ => false) box27775_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box27775_5_gram2_run (by decide +kernel)

private def box27775_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_5_gram1_right.bind (run row27775Orientation.signs 32 0x60535043607276a16590435061505096a69565b350636072706276a1a69561946094b3847184708465b3b453645387a18490a6b5ba85b38465b3859384938193b45391438043504353414031))).map Grid.toRows)
private def box27775_5_gram3_run0 : Option (Grid 12) := box27775_5_gram3_run0Rows.map Grid.ofRows
private theorem box27775_5_gram3_run0_eq : (box27775_5_gram1_right.bind (run row27775Orientation.signs 32 0x60535043607276a16590435061505096a69565b350636072706276a1a69561946094b3847184708465b3b453645387a18490a6b5ba85b38465b3859384938193b45391438043504353414031)) = box27775_5_gram3_run0 := by decide +kernel

private def box27775_5_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_5_gram3_run0.bind (run row27775Orientation.signs 6 0x60535043607276a165904350))).map Grid.toRows)
private def box27775_5_gram3_run32 : Option (Grid 12) := box27775_5_gram3_run32Rows.map Grid.ofRows
private theorem box27775_5_gram3_run32_eq : (box27775_5_gram3_run0.bind (run row27775Orientation.signs 6 0x60535043607276a165904350)) = box27775_5_gram3_run32 := by decide +kernel

private theorem box27775_5_gram3_run : box27775_5_gram1_right.bind (run row27775Orientation.signs 38 0x60535043607276a16590435061505096a69565b350636072706276a1a69561946094b3847184708465b3b453645387a18490a6b5ba85b38465b3859384938193b45391438043504353414031) = box27775_5_gram3_run32 :=
  run_from_eq row27775Orientation.signs 32 6 0x60535043607276a16590435061505096a69565b350636072706276a1a69561946094b3847184708465b3b453645387a18490a6b5ba85b38465b3859384938193b45391438043504353414031 box27775_5_gram3_run0_eq (box27775_5_gram3_run32_eq)

def box27775_5_gram3 : Tree 12 := .close 38 0x60535043607276a16590435061505096a69565b350636072706276a1a69561946094b3847184708465b3b453645387a18490a6b5ba85b38465b3859384938193b45391438043504353414031
private theorem box27775_5_gram3_checked : box27775_5_gram3.checkToFrom row27775Orientation.signs (fun _ => false) box27775_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box27775_5_gram3_run (by decide +kernel)

def box27775_5_gram1 : Tree 12 := .split 2 0x40818043 3 4 (91263687569168) box27775_5_gram2 box27775_5_gram3
private theorem box27775_5_gram1_checked : box27775_5_gram1.checkToFrom row27775Orientation.signs (fun _ => false) box27775_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box27775_5_gram1_run box27775_5_gram1_left_eq box27775_5_gram1_right_eq box27775_5_gram2_checked box27775_5_gram3_checked

private theorem box27775_5_gram4_run : box27775_5_gram0_right.bind (run row27775Orientation.signs 0 0x0) = box27775_5_gram0_right :=
  run_from_zero row27775Orientation.signs 0 box27775_5_gram0_right

private def box27775_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_5_gram0_right 0 0 3 4 (168742723994950) false).map Grid.toRows)
private def box27775_5_gram4_left : Option (Grid 12) := box27775_5_gram4_leftRows.map Grid.ofRows
private theorem box27775_5_gram4_left_eq : splitChild? row27775Orientation.signs box27775_5_gram0_right 0 0 3 4 (168742723994950) false = box27775_5_gram4_left := by decide +kernel

private def box27775_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_5_gram0_right 0 0 3 4 (168742723994950) true).map Grid.toRows)
private def box27775_5_gram4_right : Option (Grid 12) := box27775_5_gram4_rightRows.map Grid.ofRows
private theorem box27775_5_gram4_right_eq : splitChild? row27775Orientation.signs box27775_5_gram0_right 0 0 3 4 (168742723994950) true = box27775_5_gram4_right := by decide +kernel

private def box27775_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_5_gram4_left.bind (run row27775Orientation.signs 32 0x8074706276b3b7637620732073b4b784607276a1b7a8a69561947184708464536153605387a1a6b5ba8565b38593849381939153914380435043534150414031))).map Grid.toRows)
private def box27775_5_gram5_run0 : Option (Grid 12) := box27775_5_gram5_run0Rows.map Grid.ofRows
private theorem box27775_5_gram5_run0_eq : (box27775_5_gram4_left.bind (run row27775Orientation.signs 32 0x8074706276b3b7637620732073b4b784607276a1b7a8a69561947184708464536153605387a1a6b5ba8565b38593849381939153914380435043534150414031)) = box27775_5_gram5_run0 := by decide +kernel

private theorem box27775_5_gram5_run : box27775_5_gram4_left.bind (run row27775Orientation.signs 32 0x8074706276b3b7637620732073b4b784607276a1b7a8a69561947184708464536153605387a1a6b5ba8565b38593849381939153914380435043534150414031) = box27775_5_gram5_run0 :=
  box27775_5_gram5_run0_eq

def box27775_5_gram5 : Tree 12 := .close 32 0x8074706276b3b7637620732073b4b784607276a1b7a8a69561947184708464536153605387a1a6b5ba8565b38593849381939153914380435043534150414031
private theorem box27775_5_gram5_checked : box27775_5_gram5.checkToFrom row27775Orientation.signs (fun _ => false) box27775_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box27775_5_gram5_run (by decide +kernel)

private def box27775_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_5_gram4_right.bind (run row27775Orientation.signs 32 0x706276a1a6717620a695a1956095705465b375637653915361537620a6b873a88695a39563956095ba8573948593905395406120709470549053605397a15031758465b3859384939143504353414031))).map Grid.toRows)
private def box27775_5_gram6_run0 : Option (Grid 12) := box27775_5_gram6_run0Rows.map Grid.ofRows
private theorem box27775_5_gram6_run0_eq : (box27775_5_gram4_right.bind (run row27775Orientation.signs 32 0x706276a1a6717620a695a1956095705465b375637653915361537620a6b873a88695a39563956095ba8573948593905395406120709470549053605397a15031758465b3859384939143504353414031)) = box27775_5_gram6_run0 := by decide +kernel

private def box27775_5_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_5_gram6_run0.bind (run row27775Orientation.signs 8 0x706276a1a6717620a695a19560957054))).map Grid.toRows)
private def box27775_5_gram6_run32 : Option (Grid 12) := box27775_5_gram6_run32Rows.map Grid.ofRows
private theorem box27775_5_gram6_run32_eq : (box27775_5_gram6_run0.bind (run row27775Orientation.signs 8 0x706276a1a6717620a695a19560957054)) = box27775_5_gram6_run32 := by decide +kernel

private theorem box27775_5_gram6_run : box27775_5_gram4_right.bind (run row27775Orientation.signs 40 0x706276a1a6717620a695a1956095705465b375637653915361537620a6b873a88695a39563956095ba8573948593905395406120709470549053605397a15031758465b3859384939143504353414031) = box27775_5_gram6_run32 :=
  run_from_eq row27775Orientation.signs 32 8 0x706276a1a6717620a695a1956095705465b375637653915361537620a6b873a88695a39563956095ba8573948593905395406120709470549053605397a15031758465b3859384939143504353414031 box27775_5_gram6_run0_eq (box27775_5_gram6_run32_eq)

def box27775_5_gram6 : Tree 12 := .close 40 0x706276a1a6717620a695a1956095705465b375637653915361537620a6b873a88695a39563956095ba8573948593905395406120709470549053605397a15031758465b3859384939143504353414031
private theorem box27775_5_gram6_checked : box27775_5_gram6.checkToFrom row27775Orientation.signs (fun _ => false) box27775_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box27775_5_gram6_run (by decide +kernel)

def box27775_5_gram4 : Tree 12 := .split 0 0x0 3 4 (168742723994950) box27775_5_gram5 box27775_5_gram6
private theorem box27775_5_gram4_checked : box27775_5_gram4.checkToFrom row27775Orientation.signs (fun _ => false) box27775_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box27775_5_gram4_run box27775_5_gram4_left_eq box27775_5_gram4_right_eq box27775_5_gram5_checked box27775_5_gram6_checked

def box27775_5_gram0 : Tree 12 := .split 1 0x4381 3 4 (130003205782059) box27775_5_gram1 box27775_5_gram4
private theorem box27775_5_gram0_checked : box27775_5_gram0.checkToFrom row27775Orientation.signs (fun _ => false) box27775_5_start = true :=
  Tree.checkToFrom_split_eq box27775_5_gram0_run box27775_5_gram0_left_eq box27775_5_gram0_right_eq box27775_5_gram1_checked box27775_5_gram4_checked

def box27775_5 : CoherenceTree 12 := .box box27775_5_gram0

theorem box27775_5_checked : box27775_5.withAngles row27775Pattern row27775Orientation.signs row27775Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27775Pattern) (s := row27775Orientation.signs) (cuts := row27775Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box27775_5_gram0)
    box27775_5_start_eq box27775_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
