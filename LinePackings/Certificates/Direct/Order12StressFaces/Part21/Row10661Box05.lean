module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part21.Row10661Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part21.Row10661Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10661 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10661_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10661Pattern row10661Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box10661_5_start : Option (Grid 12) := box10661_5_startRows.map Grid.ofRows
private theorem box10661_5_start_eq : (some (angleStart row10661Pattern row10661Cuts (206743370393976, 207112806300908))) = box10661_5_start := by decide +kernel

private def box10661_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_5_start.bind (run row10661Orientation.signs 2 0x60323260))).map Grid.toRows)
private def box10661_5_gram0_run0 : Option (Grid 12) := box10661_5_gram0_run0Rows.map Grid.ofRows
private theorem box10661_5_gram0_run0_eq : (box10661_5_start.bind (run row10661Orientation.signs 2 0x60323260)) = box10661_5_gram0_run0 := by decide +kernel

private theorem box10661_5_gram0_run : box10661_5_start.bind (run row10661Orientation.signs 2 0x60323260) = box10661_5_gram0_run0 :=
  box10661_5_gram0_run0_eq

private def box10661_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10661Orientation.signs box10661_5_gram0_run0 0 0 3 9 (-114671920349500) false).map Grid.toRows)
private def box10661_5_gram0_left : Option (Grid 12) := box10661_5_gram0_leftRows.map Grid.ofRows
private theorem box10661_5_gram0_left_eq : splitChild? row10661Orientation.signs box10661_5_gram0_run0 0 0 3 9 (-114671920349500) false = box10661_5_gram0_left := by decide +kernel

private def box10661_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10661Orientation.signs box10661_5_gram0_run0 0 0 3 9 (-114671920349500) true).map Grid.toRows)
private def box10661_5_gram0_right : Option (Grid 12) := box10661_5_gram0_rightRows.map Grid.ofRows
private theorem box10661_5_gram0_right_eq : splitChild? row10661Orientation.signs box10661_5_gram0_run0 0 0 3 9 (-114671920349500) true = box10661_5_gram0_right := by decide +kernel

private def box10661_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_5_gram0_left.bind (run row10661Orientation.signs 1 0x6397))).map Grid.toRows)
private def box10661_5_gram1_run0 : Option (Grid 12) := box10661_5_gram1_run0Rows.map Grid.ofRows
private theorem box10661_5_gram1_run0_eq : (box10661_5_gram0_left.bind (run row10661Orientation.signs 1 0x6397)) = box10661_5_gram1_run0 := by decide +kernel

private theorem box10661_5_gram1_run : box10661_5_gram0_left.bind (run row10661Orientation.signs 1 0x6397) = box10661_5_gram1_run0 :=
  box10661_5_gram1_run0_eq

def box10661_5_gram1 : Tree 12 := .close 1 0x6397
private theorem box10661_5_gram1_checked : box10661_5_gram1.checkToFrom row10661Orientation.signs (fun _ => false) box10661_5_gram0_left = true :=
  Tree.checkToFrom_close_eq box10661_5_gram1_run (by decide +kernel)

private def box10661_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_5_gram0_right.bind (run row10661Orientation.signs 22 0x4031431040314380431040314380431040314380431040314380431040314380431040314380431076934031))).map Grid.toRows)
private def box10661_5_gram2_run0 : Option (Grid 12) := box10661_5_gram2_run0Rows.map Grid.ofRows
private theorem box10661_5_gram2_run0_eq : (box10661_5_gram0_right.bind (run row10661Orientation.signs 22 0x4031431040314380431040314380431040314380431040314380431040314380431040314380431076934031)) = box10661_5_gram2_run0 := by decide +kernel

private theorem box10661_5_gram2_run : box10661_5_gram0_right.bind (run row10661Orientation.signs 22 0x4031431040314380431040314380431040314380431040314380431040314380431040314380431076934031) = box10661_5_gram2_run0 :=
  box10661_5_gram2_run0_eq

private def box10661_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10661Orientation.signs box10661_5_gram2_run0 0 0 3 4 (94565615824648) false).map Grid.toRows)
private def box10661_5_gram2_left : Option (Grid 12) := box10661_5_gram2_leftRows.map Grid.ofRows
private theorem box10661_5_gram2_left_eq : splitChild? row10661Orientation.signs box10661_5_gram2_run0 0 0 3 4 (94565615824648) false = box10661_5_gram2_left := by decide +kernel

private def box10661_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10661Orientation.signs box10661_5_gram2_run0 0 0 3 4 (94565615824648) true).map Grid.toRows)
private def box10661_5_gram2_right : Option (Grid 12) := box10661_5_gram2_rightRows.map Grid.ofRows
private theorem box10661_5_gram2_right_eq : splitChild? row10661Orientation.signs box10661_5_gram2_run0 0 0 3 4 (94565615824648) true = box10661_5_gram2_right := by decide +kernel

private def box10661_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_5_gram2_left.bind (run row10661Orientation.signs 32 0x70646073407370637643647074607640407663746074607374637063764370437691403143806470617061846074706376436032769140314380647061703260618460846483706381437043604340314380))).map Grid.toRows)
private def box10661_5_gram3_run0 : Option (Grid 12) := box10661_5_gram3_run0Rows.map Grid.ofRows
private theorem box10661_5_gram3_run0_eq : (box10661_5_gram2_left.bind (run row10661Orientation.signs 32 0x70646073407370637643647074607640407663746074607374637063764370437691403143806470617061846074706376436032769140314380647061703260618460846483706381437043604340314380)) = box10661_5_gram3_run0 := by decide +kernel

private def box10661_5_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_5_gram3_run0.bind (run row10661Orientation.signs 9 0x706460734073706376436470746076404076))).map Grid.toRows)
private def box10661_5_gram3_run32 : Option (Grid 12) := box10661_5_gram3_run32Rows.map Grid.ofRows
private theorem box10661_5_gram3_run32_eq : (box10661_5_gram3_run0.bind (run row10661Orientation.signs 9 0x706460734073706376436470746076404076)) = box10661_5_gram3_run32 := by decide +kernel

private theorem box10661_5_gram3_run : box10661_5_gram2_left.bind (run row10661Orientation.signs 41 0x70646073407370637643647074607640407663746074607374637063764370437691403143806470617061846074706376436032769140314380647061703260618460846483706381437043604340314380) = box10661_5_gram3_run32 :=
  run_from_eq row10661Orientation.signs 32 9 0x70646073407370637643647074607640407663746074607374637063764370437691403143806470617061846074706376436032769140314380647061703260618460846483706381437043604340314380 box10661_5_gram3_run0_eq (box10661_5_gram3_run32_eq)

def box10661_5_gram3 : Tree 12 := .close 41 0x70646073407370637643647074607640407663746074607374637063764370437691403143806470617061846074706376436032769140314380647061703260618460846483706381437043604340314380
private theorem box10661_5_gram3_checked : box10661_5_gram3.checkToFrom row10661Orientation.signs (fun _ => false) box10661_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box10661_5_gram3_run (by decide +kernel)

private def box10661_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_5_gram2_right.bind (run row10661Orientation.signs 32 0x75baa5b7a796a58676437691648064706170746075406540763043106184608450847183804370436032403164703260874043106543814370436043603240313260431040314310))).map Grid.toRows)
private def box10661_5_gram4_run0 : Option (Grid 12) := box10661_5_gram4_run0Rows.map Grid.ofRows
private theorem box10661_5_gram4_run0_eq : (box10661_5_gram2_right.bind (run row10661Orientation.signs 32 0x75baa5b7a796a58676437691648064706170746075406540763043106184608450847183804370436032403164703260874043106543814370436043603240313260431040314310)) = box10661_5_gram4_run0 := by decide +kernel

private def box10661_5_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_5_gram4_run0.bind (run row10661Orientation.signs 4 0x75baa5b7a796a586))).map Grid.toRows)
private def box10661_5_gram4_run32 : Option (Grid 12) := box10661_5_gram4_run32Rows.map Grid.ofRows
private theorem box10661_5_gram4_run32_eq : (box10661_5_gram4_run0.bind (run row10661Orientation.signs 4 0x75baa5b7a796a586)) = box10661_5_gram4_run32 := by decide +kernel

private theorem box10661_5_gram4_run : box10661_5_gram2_right.bind (run row10661Orientation.signs 36 0x75baa5b7a796a58676437691648064706170746075406540763043106184608450847183804370436032403164703260874043106543814370436043603240313260431040314310) = box10661_5_gram4_run32 :=
  run_from_eq row10661Orientation.signs 32 4 0x75baa5b7a796a58676437691648064706170746075406540763043106184608450847183804370436032403164703260874043106543814370436043603240313260431040314310 box10661_5_gram4_run0_eq (box10661_5_gram4_run32_eq)

def box10661_5_gram4 : Tree 12 := .close 36 0x75baa5b7a796a58676437691648064706170746075406540763043106184608450847183804370436032403164703260874043106543814370436043603240313260431040314310
private theorem box10661_5_gram4_checked : box10661_5_gram4.checkToFrom row10661Orientation.signs (fun _ => false) box10661_5_gram2_right = true :=
  Tree.checkToFrom_close_eq box10661_5_gram4_run (by decide +kernel)

def box10661_5_gram2 : Tree 12 := .split 22 0x4031431040314380431040314380431040314380431040314380431040314380431040314380431076934031 3 4 (94565615824648) box10661_5_gram3 box10661_5_gram4
private theorem box10661_5_gram2_checked : box10661_5_gram2.checkToFrom row10661Orientation.signs (fun _ => false) box10661_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box10661_5_gram2_run box10661_5_gram2_left_eq box10661_5_gram2_right_eq box10661_5_gram3_checked box10661_5_gram4_checked

def box10661_5_gram0 : Tree 12 := .split 2 0x60323260 3 9 (-114671920349500) box10661_5_gram1 box10661_5_gram2
private theorem box10661_5_gram0_checked : box10661_5_gram0.checkToFrom row10661Orientation.signs (fun _ => false) box10661_5_start = true :=
  Tree.checkToFrom_split_eq box10661_5_gram0_run box10661_5_gram0_left_eq box10661_5_gram0_right_eq box10661_5_gram1_checked box10661_5_gram2_checked

def box10661_5 : CoherenceTree 12 := .box box10661_5_gram0

theorem box10661_5_checked : box10661_5.withAngles row10661Pattern row10661Orientation.signs row10661Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10661Pattern) (s := row10661Orientation.signs) (cuts := row10661Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box10661_5_gram0)
    box10661_5_start_eq box10661_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
