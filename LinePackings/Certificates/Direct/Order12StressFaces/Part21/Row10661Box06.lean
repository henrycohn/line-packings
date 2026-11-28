module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part21.Row10661Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part21.Row10661Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10661 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10661_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10661Pattern row10661Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box10661_6_start : Option (Grid 12) := box10661_6_startRows.map Grid.ofRows
private theorem box10661_6_start_eq : (some (angleStart row10661Pattern row10661Cuts (207112806300908, 207482242207841))) = box10661_6_start := by decide +kernel

private theorem box10661_6_gram0_run : box10661_6_start.bind (run row10661Orientation.signs 0 0x0) = box10661_6_start :=
  run_from_zero row10661Orientation.signs 0 box10661_6_start

private def box10661_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10661Orientation.signs box10661_6_start 0 0 3 9 (-115399824534878) false).map Grid.toRows)
private def box10661_6_gram0_left : Option (Grid 12) := box10661_6_gram0_leftRows.map Grid.ofRows
private theorem box10661_6_gram0_left_eq : splitChild? row10661Orientation.signs box10661_6_start 0 0 3 9 (-115399824534878) false = box10661_6_gram0_left := by decide +kernel

private def box10661_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10661Orientation.signs box10661_6_start 0 0 3 9 (-115399824534878) true).map Grid.toRows)
private def box10661_6_gram0_right : Option (Grid 12) := box10661_6_gram0_rightRows.map Grid.ofRows
private theorem box10661_6_gram0_right_eq : splitChild? row10661Orientation.signs box10661_6_start 0 0 3 9 (-115399824534878) true = box10661_6_gram0_right := by decide +kernel

private def box10661_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_6_gram0_left.bind (run row10661Orientation.signs 1 0x6397))).map Grid.toRows)
private def box10661_6_gram1_run0 : Option (Grid 12) := box10661_6_gram1_run0Rows.map Grid.ofRows
private theorem box10661_6_gram1_run0_eq : (box10661_6_gram0_left.bind (run row10661Orientation.signs 1 0x6397)) = box10661_6_gram1_run0 := by decide +kernel

private theorem box10661_6_gram1_run : box10661_6_gram0_left.bind (run row10661Orientation.signs 1 0x6397) = box10661_6_gram1_run0 :=
  box10661_6_gram1_run0_eq

def box10661_6_gram1 : Tree 12 := .close 1 0x6397
private theorem box10661_6_gram1_checked : box10661_6_gram1.checkToFrom row10661Orientation.signs (fun _ => false) box10661_6_gram0_left = true :=
  Tree.checkToFrom_close_eq box10661_6_gram1_run (by decide +kernel)

private def box10661_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_6_gram0_right.bind (run row10661Orientation.signs 9 0x403143804310403143804310403143804031))).map Grid.toRows)
private def box10661_6_gram2_run0 : Option (Grid 12) := box10661_6_gram2_run0Rows.map Grid.ofRows
private theorem box10661_6_gram2_run0_eq : (box10661_6_gram0_right.bind (run row10661Orientation.signs 9 0x403143804310403143804310403143804031)) = box10661_6_gram2_run0 := by decide +kernel

private theorem box10661_6_gram2_run : box10661_6_gram0_right.bind (run row10661Orientation.signs 9 0x403143804310403143804310403143804031) = box10661_6_gram2_run0 :=
  box10661_6_gram2_run0_eq

private def box10661_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10661Orientation.signs box10661_6_gram2_run0 0 0 3 4 (95465932855418) false).map Grid.toRows)
private def box10661_6_gram2_left : Option (Grid 12) := box10661_6_gram2_leftRows.map Grid.ofRows
private theorem box10661_6_gram2_left_eq : splitChild? row10661Orientation.signs box10661_6_gram2_run0 0 0 3 4 (95465932855418) false = box10661_6_gram2_left := by decide +kernel

private def box10661_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10661Orientation.signs box10661_6_gram2_run0 0 0 3 4 (95465932855418) true).map Grid.toRows)
private def box10661_6_gram2_right : Option (Grid 12) := box10661_6_gram2_rightRows.map Grid.ofRows
private theorem box10661_6_gram2_right_eq : splitChild? row10661Orientation.signs box10661_6_gram2_run0 0 0 3 4 (95465932855418) true = box10661_6_gram2_right := by decide +kernel

private def box10661_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_6_gram2_left.bind (run row10661Orientation.signs 32 0x304143764076637460746073746376437691438064706170617460746073706376437043769140314380647061706184607460327691403143806470617032607630618460846483706381437043604360324031438032604031))).map Grid.toRows)
private def box10661_6_gram3_run0 : Option (Grid 12) := box10661_6_gram3_run0Rows.map Grid.ofRows
private theorem box10661_6_gram3_run0_eq : (box10661_6_gram2_left.bind (run row10661Orientation.signs 32 0x304143764076637460746073746376437691438064706170617460746073706376437043769140314380647061706184607460327691403143806470617032607630618460846483706381437043604360324031438032604031)) = box10661_6_gram3_run0 := by decide +kernel

private def box10661_6_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_6_gram3_run0.bind (run row10661Orientation.signs 13 0x3041437640766374607460737463764376914380647061706174))).map Grid.toRows)
private def box10661_6_gram3_run32 : Option (Grid 12) := box10661_6_gram3_run32Rows.map Grid.ofRows
private theorem box10661_6_gram3_run32_eq : (box10661_6_gram3_run0.bind (run row10661Orientation.signs 13 0x3041437640766374607460737463764376914380647061706174)) = box10661_6_gram3_run32 := by decide +kernel

private theorem box10661_6_gram3_run : box10661_6_gram2_left.bind (run row10661Orientation.signs 45 0x304143764076637460746073746376437691438064706170617460746073706376437043769140314380647061706184607460327691403143806470617032607630618460846483706381437043604360324031438032604031) = box10661_6_gram3_run32 :=
  run_from_eq row10661Orientation.signs 32 13 0x304143764076637460746073746376437691438064706170617460746073706376437043769140314380647061706184607460327691403143806470617032607630618460846483706381437043604360324031438032604031 box10661_6_gram3_run0_eq (box10661_6_gram3_run32_eq)

def box10661_6_gram3 : Tree 12 := .close 45 0x304143764076637460746073746376437691438064706170617460746073706376437043769140314380647061706184607460327691403143806470617032607630618460846483706381437043604360324031438032604031
private theorem box10661_6_gram3_checked : box10661_6_gram3.checkToFrom row10661Orientation.signs (fun _ => false) box10661_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box10661_6_gram3_run (by decide +kernel)

private def box10661_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_6_gram2_right.bind (run row10661Orientation.signs 32 0x6074704360327460326076406320431060747043603276914031647061704310768461847183874381437043403132608740431070436043603240314310649340314310))).map Grid.toRows)
private def box10661_6_gram4_run0 : Option (Grid 12) := box10661_6_gram4_run0Rows.map Grid.ofRows
private theorem box10661_6_gram4_run0_eq : (box10661_6_gram2_right.bind (run row10661Orientation.signs 32 0x6074704360327460326076406320431060747043603276914031647061704310768461847183874381437043403132608740431070436043603240314310649340314310)) = box10661_6_gram4_run0 := by decide +kernel

private def box10661_6_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_6_gram4_run0.bind (run row10661Orientation.signs 2 0x60747043))).map Grid.toRows)
private def box10661_6_gram4_run32 : Option (Grid 12) := box10661_6_gram4_run32Rows.map Grid.ofRows
private theorem box10661_6_gram4_run32_eq : (box10661_6_gram4_run0.bind (run row10661Orientation.signs 2 0x60747043)) = box10661_6_gram4_run32 := by decide +kernel

private theorem box10661_6_gram4_run : box10661_6_gram2_right.bind (run row10661Orientation.signs 34 0x6074704360327460326076406320431060747043603276914031647061704310768461847183874381437043403132608740431070436043603240314310649340314310) = box10661_6_gram4_run32 :=
  run_from_eq row10661Orientation.signs 32 2 0x6074704360327460326076406320431060747043603276914031647061704310768461847183874381437043403132608740431070436043603240314310649340314310 box10661_6_gram4_run0_eq (box10661_6_gram4_run32_eq)

def box10661_6_gram4 : Tree 12 := .close 34 0x6074704360327460326076406320431060747043603276914031647061704310768461847183874381437043403132608740431070436043603240314310649340314310
private theorem box10661_6_gram4_checked : box10661_6_gram4.checkToFrom row10661Orientation.signs (fun _ => false) box10661_6_gram2_right = true :=
  Tree.checkToFrom_close_eq box10661_6_gram4_run (by decide +kernel)

def box10661_6_gram2 : Tree 12 := .split 9 0x403143804310403143804310403143804031 3 4 (95465932855418) box10661_6_gram3 box10661_6_gram4
private theorem box10661_6_gram2_checked : box10661_6_gram2.checkToFrom row10661Orientation.signs (fun _ => false) box10661_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box10661_6_gram2_run box10661_6_gram2_left_eq box10661_6_gram2_right_eq box10661_6_gram3_checked box10661_6_gram4_checked

def box10661_6_gram0 : Tree 12 := .split 0 0x0 3 9 (-115399824534878) box10661_6_gram1 box10661_6_gram2
private theorem box10661_6_gram0_checked : box10661_6_gram0.checkToFrom row10661Orientation.signs (fun _ => false) box10661_6_start = true :=
  Tree.checkToFrom_split_eq box10661_6_gram0_run box10661_6_gram0_left_eq box10661_6_gram0_right_eq box10661_6_gram1_checked box10661_6_gram2_checked

def box10661_6 : CoherenceTree 12 := .box box10661_6_gram0

theorem box10661_6_checked : box10661_6.withAngles row10661Pattern row10661Orientation.signs row10661Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10661Pattern) (s := row10661Orientation.signs) (cuts := row10661Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box10661_6_gram0)
    box10661_6_start_eq box10661_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
