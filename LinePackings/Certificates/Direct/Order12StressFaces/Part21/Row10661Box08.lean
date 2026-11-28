module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part21.Row10661Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part21.Row10661Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10661 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10661_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10661Pattern row10661Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box10661_8_start : Option (Grid 12) := box10661_8_startRows.map Grid.ofRows
private theorem box10661_8_start_eq : (some (angleStart row10661Pattern row10661Cuts (207851678114774, 208221114021707))) = box10661_8_start := by decide +kernel

private def box10661_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_8_start.bind (run row10661Orientation.signs 2 0x98a69063))).map Grid.toRows)
private def box10661_8_gram0_run0 : Option (Grid 12) := box10661_8_gram0_run0Rows.map Grid.ofRows
private theorem box10661_8_gram0_run0_eq : (box10661_8_start.bind (run row10661Orientation.signs 2 0x98a69063)) = box10661_8_gram0_run0 := by decide +kernel

private theorem box10661_8_gram0_run : box10661_8_start.bind (run row10661Orientation.signs 2 0x98a69063) = box10661_8_gram0_run0 :=
  box10661_8_gram0_run0_eq

private def box10661_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10661Orientation.signs box10661_8_gram0_run0 0 0 3 9 (-116858542213403) false).map Grid.toRows)
private def box10661_8_gram0_left : Option (Grid 12) := box10661_8_gram0_leftRows.map Grid.ofRows
private theorem box10661_8_gram0_left_eq : splitChild? row10661Orientation.signs box10661_8_gram0_run0 0 0 3 9 (-116858542213403) false = box10661_8_gram0_left := by decide +kernel

private def box10661_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10661Orientation.signs box10661_8_gram0_run0 0 0 3 9 (-116858542213403) true).map Grid.toRows)
private def box10661_8_gram0_right : Option (Grid 12) := box10661_8_gram0_rightRows.map Grid.ofRows
private theorem box10661_8_gram0_right_eq : splitChild? row10661Orientation.signs box10661_8_gram0_run0 0 0 3 9 (-116858542213403) true = box10661_8_gram0_right := by decide +kernel

private def box10661_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_8_gram0_left.bind (run row10661Orientation.signs 1 0x6397))).map Grid.toRows)
private def box10661_8_gram1_run0 : Option (Grid 12) := box10661_8_gram1_run0Rows.map Grid.ofRows
private theorem box10661_8_gram1_run0_eq : (box10661_8_gram0_left.bind (run row10661Orientation.signs 1 0x6397)) = box10661_8_gram1_run0 := by decide +kernel

private theorem box10661_8_gram1_run : box10661_8_gram0_left.bind (run row10661Orientation.signs 1 0x6397) = box10661_8_gram1_run0 :=
  box10661_8_gram1_run0_eq

def box10661_8_gram1 : Tree 12 := .close 1 0x6397
private theorem box10661_8_gram1_checked : box10661_8_gram1.checkToFrom row10661Orientation.signs (fun _ => false) box10661_8_gram0_left = true :=
  Tree.checkToFrom_close_eq box10661_8_gram1_run (by decide +kernel)

private def box10661_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_8_gram0_right.bind (run row10661Orientation.signs 19 0x4031438043104031438043104031438043104031438043104031438043104031438043104031))).map Grid.toRows)
private def box10661_8_gram2_run0 : Option (Grid 12) := box10661_8_gram2_run0Rows.map Grid.ofRows
private theorem box10661_8_gram2_run0_eq : (box10661_8_gram0_right.bind (run row10661Orientation.signs 19 0x4031438043104031438043104031438043104031438043104031438043104031438043104031)) = box10661_8_gram2_run0 := by decide +kernel

private theorem box10661_8_gram2_run : box10661_8_gram0_right.bind (run row10661Orientation.signs 19 0x4031438043104031438043104031438043104031438043104031438043104031438043104031) = box10661_8_gram2_run0 :=
  box10661_8_gram2_run0_eq

private def box10661_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10661Orientation.signs box10661_8_gram2_run0 0 0 3 4 (97285276063198) false).map Grid.toRows)
private def box10661_8_gram2_left : Option (Grid 12) := box10661_8_gram2_leftRows.map Grid.ofRows
private theorem box10661_8_gram2_left_eq : splitChild? row10661Orientation.signs box10661_8_gram2_run0 0 0 3 4 (97285276063198) false = box10661_8_gram2_left := by decide +kernel

private def box10661_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10661Orientation.signs box10661_8_gram2_run0 0 0 3 4 (97285276063198) true).map Grid.toRows)
private def box10661_8_gram2_right : Option (Grid 12) := box10661_8_gram2_rightRows.map Grid.ofRows
private theorem box10661_8_gram2_right_eq : splitChild? row10661Orientation.signs box10661_8_gram2_run0 0 0 3 4 (97285276063198) true = box10661_8_gram2_right := by decide +kernel

private def box10661_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_8_gram2_left.bind (run row10661Orientation.signs 4 0x4031438081434031))).map Grid.toRows)
private def box10661_8_gram3_run0 : Option (Grid 12) := box10661_8_gram3_run0Rows.map Grid.ofRows
private theorem box10661_8_gram3_run0_eq : (box10661_8_gram2_left.bind (run row10661Orientation.signs 4 0x4031438081434031)) = box10661_8_gram3_run0 := by decide +kernel

private theorem box10661_8_gram3_run : box10661_8_gram2_left.bind (run row10661Orientation.signs 4 0x4031438081434031) = box10661_8_gram3_run0 :=
  box10661_8_gram3_run0_eq

private def box10661_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10661Orientation.signs box10661_8_gram3_run0 0 0 3 9 (-71177256309251) false).map Grid.toRows)
private def box10661_8_gram3_left : Option (Grid 12) := box10661_8_gram3_leftRows.map Grid.ofRows
private theorem box10661_8_gram3_left_eq : splitChild? row10661Orientation.signs box10661_8_gram3_run0 0 0 3 9 (-71177256309251) false = box10661_8_gram3_left := by decide +kernel

private def box10661_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10661Orientation.signs box10661_8_gram3_run0 0 0 3 9 (-71177256309251) true).map Grid.toRows)
private def box10661_8_gram3_right : Option (Grid 12) := box10661_8_gram3_rightRows.map Grid.ofRows
private theorem box10661_8_gram3_right_eq : splitChild? row10661Orientation.signs box10661_8_gram3_run0 0 0 3 9 (-71177256309251) true = box10661_8_gram3_right := by decide +kernel

private def box10661_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_8_gram3_left.bind (run row10661Orientation.signs 9 0x64a3a397a7967691a3966184769364936193))).map Grid.toRows)
private def box10661_8_gram4_run0 : Option (Grid 12) := box10661_8_gram4_run0Rows.map Grid.ofRows
private theorem box10661_8_gram4_run0_eq : (box10661_8_gram3_left.bind (run row10661Orientation.signs 9 0x64a3a397a7967691a3966184769364936193)) = box10661_8_gram4_run0 := by decide +kernel

private theorem box10661_8_gram4_run : box10661_8_gram3_left.bind (run row10661Orientation.signs 9 0x64a3a397a7967691a3966184769364936193) = box10661_8_gram4_run0 :=
  box10661_8_gram4_run0_eq

private def box10661_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10661Orientation.signs box10661_8_gram4_run0 0 0 3 4 (73812367589434) false).map Grid.toRows)
private def box10661_8_gram4_left : Option (Grid 12) := box10661_8_gram4_leftRows.map Grid.ofRows
private theorem box10661_8_gram4_left_eq : splitChild? row10661Orientation.signs box10661_8_gram4_run0 0 0 3 4 (73812367589434) false = box10661_8_gram4_left := by decide +kernel

private def box10661_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10661Orientation.signs box10661_8_gram4_run0 0 0 3 4 (73812367589434) true).map Grid.toRows)
private def box10661_8_gram4_right : Option (Grid 12) := box10661_8_gram4_rightRows.map Grid.ofRows
private theorem box10661_8_gram4_right_eq : splitChild? row10661Orientation.signs box10661_8_gram4_run0 0 0 3 4 (73812367589434) true = box10661_8_gram4_right := by decide +kernel

private def box10661_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_8_gram4_left.bind (run row10661Orientation.signs 5 0x70644083607376437043))).map Grid.toRows)
private def box10661_8_gram5_run0 : Option (Grid 12) := box10661_8_gram5_run0Rows.map Grid.ofRows
private theorem box10661_8_gram5_run0_eq : (box10661_8_gram4_left.bind (run row10661Orientation.signs 5 0x70644083607376437043)) = box10661_8_gram5_run0 := by decide +kernel

private theorem box10661_8_gram5_run : box10661_8_gram4_left.bind (run row10661Orientation.signs 5 0x70644083607376437043) = box10661_8_gram5_run0 :=
  box10661_8_gram5_run0_eq

def box10661_8_gram5 : Tree 12 := .close 5 0x70644083607376437043
private theorem box10661_8_gram5_checked : box10661_8_gram5.checkToFrom row10661Orientation.signs (fun _ => false) box10661_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box10661_8_gram5_run (by decide +kernel)

private def box10661_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_8_gram4_right.bind (run row10661Orientation.signs 15 0x706464736073764376916470617074606397607370637643704360434031))).map Grid.toRows)
private def box10661_8_gram6_run0 : Option (Grid 12) := box10661_8_gram6_run0Rows.map Grid.ofRows
private theorem box10661_8_gram6_run0_eq : (box10661_8_gram4_right.bind (run row10661Orientation.signs 15 0x706464736073764376916470617074606397607370637643704360434031)) = box10661_8_gram6_run0 := by decide +kernel

private theorem box10661_8_gram6_run : box10661_8_gram4_right.bind (run row10661Orientation.signs 15 0x706464736073764376916470617074606397607370637643704360434031) = box10661_8_gram6_run0 :=
  box10661_8_gram6_run0_eq

def box10661_8_gram6 : Tree 12 := .close 15 0x706464736073764376916470617074606397607370637643704360434031
private theorem box10661_8_gram6_checked : box10661_8_gram6.checkToFrom row10661Orientation.signs (fun _ => false) box10661_8_gram4_right = true :=
  Tree.checkToFrom_close_eq box10661_8_gram6_run (by decide +kernel)

def box10661_8_gram4 : Tree 12 := .split 9 0x64a3a397a7967691a3966184769364936193 3 4 (73812367589434) box10661_8_gram5 box10661_8_gram6
private theorem box10661_8_gram4_checked : box10661_8_gram4.checkToFrom row10661Orientation.signs (fun _ => false) box10661_8_gram3_left = true :=
  Tree.checkToFrom_split_eq box10661_8_gram4_run box10661_8_gram4_left_eq box10661_8_gram4_right_eq box10661_8_gram5_checked box10661_8_gram6_checked

private def box10661_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_8_gram3_right.bind (run row10661Orientation.signs 11 0x60944093648390737043604360324073649370939031))).map Grid.toRows)
private def box10661_8_gram7_run0 : Option (Grid 12) := box10661_8_gram7_run0Rows.map Grid.ofRows
private theorem box10661_8_gram7_run0_eq : (box10661_8_gram3_right.bind (run row10661Orientation.signs 11 0x60944093648390737043604360324073649370939031)) = box10661_8_gram7_run0 := by decide +kernel

private theorem box10661_8_gram7_run : box10661_8_gram3_right.bind (run row10661Orientation.signs 11 0x60944093648390737043604360324073649370939031) = box10661_8_gram7_run0 :=
  box10661_8_gram7_run0_eq

def box10661_8_gram7 : Tree 12 := .close 11 0x60944093648390737043604360324073649370939031
private theorem box10661_8_gram7_checked : box10661_8_gram7.checkToFrom row10661Orientation.signs (fun _ => false) box10661_8_gram3_right = true :=
  Tree.checkToFrom_close_eq box10661_8_gram7_run (by decide +kernel)

def box10661_8_gram3 : Tree 12 := .split 4 0x4031438081434031 3 9 (-71177256309251) box10661_8_gram4 box10661_8_gram7
private theorem box10661_8_gram3_checked : box10661_8_gram3.checkToFrom row10661Orientation.signs (fun _ => false) box10661_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box10661_8_gram3_run box10661_8_gram3_left_eq box10661_8_gram3_right_eq box10661_8_gram4_checked box10661_8_gram7_checked

private def box10661_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_8_gram2_right.bind (run row10661Orientation.signs 32 0x50a8a5b7a796a076a7b57643804350627640a54075406540a5b7a796a076a0946084704350627691a041403164706170754065404310a19864877684618490846084508498747183874365438143804370436032403132608740431070436043603240314310649340314310))).map Grid.toRows)
private def box10661_8_gram8_run0 : Option (Grid 12) := box10661_8_gram8_run0Rows.map Grid.ofRows
private theorem box10661_8_gram8_run0_eq : (box10661_8_gram2_right.bind (run row10661Orientation.signs 32 0x50a8a5b7a796a076a7b57643804350627640a54075406540a5b7a796a076a0946084704350627691a041403164706170754065404310a19864877684618490846084508498747183874365438143804370436032403132608740431070436043603240314310649340314310)) = box10661_8_gram8_run0 := by decide +kernel

private def box10661_8_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_8_gram8_run0.bind (run row10661Orientation.signs 22 0x50a8a5b7a796a076a7b57643804350627640a54075406540a5b7a796a076a0946084704350627691a0414031))).map Grid.toRows)
private def box10661_8_gram8_run32 : Option (Grid 12) := box10661_8_gram8_run32Rows.map Grid.ofRows
private theorem box10661_8_gram8_run32_eq : (box10661_8_gram8_run0.bind (run row10661Orientation.signs 22 0x50a8a5b7a796a076a7b57643804350627640a54075406540a5b7a796a076a0946084704350627691a0414031)) = box10661_8_gram8_run32 := by decide +kernel

private theorem box10661_8_gram8_run : box10661_8_gram2_right.bind (run row10661Orientation.signs 54 0x50a8a5b7a796a076a7b57643804350627640a54075406540a5b7a796a076a0946084704350627691a041403164706170754065404310a19864877684618490846084508498747183874365438143804370436032403132608740431070436043603240314310649340314310) = box10661_8_gram8_run32 :=
  run_from_eq row10661Orientation.signs 32 22 0x50a8a5b7a796a076a7b57643804350627640a54075406540a5b7a796a076a0946084704350627691a041403164706170754065404310a19864877684618490846084508498747183874365438143804370436032403132608740431070436043603240314310649340314310 box10661_8_gram8_run0_eq (box10661_8_gram8_run32_eq)

def box10661_8_gram8 : Tree 12 := .close 54 0x50a8a5b7a796a076a7b57643804350627640a54075406540a5b7a796a076a0946084704350627691a041403164706170754065404310a19864877684618490846084508498747183874365438143804370436032403132608740431070436043603240314310649340314310
private theorem box10661_8_gram8_checked : box10661_8_gram8.checkToFrom row10661Orientation.signs (fun _ => false) box10661_8_gram2_right = true :=
  Tree.checkToFrom_close_eq box10661_8_gram8_run (by decide +kernel)

def box10661_8_gram2 : Tree 12 := .split 19 0x4031438043104031438043104031438043104031438043104031438043104031438043104031 3 4 (97285276063198) box10661_8_gram3 box10661_8_gram8
private theorem box10661_8_gram2_checked : box10661_8_gram2.checkToFrom row10661Orientation.signs (fun _ => false) box10661_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box10661_8_gram2_run box10661_8_gram2_left_eq box10661_8_gram2_right_eq box10661_8_gram3_checked box10661_8_gram8_checked

def box10661_8_gram0 : Tree 12 := .split 2 0x98a69063 3 9 (-116858542213403) box10661_8_gram1 box10661_8_gram2
private theorem box10661_8_gram0_checked : box10661_8_gram0.checkToFrom row10661Orientation.signs (fun _ => false) box10661_8_start = true :=
  Tree.checkToFrom_split_eq box10661_8_gram0_run box10661_8_gram0_left_eq box10661_8_gram0_right_eq box10661_8_gram1_checked box10661_8_gram2_checked

def box10661_8 : CoherenceTree 12 := .box box10661_8_gram0

theorem box10661_8_checked : box10661_8.withAngles row10661Pattern row10661Orientation.signs row10661Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10661Pattern) (s := row10661Orientation.signs) (cuts := row10661Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box10661_8_gram0)
    box10661_8_start_eq box10661_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
