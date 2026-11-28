module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part21.Row10661Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part21.Row10661Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10661 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10661_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10661Pattern row10661Cuts (204526754952379, 205265626766245)))).map Grid.toRows)
private def box10661_1_start : Option (Grid 12) := box10661_1_startRows.map Grid.ofRows
private theorem box10661_1_start_eq : (some (angleStart row10661Pattern row10661Cuts (204526754952379, 205265626766245))) = box10661_1_start := by decide +kernel

private def box10661_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_1_start.bind (run row10661Orientation.signs 15 0x908490414031438043104031438043104031438043104031438098a64031))).map Grid.toRows)
private def box10661_1_gram0_run0 : Option (Grid 12) := box10661_1_gram0_run0Rows.map Grid.ofRows
private theorem box10661_1_gram0_run0_eq : (box10661_1_start.bind (run row10661Orientation.signs 15 0x908490414031438043104031438043104031438043104031438098a64031)) = box10661_1_gram0_run0 := by decide +kernel

private theorem box10661_1_gram0_run : box10661_1_start.bind (run row10661Orientation.signs 15 0x908490414031438043104031438043104031438043104031438098a64031) = box10661_1_gram0_run0 :=
  box10661_1_gram0_run0_eq

private def box10661_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10661Orientation.signs box10661_1_gram0_run0 0 0 3 9 (-110509578345066) false).map Grid.toRows)
private def box10661_1_gram0_left : Option (Grid 12) := box10661_1_gram0_leftRows.map Grid.ofRows
private theorem box10661_1_gram0_left_eq : splitChild? row10661Orientation.signs box10661_1_gram0_run0 0 0 3 9 (-110509578345066) false = box10661_1_gram0_left := by decide +kernel

private def box10661_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10661Orientation.signs box10661_1_gram0_run0 0 0 3 9 (-110509578345066) true).map Grid.toRows)
private def box10661_1_gram0_right : Option (Grid 12) := box10661_1_gram0_rightRows.map Grid.ofRows
private theorem box10661_1_gram0_right_eq : splitChild? row10661Orientation.signs box10661_1_gram0_run0 0 0 3 9 (-110509578345066) true = box10661_1_gram0_right := by decide +kernel

private def box10661_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_1_gram0_left.bind (run row10661Orientation.signs 17 0xa986a673a763764376916498a3964396a38643866184769364839863639781936193))).map Grid.toRows)
private def box10661_1_gram1_run0 : Option (Grid 12) := box10661_1_gram1_run0Rows.map Grid.ofRows
private theorem box10661_1_gram1_run0_eq : (box10661_1_gram0_left.bind (run row10661Orientation.signs 17 0xa986a673a763764376916498a3964396a38643866184769364839863639781936193)) = box10661_1_gram1_run0 := by decide +kernel

private theorem box10661_1_gram1_run : box10661_1_gram0_left.bind (run row10661Orientation.signs 17 0xa986a673a763764376916498a3964396a38643866184769364839863639781936193) = box10661_1_gram1_run0 :=
  box10661_1_gram1_run0_eq

def box10661_1_gram1 : Tree 12 := .close 17 0xa986a673a763764376916498a3964396a38643866184769364839863639781936193
private theorem box10661_1_gram1_checked : box10661_1_gram1.checkToFrom row10661Orientation.signs (fun _ => false) box10661_1_gram0_left = true :=
  Tree.checkToFrom_close_eq box10661_1_gram1_run (by decide +kernel)

private def box10661_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_1_gram0_right.bind (run row10661Orientation.signs 7 0x6032438032607693903140314310))).map Grid.toRows)
private def box10661_1_gram2_run0 : Option (Grid 12) := box10661_1_gram2_run0Rows.map Grid.ofRows
private theorem box10661_1_gram2_run0_eq : (box10661_1_gram0_right.bind (run row10661Orientation.signs 7 0x6032438032607693903140314310)) = box10661_1_gram2_run0 := by decide +kernel

private theorem box10661_1_gram2_run : box10661_1_gram0_right.bind (run row10661Orientation.signs 7 0x6032438032607693903140314310) = box10661_1_gram2_run0 :=
  box10661_1_gram2_run0_eq

private def box10661_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10661Orientation.signs box10661_1_gram2_run0 0 0 3 4 (92025819887616) false).map Grid.toRows)
private def box10661_1_gram2_left : Option (Grid 12) := box10661_1_gram2_leftRows.map Grid.ofRows
private theorem box10661_1_gram2_left_eq : splitChild? row10661Orientation.signs box10661_1_gram2_run0 0 0 3 4 (92025819887616) false = box10661_1_gram2_left := by decide +kernel

private def box10661_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10661Orientation.signs box10661_1_gram2_run0 0 0 3 4 (92025819887616) true).map Grid.toRows)
private def box10661_1_gram2_right : Option (Grid 12) := box10661_1_gram2_rightRows.map Grid.ofRows
private theorem box10661_1_gram2_right_eq : splitChild? row10661Orientation.signs box10661_1_gram2_run0 0 0 3 4 (92025819887616) true = box10661_1_gram2_right := by decide +kernel

private def box10661_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_1_gram2_left.bind (run row10661Orientation.signs 31 0x7610619770966174607471836473607387637463764370437691903140314380647093706170874076306097618464839073706376438143704360434031))).map Grid.toRows)
private def box10661_1_gram3_run0 : Option (Grid 12) := box10661_1_gram3_run0Rows.map Grid.ofRows
private theorem box10661_1_gram3_run0_eq : (box10661_1_gram2_left.bind (run row10661Orientation.signs 31 0x7610619770966174607471836473607387637463764370437691903140314380647093706170874076306097618464839073706376438143704360434031)) = box10661_1_gram3_run0 := by decide +kernel

private theorem box10661_1_gram3_run : box10661_1_gram2_left.bind (run row10661Orientation.signs 31 0x7610619770966174607471836473607387637463764370437691903140314380647093706170874076306097618464839073706376438143704360434031) = box10661_1_gram3_run0 :=
  box10661_1_gram3_run0_eq

def box10661_1_gram3 : Tree 12 := .close 31 0x7610619770966174607471836473607387637463764370437691903140314380647093706170874076306097618464839073706376438143704360434031
private theorem box10661_1_gram3_checked : box10661_1_gram3.checkToFrom row10661Orientation.signs (fun _ => false) box10661_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box10661_1_gram3_run (by decide +kernel)

private def box10661_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_1_gram2_right.bind (run row10661Orientation.signs 18 0x76406074704376914031613043106184648381436043603240313260431060a8a0414031))).map Grid.toRows)
private def box10661_1_gram4_run0 : Option (Grid 12) := box10661_1_gram4_run0Rows.map Grid.ofRows
private theorem box10661_1_gram4_run0_eq : (box10661_1_gram2_right.bind (run row10661Orientation.signs 18 0x76406074704376914031613043106184648381436043603240313260431060a8a0414031)) = box10661_1_gram4_run0 := by decide +kernel

private theorem box10661_1_gram4_run : box10661_1_gram2_right.bind (run row10661Orientation.signs 18 0x76406074704376914031613043106184648381436043603240313260431060a8a0414031) = box10661_1_gram4_run0 :=
  box10661_1_gram4_run0_eq

def box10661_1_gram4 : Tree 12 := .close 18 0x76406074704376914031613043106184648381436043603240313260431060a8a0414031
private theorem box10661_1_gram4_checked : box10661_1_gram4.checkToFrom row10661Orientation.signs (fun _ => false) box10661_1_gram2_right = true :=
  Tree.checkToFrom_close_eq box10661_1_gram4_run (by decide +kernel)

def box10661_1_gram2 : Tree 12 := .split 7 0x6032438032607693903140314310 3 4 (92025819887616) box10661_1_gram3 box10661_1_gram4
private theorem box10661_1_gram2_checked : box10661_1_gram2.checkToFrom row10661Orientation.signs (fun _ => false) box10661_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box10661_1_gram2_run box10661_1_gram2_left_eq box10661_1_gram2_right_eq box10661_1_gram3_checked box10661_1_gram4_checked

def box10661_1_gram0 : Tree 12 := .split 15 0x908490414031438043104031438043104031438043104031438098a64031 3 9 (-110509578345066) box10661_1_gram1 box10661_1_gram2
private theorem box10661_1_gram0_checked : box10661_1_gram0.checkToFrom row10661Orientation.signs (fun _ => false) box10661_1_start = true :=
  Tree.checkToFrom_split_eq box10661_1_gram0_run box10661_1_gram0_left_eq box10661_1_gram0_right_eq box10661_1_gram1_checked box10661_1_gram2_checked

def box10661_1 : CoherenceTree 12 := .box box10661_1_gram0

theorem box10661_1_checked : box10661_1.withAngles row10661Pattern row10661Orientation.signs row10661Cuts
    (fun _ _ => false) (204526754952379, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10661Pattern) (s := row10661Orientation.signs) (cuts := row10661Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 205265626766245)) (t := box10661_1_gram0)
    box10661_1_start_eq box10661_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
