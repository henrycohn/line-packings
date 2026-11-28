module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part21.Row10661Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part21.Row10661Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10661 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10661_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10661Pattern row10661Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box10661_4_start : Option (Grid 12) := box10661_4_startRows.map Grid.ofRows
private theorem box10661_4_start_eq : (some (angleStart row10661Pattern row10661Cuts (206373934487043, 206743370393976))) = box10661_4_start := by decide +kernel

private def box10661_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_4_start.bind (run row10661Orientation.signs 4 0x60323260908398a6))).map Grid.toRows)
private def box10661_4_gram0_run0 : Option (Grid 12) := box10661_4_gram0_run0Rows.map Grid.ofRows
private theorem box10661_4_gram0_run0_eq : (box10661_4_start.bind (run row10661Orientation.signs 4 0x60323260908398a6)) = box10661_4_gram0_run0 := by decide +kernel

private theorem box10661_4_gram0_run : box10661_4_start.bind (run row10661Orientation.signs 4 0x60323260908398a6) = box10661_4_gram0_run0 :=
  box10661_4_gram0_run0_eq

private def box10661_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10661Orientation.signs box10661_4_gram0_run0 0 0 3 9 (-113944985933378) false).map Grid.toRows)
private def box10661_4_gram0_left : Option (Grid 12) := box10661_4_gram0_leftRows.map Grid.ofRows
private theorem box10661_4_gram0_left_eq : splitChild? row10661Orientation.signs box10661_4_gram0_run0 0 0 3 9 (-113944985933378) false = box10661_4_gram0_left := by decide +kernel

private def box10661_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10661Orientation.signs box10661_4_gram0_run0 0 0 3 9 (-113944985933378) true).map Grid.toRows)
private def box10661_4_gram0_right : Option (Grid 12) := box10661_4_gram0_rightRows.map Grid.ofRows
private theorem box10661_4_gram0_right_eq : splitChild? row10661Orientation.signs box10661_4_gram0_run0 0 0 3 9 (-113944985933378) true = box10661_4_gram0_right := by decide +kernel

private def box10661_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_4_gram0_left.bind (run row10661Orientation.signs 1 0x6397))).map Grid.toRows)
private def box10661_4_gram1_run0 : Option (Grid 12) := box10661_4_gram1_run0Rows.map Grid.ofRows
private theorem box10661_4_gram1_run0_eq : (box10661_4_gram0_left.bind (run row10661Orientation.signs 1 0x6397)) = box10661_4_gram1_run0 := by decide +kernel

private theorem box10661_4_gram1_run : box10661_4_gram0_left.bind (run row10661Orientation.signs 1 0x6397) = box10661_4_gram1_run0 :=
  box10661_4_gram1_run0_eq

def box10661_4_gram1 : Tree 12 := .close 1 0x6397
private theorem box10661_4_gram1_checked : box10661_4_gram1.checkToFrom row10661Orientation.signs (fun _ => false) box10661_4_gram0_left = true :=
  Tree.checkToFrom_close_eq box10661_4_gram1_run (by decide +kernel)

private def box10661_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_4_gram0_right.bind (run row10661Orientation.signs 32 0x403143104031438043104031438043104031438043104031438043104031438043104031438043104031438043104031438043104031438043104031438076934031))).map Grid.toRows)
private def box10661_4_gram2_run0 : Option (Grid 12) := box10661_4_gram2_run0Rows.map Grid.ofRows
private theorem box10661_4_gram2_run0_eq : (box10661_4_gram0_right.bind (run row10661Orientation.signs 32 0x403143104031438043104031438043104031438043104031438043104031438043104031438043104031438043104031438043104031438043104031438076934031)) = box10661_4_gram2_run0 := by decide +kernel

private def box10661_4_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_4_gram2_run0.bind (run row10661Orientation.signs 1 0x4031))).map Grid.toRows)
private def box10661_4_gram2_run32 : Option (Grid 12) := box10661_4_gram2_run32Rows.map Grid.ofRows
private theorem box10661_4_gram2_run32_eq : (box10661_4_gram2_run0.bind (run row10661Orientation.signs 1 0x4031)) = box10661_4_gram2_run32 := by decide +kernel

private theorem box10661_4_gram2_run : box10661_4_gram0_right.bind (run row10661Orientation.signs 33 0x403143104031438043104031438043104031438043104031438043104031438043104031438043104031438043104031438043104031438043104031438076934031) = box10661_4_gram2_run32 :=
  run_from_eq row10661Orientation.signs 32 1 0x403143104031438043104031438043104031438043104031438043104031438043104031438043104031438043104031438043104031438043104031438076934031 box10661_4_gram2_run0_eq (box10661_4_gram2_run32_eq)

private def box10661_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10661Orientation.signs box10661_4_gram2_run32 0 0 3 4 (93671218233740) false).map Grid.toRows)
private def box10661_4_gram2_left : Option (Grid 12) := box10661_4_gram2_leftRows.map Grid.ofRows
private theorem box10661_4_gram2_left_eq : splitChild? row10661Orientation.signs box10661_4_gram2_run32 0 0 3 4 (93671218233740) false = box10661_4_gram2_left := by decide +kernel

private def box10661_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10661Orientation.signs box10661_4_gram2_run32 0 0 3 4 (93671218233740) true).map Grid.toRows)
private def box10661_4_gram2_right : Option (Grid 12) := box10661_4_gram2_rightRows.map Grid.ofRows
private theorem box10661_4_gram2_right_eq : splitChild? row10661Orientation.signs box10661_4_gram2_run32 0 0 3 4 (93671218233740) true = box10661_4_gram2_right := by decide +kernel

private def box10661_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_4_gram2_left.bind (run row10661Orientation.signs 28 0x4310437640766374607460737643769143806470617061846074607370637643769140314380647061707630618460846483814370434031))).map Grid.toRows)
private def box10661_4_gram3_run0 : Option (Grid 12) := box10661_4_gram3_run0Rows.map Grid.ofRows
private theorem box10661_4_gram3_run0_eq : (box10661_4_gram2_left.bind (run row10661Orientation.signs 28 0x4310437640766374607460737643769143806470617061846074607370637643769140314380647061707630618460846483814370434031)) = box10661_4_gram3_run0 := by decide +kernel

private theorem box10661_4_gram3_run : box10661_4_gram2_left.bind (run row10661Orientation.signs 28 0x4310437640766374607460737643769143806470617061846074607370637643769140314380647061707630618460846483814370434031) = box10661_4_gram3_run0 :=
  box10661_4_gram3_run0_eq

def box10661_4_gram3 : Tree 12 := .close 28 0x4310437640766374607460737643769143806470617061846074607370637643769140314380647061707630618460846483814370434031
private theorem box10661_4_gram3_checked : box10661_4_gram3.checkToFrom row10661Orientation.signs (fun _ => false) box10661_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box10661_4_gram3_run (by decide +kernel)

private def box10661_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_4_gram2_right.bind (run row10661Orientation.signs 32 0x407660746473704360327460326076407630632043106487608487438043704360324031647032608740431070436043603240313260431060a8a09490846493a04140314310))).map Grid.toRows)
private def box10661_4_gram4_run0 : Option (Grid 12) := box10661_4_gram4_run0Rows.map Grid.ofRows
private theorem box10661_4_gram4_run0_eq : (box10661_4_gram2_right.bind (run row10661Orientation.signs 32 0x407660746473704360327460326076407630632043106487608487438043704360324031647032608740431070436043603240313260431060a8a09490846493a04140314310)) = box10661_4_gram4_run0 := by decide +kernel

private def box10661_4_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_4_gram4_run0.bind (run row10661Orientation.signs 3 0x407660746473))).map Grid.toRows)
private def box10661_4_gram4_run32 : Option (Grid 12) := box10661_4_gram4_run32Rows.map Grid.ofRows
private theorem box10661_4_gram4_run32_eq : (box10661_4_gram4_run0.bind (run row10661Orientation.signs 3 0x407660746473)) = box10661_4_gram4_run32 := by decide +kernel

private theorem box10661_4_gram4_run : box10661_4_gram2_right.bind (run row10661Orientation.signs 35 0x407660746473704360327460326076407630632043106487608487438043704360324031647032608740431070436043603240313260431060a8a09490846493a04140314310) = box10661_4_gram4_run32 :=
  run_from_eq row10661Orientation.signs 32 3 0x407660746473704360327460326076407630632043106487608487438043704360324031647032608740431070436043603240313260431060a8a09490846493a04140314310 box10661_4_gram4_run0_eq (box10661_4_gram4_run32_eq)

def box10661_4_gram4 : Tree 12 := .close 35 0x407660746473704360327460326076407630632043106487608487438043704360324031647032608740431070436043603240313260431060a8a09490846493a04140314310
private theorem box10661_4_gram4_checked : box10661_4_gram4.checkToFrom row10661Orientation.signs (fun _ => false) box10661_4_gram2_right = true :=
  Tree.checkToFrom_close_eq box10661_4_gram4_run (by decide +kernel)

def box10661_4_gram2 : Tree 12 := .split 33 0x403143104031438043104031438043104031438043104031438043104031438043104031438043104031438043104031438043104031438043104031438076934031 3 4 (93671218233740) box10661_4_gram3 box10661_4_gram4
private theorem box10661_4_gram2_checked : box10661_4_gram2.checkToFrom row10661Orientation.signs (fun _ => false) box10661_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box10661_4_gram2_run box10661_4_gram2_left_eq box10661_4_gram2_right_eq box10661_4_gram3_checked box10661_4_gram4_checked

def box10661_4_gram0 : Tree 12 := .split 4 0x60323260908398a6 3 9 (-113944985933378) box10661_4_gram1 box10661_4_gram2
private theorem box10661_4_gram0_checked : box10661_4_gram0.checkToFrom row10661Orientation.signs (fun _ => false) box10661_4_start = true :=
  Tree.checkToFrom_split_eq box10661_4_gram0_run box10661_4_gram0_left_eq box10661_4_gram0_right_eq box10661_4_gram1_checked box10661_4_gram2_checked

def box10661_4 : CoherenceTree 12 := .box box10661_4_gram0

theorem box10661_4_checked : box10661_4.withAngles row10661Pattern row10661Orientation.signs row10661Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10661Pattern) (s := row10661Orientation.signs) (cuts := row10661Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box10661_4_gram0)
    box10661_4_start_eq box10661_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
