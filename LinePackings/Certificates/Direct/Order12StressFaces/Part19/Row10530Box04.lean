module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10530Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10530Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10530 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10530_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10530Pattern row10530Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box10530_4_start : Option (Grid 12) := box10530_4_startRows.map Grid.ofRows
private theorem box10530_4_start_eq : (some (angleStart row10530Pattern row10530Cuts (207112806300908, 207482242207841))) = box10530_4_start := by decide +kernel

private theorem box10530_4_gram0_run : box10530_4_start.bind (run row10530Orientation.signs 0 0x0) = box10530_4_start :=
  run_from_zero row10530Orientation.signs 0 box10530_4_start

private def box10530_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10530Orientation.signs box10530_4_start 0 0 3 9 (-115399824534878) false).map Grid.toRows)
private def box10530_4_gram0_left : Option (Grid 12) := box10530_4_gram0_leftRows.map Grid.ofRows
private theorem box10530_4_gram0_left_eq : splitChild? row10530Orientation.signs box10530_4_start 0 0 3 9 (-115399824534878) false = box10530_4_gram0_left := by decide +kernel

private def box10530_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10530Orientation.signs box10530_4_start 0 0 3 9 (-115399824534878) true).map Grid.toRows)
private def box10530_4_gram0_right : Option (Grid 12) := box10530_4_gram0_rightRows.map Grid.ofRows
private theorem box10530_4_gram0_right_eq : splitChild? row10530Orientation.signs box10530_4_start 0 0 3 9 (-115399824534878) true = box10530_4_gram0_right := by decide +kernel

private def box10530_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_4_gram0_left.bind (run row10530Orientation.signs 1 0x6397))).map Grid.toRows)
private def box10530_4_gram1_run0 : Option (Grid 12) := box10530_4_gram1_run0Rows.map Grid.ofRows
private theorem box10530_4_gram1_run0_eq : (box10530_4_gram0_left.bind (run row10530Orientation.signs 1 0x6397)) = box10530_4_gram1_run0 := by decide +kernel

private theorem box10530_4_gram1_run : box10530_4_gram0_left.bind (run row10530Orientation.signs 1 0x6397) = box10530_4_gram1_run0 :=
  box10530_4_gram1_run0_eq

def box10530_4_gram1 : Tree 12 := .close 1 0x6397
private theorem box10530_4_gram1_checked : box10530_4_gram1.checkToFrom row10530Orientation.signs (fun _ => false) box10530_4_gram0_left = true :=
  Tree.checkToFrom_close_eq box10530_4_gram1_run (by decide +kernel)

private def box10530_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_4_gram0_right.bind (run row10530Orientation.signs 14 0x40314380431040314380431040314380431040314380431040317693))).map Grid.toRows)
private def box10530_4_gram2_run0 : Option (Grid 12) := box10530_4_gram2_run0Rows.map Grid.ofRows
private theorem box10530_4_gram2_run0_eq : (box10530_4_gram0_right.bind (run row10530Orientation.signs 14 0x40314380431040314380431040314380431040314380431040317693)) = box10530_4_gram2_run0 := by decide +kernel

private theorem box10530_4_gram2_run : box10530_4_gram0_right.bind (run row10530Orientation.signs 14 0x40314380431040314380431040314380431040314380431040317693) = box10530_4_gram2_run0 :=
  box10530_4_gram2_run0_eq

private def box10530_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10530Orientation.signs box10530_4_gram2_run0 0 0 3 4 (95465932855418) false).map Grid.toRows)
private def box10530_4_gram2_left : Option (Grid 12) := box10530_4_gram2_leftRows.map Grid.ofRows
private theorem box10530_4_gram2_left_eq : splitChild? row10530Orientation.signs box10530_4_gram2_run0 0 0 3 4 (95465932855418) false = box10530_4_gram2_left := by decide +kernel

private def box10530_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10530Orientation.signs box10530_4_gram2_run0 0 0 3 4 (95465932855418) true).map Grid.toRows)
private def box10530_4_gram2_right : Option (Grid 12) := box10530_4_gram2_rightRows.map Grid.ofRows
private theorem box10530_4_gram2_right_eq : splitChild? row10530Orientation.signs box10530_4_gram2_run0 0 0 3 4 (95465932855418) true = box10530_4_gram2_right := by decide +kernel

private def box10530_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_4_gram2_left.bind (run row10530Orientation.signs 32 0x304143764076637460746473607374637643769143806470617063b8b37661746074b67360737063b64376437691403143806470617076b86184608487b364b3b6737063b6438143704360436032403143803260b384b37464834031))).map Grid.toRows)
private def box10530_4_gram3_run0 : Option (Grid 12) := box10530_4_gram3_run0Rows.map Grid.ofRows
private theorem box10530_4_gram3_run0_eq : (box10530_4_gram2_left.bind (run row10530Orientation.signs 32 0x304143764076637460746473607374637643769143806470617063b8b37661746074b67360737063b64376437691403143806470617076b86184608487b364b3b6737063b6438143704360436032403143803260b384b37464834031)) = box10530_4_gram3_run0 := by decide +kernel

private def box10530_4_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_4_gram3_run0.bind (run row10530Orientation.signs 14 0x304143764076637460746473607374637643769143806470617063b8))).map Grid.toRows)
private def box10530_4_gram3_run32 : Option (Grid 12) := box10530_4_gram3_run32Rows.map Grid.ofRows
private theorem box10530_4_gram3_run32_eq : (box10530_4_gram3_run0.bind (run row10530Orientation.signs 14 0x304143764076637460746473607374637643769143806470617063b8)) = box10530_4_gram3_run32 := by decide +kernel

private theorem box10530_4_gram3_run : box10530_4_gram2_left.bind (run row10530Orientation.signs 46 0x304143764076637460746473607374637643769143806470617063b8b37661746074b67360737063b64376437691403143806470617076b86184608487b364b3b6737063b6438143704360436032403143803260b384b37464834031) = box10530_4_gram3_run32 :=
  run_from_eq row10530Orientation.signs 32 14 0x304143764076637460746473607374637643769143806470617063b8b37661746074b67360737063b64376437691403143806470617076b86184608487b364b3b6737063b6438143704360436032403143803260b384b37464834031 box10530_4_gram3_run0_eq (box10530_4_gram3_run32_eq)

def box10530_4_gram3 : Tree 12 := .close 46 0x304143764076637460746473607374637643769143806470617063b8b37661746074b67360737063b64376437691403143806470617076b86184608487b364b3b6737063b6438143704360436032403143803260b384b37464834031
private theorem box10530_4_gram3_checked : box10530_4_gram3.checkToFrom row10530Orientation.signs (fun _ => false) box10530_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box10530_4_gram3_run (by decide +kernel)

private def box10530_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_4_gram2_right.bind (run row10530Orientation.signs 32 0x63206074746376437043769140316480647061707460431076b86184608471838743b643814380437043603240316470326087404310704360436032403132604310b374649340314310))).map Grid.toRows)
private def box10530_4_gram4_run0 : Option (Grid 12) := box10530_4_gram4_run0Rows.map Grid.ofRows
private theorem box10530_4_gram4_run0_eq : (box10530_4_gram2_right.bind (run row10530Orientation.signs 32 0x63206074746376437043769140316480647061707460431076b86184608471838743b643814380437043603240316470326087404310704360436032403132604310b374649340314310)) = box10530_4_gram4_run0 := by decide +kernel

private def box10530_4_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_4_gram4_run0.bind (run row10530Orientation.signs 5 0x63206074746376437043))).map Grid.toRows)
private def box10530_4_gram4_run32 : Option (Grid 12) := box10530_4_gram4_run32Rows.map Grid.ofRows
private theorem box10530_4_gram4_run32_eq : (box10530_4_gram4_run0.bind (run row10530Orientation.signs 5 0x63206074746376437043)) = box10530_4_gram4_run32 := by decide +kernel

private theorem box10530_4_gram4_run : box10530_4_gram2_right.bind (run row10530Orientation.signs 37 0x63206074746376437043769140316480647061707460431076b86184608471838743b643814380437043603240316470326087404310704360436032403132604310b374649340314310) = box10530_4_gram4_run32 :=
  run_from_eq row10530Orientation.signs 32 5 0x63206074746376437043769140316480647061707460431076b86184608471838743b643814380437043603240316470326087404310704360436032403132604310b374649340314310 box10530_4_gram4_run0_eq (box10530_4_gram4_run32_eq)

def box10530_4_gram4 : Tree 12 := .close 37 0x63206074746376437043769140316480647061707460431076b86184608471838743b643814380437043603240316470326087404310704360436032403132604310b374649340314310
private theorem box10530_4_gram4_checked : box10530_4_gram4.checkToFrom row10530Orientation.signs (fun _ => false) box10530_4_gram2_right = true :=
  Tree.checkToFrom_close_eq box10530_4_gram4_run (by decide +kernel)

def box10530_4_gram2 : Tree 12 := .split 14 0x40314380431040314380431040314380431040314380431040317693 3 4 (95465932855418) box10530_4_gram3 box10530_4_gram4
private theorem box10530_4_gram2_checked : box10530_4_gram2.checkToFrom row10530Orientation.signs (fun _ => false) box10530_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box10530_4_gram2_run box10530_4_gram2_left_eq box10530_4_gram2_right_eq box10530_4_gram3_checked box10530_4_gram4_checked

def box10530_4_gram0 : Tree 12 := .split 0 0x0 3 9 (-115399824534878) box10530_4_gram1 box10530_4_gram2
private theorem box10530_4_gram0_checked : box10530_4_gram0.checkToFrom row10530Orientation.signs (fun _ => false) box10530_4_start = true :=
  Tree.checkToFrom_split_eq box10530_4_gram0_run box10530_4_gram0_left_eq box10530_4_gram0_right_eq box10530_4_gram1_checked box10530_4_gram2_checked

def box10530_4 : CoherenceTree 12 := .box box10530_4_gram0

theorem box10530_4_checked : box10530_4.withAngles row10530Pattern row10530Orientation.signs row10530Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10530Pattern) (s := row10530Orientation.signs) (cuts := row10530Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box10530_4_gram0)
    box10530_4_start_eq box10530_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
