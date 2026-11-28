module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27775Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27775Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27775 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27775_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27775Pattern row27775Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box27775_7_start : Option (Grid 12) := box27775_7_startRows.map Grid.ofRows
private theorem box27775_7_start_eq : (some (angleStart row27775Pattern row27775Cuts (207851678114774, 208221114021707))) = box27775_7_start := by decide +kernel

private def box27775_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_7_start.bind (run row27775Orientation.signs 3 0x659343818741))).map Grid.toRows)
private def box27775_7_gram0_run0 : Option (Grid 12) := box27775_7_gram0_run0Rows.map Grid.ofRows
private theorem box27775_7_gram0_run0_eq : (box27775_7_start.bind (run row27775Orientation.signs 3 0x659343818741)) = box27775_7_gram0_run0 := by decide +kernel

private theorem box27775_7_gram0_run : box27775_7_start.bind (run row27775Orientation.signs 3 0x659343818741) = box27775_7_gram0_run0 :=
  box27775_7_gram0_run0_eq

private def box27775_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_7_gram0_run0 0 0 3 4 (131280148111517) false).map Grid.toRows)
private def box27775_7_gram0_left : Option (Grid 12) := box27775_7_gram0_leftRows.map Grid.ofRows
private theorem box27775_7_gram0_left_eq : splitChild? row27775Orientation.signs box27775_7_gram0_run0 0 0 3 4 (131280148111517) false = box27775_7_gram0_left := by decide +kernel

private def box27775_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_7_gram0_run0 0 0 3 4 (131280148111517) true).map Grid.toRows)
private def box27775_7_gram0_right : Option (Grid 12) := box27775_7_gram0_rightRows.map Grid.ofRows
private theorem box27775_7_gram0_right_eq : splitChild? row27775Orientation.signs box27775_7_gram0_run0 0 0 3 4 (131280148111517) true = box27775_7_gram0_right := by decide +kernel

private theorem box27775_7_gram1_run : box27775_7_gram0_left.bind (run row27775Orientation.signs 0 0x0) = box27775_7_gram0_left :=
  run_from_zero row27775Orientation.signs 0 box27775_7_gram0_left

private def box27775_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_7_gram0_left 0 0 3 4 (92809665156422) false).map Grid.toRows)
private def box27775_7_gram1_left : Option (Grid 12) := box27775_7_gram1_leftRows.map Grid.ofRows
private theorem box27775_7_gram1_left_eq : splitChild? row27775Orientation.signs box27775_7_gram0_left 0 0 3 4 (92809665156422) false = box27775_7_gram1_left := by decide +kernel

private def box27775_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_7_gram0_left 0 0 3 4 (92809665156422) true).map Grid.toRows)
private def box27775_7_gram1_right : Option (Grid 12) := box27775_7_gram1_rightRows.map Grid.ofRows
private theorem box27775_7_gram1_right_eq : splitChild? row27775Orientation.signs box27775_7_gram0_left 0 0 3 4 (92809665156422) true = box27775_7_gram1_right := by decide +kernel

private def box27775_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_7_gram1_left.bind (run row27775Orientation.signs 30 0x8074706287a176a16120a69561946094718465b364b3b45353418490a6b8ba85b38487a143814081854184908193b453864391439043804353414031))).map Grid.toRows)
private def box27775_7_gram2_run0 : Option (Grid 12) := box27775_7_gram2_run0Rows.map Grid.ofRows
private theorem box27775_7_gram2_run0_eq : (box27775_7_gram1_left.bind (run row27775Orientation.signs 30 0x8074706287a176a16120a69561946094718465b364b3b45353418490a6b8ba85b38487a143814081854184908193b453864391439043804353414031)) = box27775_7_gram2_run0 := by decide +kernel

private theorem box27775_7_gram2_run : box27775_7_gram1_left.bind (run row27775Orientation.signs 30 0x8074706287a176a16120a69561946094718465b364b3b45353418490a6b8ba85b38487a143814081854184908193b453864391439043804353414031) = box27775_7_gram2_run0 :=
  box27775_7_gram2_run0_eq

def box27775_7_gram2 : Tree 12 := .close 30 0x8074706287a176a16120a69561946094718465b364b3b45353418490a6b8ba85b38487a143814081854184908193b453864391439043804353414031
private theorem box27775_7_gram2_checked : box27775_7_gram2.checkToFrom row27775Orientation.signs (fun _ => false) box27775_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box27775_7_gram2_run (by decide +kernel)

private def box27775_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_7_gram1_right.bind (run row27775Orientation.signs 6 0x87a1a6b5ba8565b385935341))).map Grid.toRows)
private def box27775_7_gram3_run0 : Option (Grid 12) := box27775_7_gram3_run0Rows.map Grid.ofRows
private theorem box27775_7_gram3_run0_eq : (box27775_7_gram1_right.bind (run row27775Orientation.signs 6 0x87a1a6b5ba8565b385935341)) = box27775_7_gram3_run0 := by decide +kernel

private theorem box27775_7_gram3_run : box27775_7_gram1_right.bind (run row27775Orientation.signs 6 0x87a1a6b5ba8565b385935341) = box27775_7_gram3_run0 :=
  box27775_7_gram3_run0_eq

private def box27775_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_7_gram3_run0 0 0 3 4 (112044906633969) false).map Grid.toRows)
private def box27775_7_gram3_left : Option (Grid 12) := box27775_7_gram3_leftRows.map Grid.ofRows
private theorem box27775_7_gram3_left_eq : splitChild? row27775Orientation.signs box27775_7_gram3_run0 0 0 3 4 (112044906633969) false = box27775_7_gram3_left := by decide +kernel

private def box27775_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_7_gram3_run0 0 0 3 4 (112044906633969) true).map Grid.toRows)
private def box27775_7_gram3_right : Option (Grid 12) := box27775_7_gram3_rightRows.map Grid.ofRows
private theorem box27775_7_gram3_right_eq : splitChild? row27775Orientation.signs box27775_7_gram3_run0 0 0 3 4 (112044906633969) true = box27775_7_gram3_right := by decide +kernel

private def box27775_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_7_gram3_left.bind (run row27775Orientation.signs 15 0x706276a1a69561947184708465b384936453605391438043504353414031))).map Grid.toRows)
private def box27775_7_gram4_run0 : Option (Grid 12) := box27775_7_gram4_run0Rows.map Grid.ofRows
private theorem box27775_7_gram4_run0_eq : (box27775_7_gram3_left.bind (run row27775Orientation.signs 15 0x706276a1a69561947184708465b384936453605391438043504353414031)) = box27775_7_gram4_run0 := by decide +kernel

private theorem box27775_7_gram4_run : box27775_7_gram3_left.bind (run row27775Orientation.signs 15 0x706276a1a69561947184708465b384936453605391438043504353414031) = box27775_7_gram4_run0 :=
  box27775_7_gram4_run0_eq

def box27775_7_gram4 : Tree 12 := .close 15 0x706276a1a69561947184708465b384936453605391438043504353414031
private theorem box27775_7_gram4_checked : box27775_7_gram4.checkToFrom row27775Orientation.signs (fun _ => false) box27775_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box27775_7_gram4_run (by decide +kernel)

private def box27775_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_7_gram3_right.bind (run row27775Orientation.signs 14 0x706276a1a6957184708465b384936153605395438043504353414031))).map Grid.toRows)
private def box27775_7_gram5_run0 : Option (Grid 12) := box27775_7_gram5_run0Rows.map Grid.ofRows
private theorem box27775_7_gram5_run0_eq : (box27775_7_gram3_right.bind (run row27775Orientation.signs 14 0x706276a1a6957184708465b384936153605395438043504353414031)) = box27775_7_gram5_run0 := by decide +kernel

private theorem box27775_7_gram5_run : box27775_7_gram3_right.bind (run row27775Orientation.signs 14 0x706276a1a6957184708465b384936153605395438043504353414031) = box27775_7_gram5_run0 :=
  box27775_7_gram5_run0_eq

def box27775_7_gram5 : Tree 12 := .close 14 0x706276a1a6957184708465b384936153605395438043504353414031
private theorem box27775_7_gram5_checked : box27775_7_gram5.checkToFrom row27775Orientation.signs (fun _ => false) box27775_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box27775_7_gram5_run (by decide +kernel)

def box27775_7_gram3 : Tree 12 := .split 6 0x87a1a6b5ba8565b385935341 3 4 (112044906633969) box27775_7_gram4 box27775_7_gram5
private theorem box27775_7_gram3_checked : box27775_7_gram3.checkToFrom row27775Orientation.signs (fun _ => false) box27775_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box27775_7_gram3_run box27775_7_gram3_left_eq box27775_7_gram3_right_eq box27775_7_gram4_checked box27775_7_gram5_checked

def box27775_7_gram1 : Tree 12 := .split 0 0x0 3 4 (92809665156422) box27775_7_gram2 box27775_7_gram3
private theorem box27775_7_gram1_checked : box27775_7_gram1.checkToFrom row27775Orientation.signs (fun _ => false) box27775_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box27775_7_gram1_run box27775_7_gram1_left_eq box27775_7_gram1_right_eq box27775_7_gram2_checked box27775_7_gram3_checked

private theorem box27775_7_gram6_run : box27775_7_gram0_right.bind (run row27775Orientation.signs 0 0x0) = box27775_7_gram0_right :=
  run_from_zero row27775Orientation.signs 0 box27775_7_gram0_right

private def box27775_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_7_gram0_right 0 0 3 4 (169750631066612) false).map Grid.toRows)
private def box27775_7_gram6_left : Option (Grid 12) := box27775_7_gram6_leftRows.map Grid.ofRows
private theorem box27775_7_gram6_left_eq : splitChild? row27775Orientation.signs box27775_7_gram0_right 0 0 3 4 (169750631066612) false = box27775_7_gram6_left := by decide +kernel

private def box27775_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_7_gram0_right 0 0 3 4 (169750631066612) true).map Grid.toRows)
private def box27775_7_gram6_right : Option (Grid 12) := box27775_7_gram6_rightRows.map Grid.ofRows
private theorem box27775_7_gram6_right_eq : splitChild? row27775Orientation.signs box27775_7_gram0_right 0 0 3 4 (169750631066612) true = box27775_7_gram6_right := by decide +kernel

private def box27775_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_7_gram6_left.bind (run row27775Orientation.signs 8 0x87a1a6b5ba8565b38593504353414031))).map Grid.toRows)
private def box27775_7_gram7_run0 : Option (Grid 12) := box27775_7_gram7_run0Rows.map Grid.ofRows
private theorem box27775_7_gram7_run0_eq : (box27775_7_gram6_left.bind (run row27775Orientation.signs 8 0x87a1a6b5ba8565b38593504353414031)) = box27775_7_gram7_run0 := by decide +kernel

private theorem box27775_7_gram7_run : box27775_7_gram6_left.bind (run row27775Orientation.signs 8 0x87a1a6b5ba8565b38593504353414031) = box27775_7_gram7_run0 :=
  box27775_7_gram7_run0_eq

private def box27775_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_7_gram7_run0 0 0 3 4 (150515389589064) false).map Grid.toRows)
private def box27775_7_gram7_left : Option (Grid 12) := box27775_7_gram7_leftRows.map Grid.ofRows
private theorem box27775_7_gram7_left_eq : splitChild? row27775Orientation.signs box27775_7_gram7_run0 0 0 3 4 (150515389589064) false = box27775_7_gram7_left := by decide +kernel

private def box27775_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_7_gram7_run0 0 0 3 4 (150515389589064) true).map Grid.toRows)
private def box27775_7_gram7_right : Option (Grid 12) := box27775_7_gram7_rightRows.map Grid.ofRows
private theorem box27775_7_gram7_right_eq : splitChild? row27775Orientation.signs box27775_7_gram7_run0 0 0 3 4 (150515389589064) true = box27775_7_gram7_right := by decide +kernel

private def box27775_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_7_gram7_left.bind (run row27775Orientation.signs 16 0x706276a1a6956194708465b38493645361536053954391438043504353414031))).map Grid.toRows)
private def box27775_7_gram8_run0 : Option (Grid 12) := box27775_7_gram8_run0Rows.map Grid.ofRows
private theorem box27775_7_gram8_run0_eq : (box27775_7_gram7_left.bind (run row27775Orientation.signs 16 0x706276a1a6956194708465b38493645361536053954391438043504353414031)) = box27775_7_gram8_run0 := by decide +kernel

private theorem box27775_7_gram8_run : box27775_7_gram7_left.bind (run row27775Orientation.signs 16 0x706276a1a6956194708465b38493645361536053954391438043504353414031) = box27775_7_gram8_run0 :=
  box27775_7_gram8_run0_eq

def box27775_7_gram8 : Tree 12 := .close 16 0x706276a1a6956194708465b38493645361536053954391438043504353414031
private theorem box27775_7_gram8_checked : box27775_7_gram8.checkToFrom row27775Orientation.signs (fun _ => false) box27775_7_gram7_left = true :=
  Tree.checkToFrom_close_eq box27775_7_gram8_run (by decide +kernel)

private def box27775_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_7_gram7_right.bind (run row27775Orientation.signs 21 0x706276a1a6717620a6956195609561947094708465b38493645361539053954391438043534150414031))).map Grid.toRows)
private def box27775_7_gram9_run0 : Option (Grid 12) := box27775_7_gram9_run0Rows.map Grid.ofRows
private theorem box27775_7_gram9_run0_eq : (box27775_7_gram7_right.bind (run row27775Orientation.signs 21 0x706276a1a6717620a6956195609561947094708465b38493645361539053954391438043534150414031)) = box27775_7_gram9_run0 := by decide +kernel

private theorem box27775_7_gram9_run : box27775_7_gram7_right.bind (run row27775Orientation.signs 21 0x706276a1a6717620a6956195609561947094708465b38493645361539053954391438043534150414031) = box27775_7_gram9_run0 :=
  box27775_7_gram9_run0_eq

def box27775_7_gram9 : Tree 12 := .close 21 0x706276a1a6717620a6956195609561947094708465b38493645361539053954391438043534150414031
private theorem box27775_7_gram9_checked : box27775_7_gram9.checkToFrom row27775Orientation.signs (fun _ => false) box27775_7_gram7_right = true :=
  Tree.checkToFrom_close_eq box27775_7_gram9_run (by decide +kernel)

def box27775_7_gram7 : Tree 12 := .split 8 0x87a1a6b5ba8565b38593504353414031 3 4 (150515389589064) box27775_7_gram8 box27775_7_gram9
private theorem box27775_7_gram7_checked : box27775_7_gram7.checkToFrom row27775Orientation.signs (fun _ => false) box27775_7_gram6_left = true :=
  Tree.checkToFrom_split_eq box27775_7_gram7_run box27775_7_gram7_left_eq box27775_7_gram7_right_eq box27775_7_gram8_checked box27775_7_gram9_checked

private def box27775_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_7_gram6_right.bind (run row27775Orientation.signs 32 0x706276a1a6717620a69561956095705465b37563706276a1762073a8b398a695a3956395a195619560957094705465b3b9509540b398a6b5ba8575848593b9539153b0539053b95061509540b06390536053503165b391435043734153414031))).map Grid.toRows)
private def box27775_7_gram10_run0 : Option (Grid 12) := box27775_7_gram10_run0Rows.map Grid.ofRows
private theorem box27775_7_gram10_run0_eq : (box27775_7_gram6_right.bind (run row27775Orientation.signs 32 0x706276a1a6717620a69561956095705465b37563706276a1762073a8b398a695a3956395a195619560957094705465b3b9509540b398a6b5ba8575848593b9539153b0539053b95061509540b06390536053503165b391435043734153414031)) = box27775_7_gram10_run0 := by decide +kernel

private def box27775_7_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_7_gram10_run0.bind (run row27775Orientation.signs 16 0x706276a1a6717620a69561956095705465b37563706276a1762073a8b398a695))).map Grid.toRows)
private def box27775_7_gram10_run32 : Option (Grid 12) := box27775_7_gram10_run32Rows.map Grid.ofRows
private theorem box27775_7_gram10_run32_eq : (box27775_7_gram10_run0.bind (run row27775Orientation.signs 16 0x706276a1a6717620a69561956095705465b37563706276a1762073a8b398a695)) = box27775_7_gram10_run32 := by decide +kernel

private theorem box27775_7_gram10_run : box27775_7_gram6_right.bind (run row27775Orientation.signs 48 0x706276a1a6717620a69561956095705465b37563706276a1762073a8b398a695a3956395a195619560957094705465b3b9509540b398a6b5ba8575848593b9539153b0539053b95061509540b06390536053503165b391435043734153414031) = box27775_7_gram10_run32 :=
  run_from_eq row27775Orientation.signs 32 16 0x706276a1a6717620a69561956095705465b37563706276a1762073a8b398a695a3956395a195619560957094705465b3b9509540b398a6b5ba8575848593b9539153b0539053b95061509540b06390536053503165b391435043734153414031 box27775_7_gram10_run0_eq (box27775_7_gram10_run32_eq)

def box27775_7_gram10 : Tree 12 := .close 48 0x706276a1a6717620a69561956095705465b37563706276a1762073a8b398a695a3956395a195619560957094705465b3b9509540b398a6b5ba8575848593b9539153b0539053b95061509540b06390536053503165b391435043734153414031
private theorem box27775_7_gram10_checked : box27775_7_gram10.checkToFrom row27775Orientation.signs (fun _ => false) box27775_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box27775_7_gram10_run (by decide +kernel)

def box27775_7_gram6 : Tree 12 := .split 0 0x0 3 4 (169750631066612) box27775_7_gram7 box27775_7_gram10
private theorem box27775_7_gram6_checked : box27775_7_gram6.checkToFrom row27775Orientation.signs (fun _ => false) box27775_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box27775_7_gram6_run box27775_7_gram6_left_eq box27775_7_gram6_right_eq box27775_7_gram7_checked box27775_7_gram10_checked

def box27775_7_gram0 : Tree 12 := .split 3 0x659343818741 3 4 (131280148111517) box27775_7_gram1 box27775_7_gram6
private theorem box27775_7_gram0_checked : box27775_7_gram0.checkToFrom row27775Orientation.signs (fun _ => false) box27775_7_start = true :=
  Tree.checkToFrom_split_eq box27775_7_gram0_run box27775_7_gram0_left_eq box27775_7_gram0_right_eq box27775_7_gram1_checked box27775_7_gram6_checked

def box27775_7 : CoherenceTree 12 := .box box27775_7_gram0

theorem box27775_7_checked : box27775_7.withAngles row27775Pattern row27775Orientation.signs row27775Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27775Pattern) (s := row27775Orientation.signs) (cuts := row27775Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box27775_7_gram0)
    box27775_7_start_eq box27775_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
