module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box10.Bounds

/-! # Gram checks for row 27034 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27034_10_gram367_run : box27034_10_gram366_left.bind (run row27034Orientation.signs 0 0x0) = box27034_10_gram366_left :=
  run_from_zero row27034Orientation.signs 0 box27034_10_gram366_left

private def box27034_10_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram366_left 0 0 4 6 (-116128698489512) false).map Grid.toRows)
private def box27034_10_gram367_left : Option (Grid 12) := box27034_10_gram367_leftRows.map Grid.ofRows
private theorem box27034_10_gram367_left_eq : splitChild? row27034Orientation.signs box27034_10_gram366_left 0 0 4 6 (-116128698489512) false = box27034_10_gram367_left := by decide +kernel

private def box27034_10_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram366_left 0 0 4 6 (-116128698489512) true).map Grid.toRows)
private def box27034_10_gram367_right : Option (Grid 12) := box27034_10_gram367_rightRows.map Grid.ofRows
private theorem box27034_10_gram367_right_eq : splitChild? row27034Orientation.signs box27034_10_gram366_left 0 0 4 6 (-116128698489512) true = box27034_10_gram367_right := by decide +kernel

private theorem box27034_10_gram368_run : box27034_10_gram367_left.bind (run row27034Orientation.signs 0 0x0) = box27034_10_gram367_left :=
  run_from_zero row27034Orientation.signs 0 box27034_10_gram367_left

private def box27034_10_gram368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram367_left 0 0 0 11 (160961508263774) false).map Grid.toRows)
private def box27034_10_gram368_left : Option (Grid 12) := box27034_10_gram368_leftRows.map Grid.ofRows
private theorem box27034_10_gram368_left_eq : splitChild? row27034Orientation.signs box27034_10_gram367_left 0 0 0 11 (160961508263774) false = box27034_10_gram368_left := by decide +kernel

private def box27034_10_gram368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram367_left 0 0 0 11 (160961508263774) true).map Grid.toRows)
private def box27034_10_gram368_right : Option (Grid 12) := box27034_10_gram368_rightRows.map Grid.ofRows
private theorem box27034_10_gram368_right_eq : splitChild? row27034Orientation.signs box27034_10_gram367_left 0 0 0 11 (160961508263774) true = box27034_10_gram368_right := by decide +kernel

private theorem box27034_10_gram369_run : box27034_10_gram368_left.bind (run row27034Orientation.signs 0 0x0) = box27034_10_gram368_left :=
  run_from_zero row27034Orientation.signs 0 box27034_10_gram368_left

private def box27034_10_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram368_left 0 0 0 6 (70267208676881) false).map Grid.toRows)
private def box27034_10_gram369_left : Option (Grid 12) := box27034_10_gram369_leftRows.map Grid.ofRows
private theorem box27034_10_gram369_left_eq : splitChild? row27034Orientation.signs box27034_10_gram368_left 0 0 0 6 (70267208676881) false = box27034_10_gram369_left := by decide +kernel

private def box27034_10_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram368_left 0 0 0 6 (70267208676881) true).map Grid.toRows)
private def box27034_10_gram369_right : Option (Grid 12) := box27034_10_gram369_rightRows.map Grid.ofRows
private theorem box27034_10_gram369_right_eq : splitChild? row27034Orientation.signs box27034_10_gram368_left 0 0 0 6 (70267208676881) true = box27034_10_gram369_right := by decide +kernel

private theorem box27034_10_gram370_run : box27034_10_gram369_left.bind (run row27034Orientation.signs 0 0x0) = box27034_10_gram369_left :=
  run_from_zero row27034Orientation.signs 0 box27034_10_gram369_left

private def box27034_10_gram370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram369_left 0 0 4 6 (-161990188302143) false).map Grid.toRows)
private def box27034_10_gram370_left : Option (Grid 12) := box27034_10_gram370_leftRows.map Grid.ofRows
private theorem box27034_10_gram370_left_eq : splitChild? row27034Orientation.signs box27034_10_gram369_left 0 0 4 6 (-161990188302143) false = box27034_10_gram370_left := by decide +kernel

private def box27034_10_gram370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram369_left 0 0 4 6 (-161990188302143) true).map Grid.toRows)
private def box27034_10_gram370_right : Option (Grid 12) := box27034_10_gram370_rightRows.map Grid.ofRows
private theorem box27034_10_gram370_right_eq : splitChild? row27034Orientation.signs box27034_10_gram369_left 0 0 4 6 (-161990188302143) true = box27034_10_gram370_right := by decide +kernel

private def box27034_10_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram370_left.bind (run row27034Orientation.signs 2 0xb4966394))).map Grid.toRows)
private def box27034_10_gram371_run0 : Option (Grid 12) := box27034_10_gram371_run0Rows.map Grid.ofRows
private theorem box27034_10_gram371_run0_eq : (box27034_10_gram370_left.bind (run row27034Orientation.signs 2 0xb4966394)) = box27034_10_gram371_run0 := by decide +kernel

private theorem box27034_10_gram371_run : box27034_10_gram370_left.bind (run row27034Orientation.signs 2 0xb4966394) = box27034_10_gram371_run0 :=
  box27034_10_gram371_run0_eq

private def box27034_10_gram371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram371_run0 0 0 0 11 (137516423338274) false).map Grid.toRows)
private def box27034_10_gram371_left : Option (Grid 12) := box27034_10_gram371_leftRows.map Grid.ofRows
private theorem box27034_10_gram371_left_eq : splitChild? row27034Orientation.signs box27034_10_gram371_run0 0 0 0 11 (137516423338274) false = box27034_10_gram371_left := by decide +kernel

private def box27034_10_gram371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram371_run0 0 0 0 11 (137516423338274) true).map Grid.toRows)
private def box27034_10_gram371_right : Option (Grid 12) := box27034_10_gram371_rightRows.map Grid.ofRows
private theorem box27034_10_gram371_right_eq : splitChild? row27034Orientation.signs box27034_10_gram371_run0 0 0 0 11 (137516423338274) true = box27034_10_gram371_right := by decide +kernel

private def box27034_10_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram371_left.bind (run row27034Orientation.signs 1 0xb310))).map Grid.toRows)
private def box27034_10_gram372_run0 : Option (Grid 12) := box27034_10_gram372_run0Rows.map Grid.ofRows
private theorem box27034_10_gram372_run0_eq : (box27034_10_gram371_left.bind (run row27034Orientation.signs 1 0xb310)) = box27034_10_gram372_run0 := by decide +kernel

private theorem box27034_10_gram372_run : box27034_10_gram371_left.bind (run row27034Orientation.signs 1 0xb310) = box27034_10_gram372_run0 :=
  box27034_10_gram372_run0_eq

private def box27034_10_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram372_run0 0 0 0 6 (47336463770565) false).map Grid.toRows)
private def box27034_10_gram372_left : Option (Grid 12) := box27034_10_gram372_leftRows.map Grid.ofRows
private theorem box27034_10_gram372_left_eq : splitChild? row27034Orientation.signs box27034_10_gram372_run0 0 0 0 6 (47336463770565) false = box27034_10_gram372_left := by decide +kernel

private def box27034_10_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram372_run0 0 0 0 6 (47336463770565) true).map Grid.toRows)
private def box27034_10_gram372_right : Option (Grid 12) := box27034_10_gram372_rightRows.map Grid.ofRows
private theorem box27034_10_gram372_right_eq : splitChild? row27034Orientation.signs box27034_10_gram372_run0 0 0 0 6 (47336463770565) true = box27034_10_gram372_right := by decide +kernel

private def box27034_10_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram372_left.bind (run row27034Orientation.signs 6 0x9043906292b69364b2606340))).map Grid.toRows)
private def box27034_10_gram373_run0 : Option (Grid 12) := box27034_10_gram373_run0Rows.map Grid.ofRows
private theorem box27034_10_gram373_run0_eq : (box27034_10_gram372_left.bind (run row27034Orientation.signs 6 0x9043906292b69364b2606340)) = box27034_10_gram373_run0 := by decide +kernel

private theorem box27034_10_gram373_run : box27034_10_gram372_left.bind (run row27034Orientation.signs 6 0x9043906292b69364b2606340) = box27034_10_gram373_run0 :=
  box27034_10_gram373_run0_eq

private def box27034_10_gram373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram373_run0 0 0 4 6 (-184920933208459) false).map Grid.toRows)
private def box27034_10_gram373_left : Option (Grid 12) := box27034_10_gram373_leftRows.map Grid.ofRows
private theorem box27034_10_gram373_left_eq : splitChild? row27034Orientation.signs box27034_10_gram373_run0 0 0 4 6 (-184920933208459) false = box27034_10_gram373_left := by decide +kernel

private def box27034_10_gram373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram373_run0 0 0 4 6 (-184920933208459) true).map Grid.toRows)
private def box27034_10_gram373_right : Option (Grid 12) := box27034_10_gram373_rightRows.map Grid.ofRows
private theorem box27034_10_gram373_right_eq : splitChild? row27034Orientation.signs box27034_10_gram373_run0 0 0 4 6 (-184920933208459) true = box27034_10_gram373_right := by decide +kernel

private def box27034_10_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram373_left.bind (run row27034Orientation.signs 7 0x9031936063409140639493649064))).map Grid.toRows)
private def box27034_10_gram374_run0 : Option (Grid 12) := box27034_10_gram374_run0Rows.map Grid.ofRows
private theorem box27034_10_gram374_run0_eq : (box27034_10_gram373_left.bind (run row27034Orientation.signs 7 0x9031936063409140639493649064)) = box27034_10_gram374_run0 := by decide +kernel

private theorem box27034_10_gram374_run : box27034_10_gram373_left.bind (run row27034Orientation.signs 7 0x9031936063409140639493649064) = box27034_10_gram374_run0 :=
  box27034_10_gram374_run0_eq

def box27034_10_gram374 : Tree 12 := .close 7 0x9031936063409140639493649064
private theorem box27034_10_gram374_checked : box27034_10_gram374.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram373_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram374_run (by decide +kernel)

private def box27034_10_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram373_right.bind (run row27034Orientation.signs 2 0xb054b460))).map Grid.toRows)
private def box27034_10_gram375_run0 : Option (Grid 12) := box27034_10_gram375_run0Rows.map Grid.ofRows
private theorem box27034_10_gram375_run0_eq : (box27034_10_gram373_right.bind (run row27034Orientation.signs 2 0xb054b460)) = box27034_10_gram375_run0 := by decide +kernel

private theorem box27034_10_gram375_run : box27034_10_gram373_right.bind (run row27034Orientation.signs 2 0xb054b460) = box27034_10_gram375_run0 :=
  box27034_10_gram375_run0_eq

def box27034_10_gram375 : Tree 12 := .close 2 0xb054b460
private theorem box27034_10_gram375_checked : box27034_10_gram375.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram373_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram375_run (by decide +kernel)

def box27034_10_gram373 : Tree 12 := .split 6 0x9043906292b69364b2606340 4 6 (-184920933208459) box27034_10_gram374 box27034_10_gram375
private theorem box27034_10_gram373_checked : box27034_10_gram373.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram372_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram373_run box27034_10_gram373_left_eq box27034_10_gram373_right_eq box27034_10_gram374_checked box27034_10_gram375_checked

private theorem box27034_10_gram376_run : box27034_10_gram372_right.bind (run row27034Orientation.signs 0 0x0) = box27034_10_gram372_right :=
  run_from_zero row27034Orientation.signs 0 box27034_10_gram372_right

private def box27034_10_gram376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram372_right 0 0 4 6 (-184920933208459) false).map Grid.toRows)
private def box27034_10_gram376_left : Option (Grid 12) := box27034_10_gram376_leftRows.map Grid.ofRows
private theorem box27034_10_gram376_left_eq : splitChild? row27034Orientation.signs box27034_10_gram372_right 0 0 4 6 (-184920933208459) false = box27034_10_gram376_left := by decide +kernel

private def box27034_10_gram376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram372_right 0 0 4 6 (-184920933208459) true).map Grid.toRows)
private def box27034_10_gram376_right : Option (Grid 12) := box27034_10_gram376_rightRows.map Grid.ofRows
private theorem box27034_10_gram376_right_eq : splitChild? row27034Orientation.signs box27034_10_gram372_right 0 0 4 6 (-184920933208459) true = box27034_10_gram376_right := by decide +kernel

private def box27034_10_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram376_left.bind (run row27034Orientation.signs 5 0xb463b4606340b4966394))).map Grid.toRows)
private def box27034_10_gram377_run0 : Option (Grid 12) := box27034_10_gram377_run0Rows.map Grid.ofRows
private theorem box27034_10_gram377_run0_eq : (box27034_10_gram376_left.bind (run row27034Orientation.signs 5 0xb463b4606340b4966394)) = box27034_10_gram377_run0 := by decide +kernel

private theorem box27034_10_gram377_run : box27034_10_gram376_left.bind (run row27034Orientation.signs 5 0xb463b4606340b4966394) = box27034_10_gram377_run0 :=
  box27034_10_gram377_run0_eq

def box27034_10_gram377 : Tree 12 := .close 5 0xb463b4606340b4966394
private theorem box27034_10_gram377_checked : box27034_10_gram377.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram376_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram377_run (by decide +kernel)

private def box27034_10_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram376_right.bind (run row27034Orientation.signs 3 0xb463b4606340))).map Grid.toRows)
private def box27034_10_gram378_run0 : Option (Grid 12) := box27034_10_gram378_run0Rows.map Grid.ofRows
private theorem box27034_10_gram378_run0_eq : (box27034_10_gram376_right.bind (run row27034Orientation.signs 3 0xb463b4606340)) = box27034_10_gram378_run0 := by decide +kernel

private theorem box27034_10_gram378_run : box27034_10_gram376_right.bind (run row27034Orientation.signs 3 0xb463b4606340) = box27034_10_gram378_run0 :=
  box27034_10_gram378_run0_eq

def box27034_10_gram378 : Tree 12 := .close 3 0xb463b4606340
private theorem box27034_10_gram378_checked : box27034_10_gram378.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram376_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram378_run (by decide +kernel)

def box27034_10_gram376 : Tree 12 := .split 0 0x0 4 6 (-184920933208459) box27034_10_gram377 box27034_10_gram378
private theorem box27034_10_gram376_checked : box27034_10_gram376.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram372_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram376_run box27034_10_gram376_left_eq box27034_10_gram376_right_eq box27034_10_gram377_checked box27034_10_gram378_checked

def box27034_10_gram372 : Tree 12 := .split 1 0xb310 0 6 (47336463770565) box27034_10_gram373 box27034_10_gram376
private theorem box27034_10_gram372_checked : box27034_10_gram372.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram371_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram372_run box27034_10_gram372_left_eq box27034_10_gram372_right_eq box27034_10_gram373_checked box27034_10_gram376_checked

private def box27034_10_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram371_right.bind (run row27034Orientation.signs 1 0xb310))).map Grid.toRows)
private def box27034_10_gram379_run0 : Option (Grid 12) := box27034_10_gram379_run0Rows.map Grid.ofRows
private theorem box27034_10_gram379_run0_eq : (box27034_10_gram371_right.bind (run row27034Orientation.signs 1 0xb310)) = box27034_10_gram379_run0 := by decide +kernel

private theorem box27034_10_gram379_run : box27034_10_gram371_right.bind (run row27034Orientation.signs 1 0xb310) = box27034_10_gram379_run0 :=
  box27034_10_gram379_run0_eq

private def box27034_10_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram379_run0 0 0 0 6 (47336463770565) false).map Grid.toRows)
private def box27034_10_gram379_left : Option (Grid 12) := box27034_10_gram379_leftRows.map Grid.ofRows
private theorem box27034_10_gram379_left_eq : splitChild? row27034Orientation.signs box27034_10_gram379_run0 0 0 0 6 (47336463770565) false = box27034_10_gram379_left := by decide +kernel

private def box27034_10_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram379_run0 0 0 0 6 (47336463770565) true).map Grid.toRows)
private def box27034_10_gram379_right : Option (Grid 12) := box27034_10_gram379_rightRows.map Grid.ofRows
private theorem box27034_10_gram379_right_eq : splitChild? row27034Orientation.signs box27034_10_gram379_run0 0 0 0 6 (47336463770565) true = box27034_10_gram379_right := by decide +kernel

private def box27034_10_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram379_left.bind (run row27034Orientation.signs 6 0x9043906292b69364b2606340))).map Grid.toRows)
private def box27034_10_gram380_run0 : Option (Grid 12) := box27034_10_gram380_run0Rows.map Grid.ofRows
private theorem box27034_10_gram380_run0_eq : (box27034_10_gram379_left.bind (run row27034Orientation.signs 6 0x9043906292b69364b2606340)) = box27034_10_gram380_run0 := by decide +kernel

private theorem box27034_10_gram380_run : box27034_10_gram379_left.bind (run row27034Orientation.signs 6 0x9043906292b69364b2606340) = box27034_10_gram380_run0 :=
  box27034_10_gram380_run0_eq

private def box27034_10_gram380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram380_run0 0 0 4 6 (-184920933208459) false).map Grid.toRows)
private def box27034_10_gram380_left : Option (Grid 12) := box27034_10_gram380_leftRows.map Grid.ofRows
private theorem box27034_10_gram380_left_eq : splitChild? row27034Orientation.signs box27034_10_gram380_run0 0 0 4 6 (-184920933208459) false = box27034_10_gram380_left := by decide +kernel

private def box27034_10_gram380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram380_run0 0 0 4 6 (-184920933208459) true).map Grid.toRows)
private def box27034_10_gram380_right : Option (Grid 12) := box27034_10_gram380_rightRows.map Grid.ofRows
private theorem box27034_10_gram380_right_eq : splitChild? row27034Orientation.signs box27034_10_gram380_run0 0 0 4 6 (-184920933208459) true = box27034_10_gram380_right := by decide +kernel

private def box27034_10_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram380_left.bind (run row27034Orientation.signs 7 0x9031936063409140639493649064))).map Grid.toRows)
private def box27034_10_gram381_run0 : Option (Grid 12) := box27034_10_gram381_run0Rows.map Grid.ofRows
private theorem box27034_10_gram381_run0_eq : (box27034_10_gram380_left.bind (run row27034Orientation.signs 7 0x9031936063409140639493649064)) = box27034_10_gram381_run0 := by decide +kernel

private theorem box27034_10_gram381_run : box27034_10_gram380_left.bind (run row27034Orientation.signs 7 0x9031936063409140639493649064) = box27034_10_gram381_run0 :=
  box27034_10_gram381_run0_eq

def box27034_10_gram381 : Tree 12 := .close 7 0x9031936063409140639493649064
private theorem box27034_10_gram381_checked : box27034_10_gram381.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram380_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram381_run (by decide +kernel)

private def box27034_10_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram380_right.bind (run row27034Orientation.signs 2 0xb364b460))).map Grid.toRows)
private def box27034_10_gram382_run0 : Option (Grid 12) := box27034_10_gram382_run0Rows.map Grid.ofRows
private theorem box27034_10_gram382_run0_eq : (box27034_10_gram380_right.bind (run row27034Orientation.signs 2 0xb364b460)) = box27034_10_gram382_run0 := by decide +kernel

private theorem box27034_10_gram382_run : box27034_10_gram380_right.bind (run row27034Orientation.signs 2 0xb364b460) = box27034_10_gram382_run0 :=
  box27034_10_gram382_run0_eq

def box27034_10_gram382 : Tree 12 := .close 2 0xb364b460
private theorem box27034_10_gram382_checked : box27034_10_gram382.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram380_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram382_run (by decide +kernel)

def box27034_10_gram380 : Tree 12 := .split 6 0x9043906292b69364b2606340 4 6 (-184920933208459) box27034_10_gram381 box27034_10_gram382
private theorem box27034_10_gram380_checked : box27034_10_gram380.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram379_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram380_run box27034_10_gram380_left_eq box27034_10_gram380_right_eq box27034_10_gram381_checked box27034_10_gram382_checked

private theorem box27034_10_gram383_run : box27034_10_gram379_right.bind (run row27034Orientation.signs 0 0x0) = box27034_10_gram379_right :=
  run_from_zero row27034Orientation.signs 0 box27034_10_gram379_right

private def box27034_10_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram379_right 0 0 4 6 (-184920933208459) false).map Grid.toRows)
private def box27034_10_gram383_left : Option (Grid 12) := box27034_10_gram383_leftRows.map Grid.ofRows
private theorem box27034_10_gram383_left_eq : splitChild? row27034Orientation.signs box27034_10_gram379_right 0 0 4 6 (-184920933208459) false = box27034_10_gram383_left := by decide +kernel

private def box27034_10_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram379_right 0 0 4 6 (-184920933208459) true).map Grid.toRows)
private def box27034_10_gram383_right : Option (Grid 12) := box27034_10_gram383_rightRows.map Grid.ofRows
private theorem box27034_10_gram383_right_eq : splitChild? row27034Orientation.signs box27034_10_gram379_right 0 0 4 6 (-184920933208459) true = box27034_10_gram383_right := by decide +kernel

private def box27034_10_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram383_left.bind (run row27034Orientation.signs 4 0xb364b460b4966394))).map Grid.toRows)
private def box27034_10_gram384_run0 : Option (Grid 12) := box27034_10_gram384_run0Rows.map Grid.ofRows
private theorem box27034_10_gram384_run0_eq : (box27034_10_gram383_left.bind (run row27034Orientation.signs 4 0xb364b460b4966394)) = box27034_10_gram384_run0 := by decide +kernel

private theorem box27034_10_gram384_run : box27034_10_gram383_left.bind (run row27034Orientation.signs 4 0xb364b460b4966394) = box27034_10_gram384_run0 :=
  box27034_10_gram384_run0_eq

def box27034_10_gram384 : Tree 12 := .close 4 0xb364b460b4966394
private theorem box27034_10_gram384_checked : box27034_10_gram384.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram383_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram384_run (by decide +kernel)

private def box27034_10_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram383_right.bind (run row27034Orientation.signs 3 0xb463b4606340))).map Grid.toRows)
private def box27034_10_gram385_run0 : Option (Grid 12) := box27034_10_gram385_run0Rows.map Grid.ofRows
private theorem box27034_10_gram385_run0_eq : (box27034_10_gram383_right.bind (run row27034Orientation.signs 3 0xb463b4606340)) = box27034_10_gram385_run0 := by decide +kernel

private theorem box27034_10_gram385_run : box27034_10_gram383_right.bind (run row27034Orientation.signs 3 0xb463b4606340) = box27034_10_gram385_run0 :=
  box27034_10_gram385_run0_eq

def box27034_10_gram385 : Tree 12 := .close 3 0xb463b4606340
private theorem box27034_10_gram385_checked : box27034_10_gram385.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram383_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram385_run (by decide +kernel)

def box27034_10_gram383 : Tree 12 := .split 0 0x0 4 6 (-184920933208459) box27034_10_gram384 box27034_10_gram385
private theorem box27034_10_gram383_checked : box27034_10_gram383.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram379_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram383_run box27034_10_gram383_left_eq box27034_10_gram383_right_eq box27034_10_gram384_checked box27034_10_gram385_checked

def box27034_10_gram379 : Tree 12 := .split 1 0xb310 0 6 (47336463770565) box27034_10_gram380 box27034_10_gram383
private theorem box27034_10_gram379_checked : box27034_10_gram379.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram371_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram379_run box27034_10_gram379_left_eq box27034_10_gram379_right_eq box27034_10_gram380_checked box27034_10_gram383_checked

def box27034_10_gram371 : Tree 12 := .split 2 0xb4966394 0 11 (137516423338274) box27034_10_gram372 box27034_10_gram379
private theorem box27034_10_gram371_checked : box27034_10_gram371.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram370_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram371_run box27034_10_gram371_left_eq box27034_10_gram371_right_eq box27034_10_gram372_checked box27034_10_gram379_checked

private theorem box27034_10_gram386_run : box27034_10_gram370_right.bind (run row27034Orientation.signs 0 0x0) = box27034_10_gram370_right :=
  run_from_zero row27034Orientation.signs 0 box27034_10_gram370_right

private def box27034_10_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram370_right 0 0 0 11 (137516423338274) false).map Grid.toRows)
private def box27034_10_gram386_left : Option (Grid 12) := box27034_10_gram386_leftRows.map Grid.ofRows
private theorem box27034_10_gram386_left_eq : splitChild? row27034Orientation.signs box27034_10_gram370_right 0 0 0 11 (137516423338274) false = box27034_10_gram386_left := by decide +kernel

private def box27034_10_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram370_right 0 0 0 11 (137516423338274) true).map Grid.toRows)
private def box27034_10_gram386_right : Option (Grid 12) := box27034_10_gram386_rightRows.map Grid.ofRows
private theorem box27034_10_gram386_right_eq : splitChild? row27034Orientation.signs box27034_10_gram370_right 0 0 0 11 (137516423338274) true = box27034_10_gram386_right := by decide +kernel

private def box27034_10_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram386_left.bind (run row27034Orientation.signs 4 0xb430b130b410b310))).map Grid.toRows)
private def box27034_10_gram387_run0 : Option (Grid 12) := box27034_10_gram387_run0Rows.map Grid.ofRows
private theorem box27034_10_gram387_run0_eq : (box27034_10_gram386_left.bind (run row27034Orientation.signs 4 0xb430b130b410b310)) = box27034_10_gram387_run0 := by decide +kernel

private theorem box27034_10_gram387_run : box27034_10_gram386_left.bind (run row27034Orientation.signs 4 0xb430b130b410b310) = box27034_10_gram387_run0 :=
  box27034_10_gram387_run0_eq

private def box27034_10_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram387_run0 0 0 0 6 (47336463770565) false).map Grid.toRows)
private def box27034_10_gram387_left : Option (Grid 12) := box27034_10_gram387_leftRows.map Grid.ofRows
private theorem box27034_10_gram387_left_eq : splitChild? row27034Orientation.signs box27034_10_gram387_run0 0 0 0 6 (47336463770565) false = box27034_10_gram387_left := by decide +kernel

private def box27034_10_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram387_run0 0 0 0 6 (47336463770565) true).map Grid.toRows)
private def box27034_10_gram387_right : Option (Grid 12) := box27034_10_gram387_rightRows.map Grid.ofRows
private theorem box27034_10_gram387_right_eq : splitChild? row27034Orientation.signs box27034_10_gram387_run0 0 0 0 6 (47336463770565) true = box27034_10_gram387_right := by decide +kernel

private def box27034_10_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram387_left.bind (run row27034Orientation.signs 6 0x6430631063b461b461b0b460))).map Grid.toRows)
private def box27034_10_gram388_run0 : Option (Grid 12) := box27034_10_gram388_run0Rows.map Grid.ofRows
private theorem box27034_10_gram388_run0_eq : (box27034_10_gram387_left.bind (run row27034Orientation.signs 6 0x6430631063b461b461b0b460)) = box27034_10_gram388_run0 := by decide +kernel

private theorem box27034_10_gram388_run : box27034_10_gram387_left.bind (run row27034Orientation.signs 6 0x6430631063b461b461b0b460) = box27034_10_gram388_run0 :=
  box27034_10_gram388_run0_eq

def box27034_10_gram388 : Tree 12 := .close 6 0x6430631063b461b461b0b460
private theorem box27034_10_gram388_checked : box27034_10_gram388.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram387_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram388_run (by decide +kernel)

private def box27034_10_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram387_right.bind (run row27034Orientation.signs 6 0x6340631063b461b461b0b460))).map Grid.toRows)
private def box27034_10_gram389_run0 : Option (Grid 12) := box27034_10_gram389_run0Rows.map Grid.ofRows
private theorem box27034_10_gram389_run0_eq : (box27034_10_gram387_right.bind (run row27034Orientation.signs 6 0x6340631063b461b461b0b460)) = box27034_10_gram389_run0 := by decide +kernel

private theorem box27034_10_gram389_run : box27034_10_gram387_right.bind (run row27034Orientation.signs 6 0x6340631063b461b461b0b460) = box27034_10_gram389_run0 :=
  box27034_10_gram389_run0_eq

def box27034_10_gram389 : Tree 12 := .close 6 0x6340631063b461b461b0b460
private theorem box27034_10_gram389_checked : box27034_10_gram389.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram387_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram389_run (by decide +kernel)

def box27034_10_gram387 : Tree 12 := .split 4 0xb430b130b410b310 0 6 (47336463770565) box27034_10_gram388 box27034_10_gram389
private theorem box27034_10_gram387_checked : box27034_10_gram387.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram386_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram387_run box27034_10_gram387_left_eq box27034_10_gram387_right_eq box27034_10_gram388_checked box27034_10_gram389_checked

private def box27034_10_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram386_right.bind (run row27034Orientation.signs 16 0x432132402140321042b6b462423121b0b140321042b621b0b460b260b430b130))).map Grid.toRows)
private def box27034_10_gram390_run0 : Option (Grid 12) := box27034_10_gram390_run0Rows.map Grid.ofRows
private theorem box27034_10_gram390_run0_eq : (box27034_10_gram386_right.bind (run row27034Orientation.signs 16 0x432132402140321042b6b462423121b0b140321042b621b0b460b260b430b130)) = box27034_10_gram390_run0 := by decide +kernel

private theorem box27034_10_gram390_run : box27034_10_gram386_right.bind (run row27034Orientation.signs 16 0x432132402140321042b6b462423121b0b140321042b621b0b460b260b430b130) = box27034_10_gram390_run0 :=
  box27034_10_gram390_run0_eq

def box27034_10_gram390 : Tree 12 := .close 16 0x432132402140321042b6b462423121b0b140321042b621b0b460b260b430b130
private theorem box27034_10_gram390_checked : box27034_10_gram390.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram386_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram390_run (by decide +kernel)

def box27034_10_gram386 : Tree 12 := .split 0 0x0 0 11 (137516423338274) box27034_10_gram387 box27034_10_gram390
private theorem box27034_10_gram386_checked : box27034_10_gram386.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram370_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram386_run box27034_10_gram386_left_eq box27034_10_gram386_right_eq box27034_10_gram387_checked box27034_10_gram390_checked

def box27034_10_gram370 : Tree 12 := .split 0 0x0 4 6 (-161990188302143) box27034_10_gram371 box27034_10_gram386
private theorem box27034_10_gram370_checked : box27034_10_gram370.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram369_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram370_run box27034_10_gram370_left_eq box27034_10_gram370_right_eq box27034_10_gram371_checked box27034_10_gram386_checked

private theorem box27034_10_gram391_run : box27034_10_gram369_right.bind (run row27034Orientation.signs 0 0x0) = box27034_10_gram369_right :=
  run_from_zero row27034Orientation.signs 0 box27034_10_gram369_right

private def box27034_10_gram391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram369_right 0 0 4 6 (-161990188302143) false).map Grid.toRows)
private def box27034_10_gram391_left : Option (Grid 12) := box27034_10_gram391_leftRows.map Grid.ofRows
private theorem box27034_10_gram391_left_eq : splitChild? row27034Orientation.signs box27034_10_gram369_right 0 0 4 6 (-161990188302143) false = box27034_10_gram391_left := by decide +kernel

private def box27034_10_gram391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram369_right 0 0 4 6 (-161990188302143) true).map Grid.toRows)
private def box27034_10_gram391_right : Option (Grid 12) := box27034_10_gram391_rightRows.map Grid.ofRows
private theorem box27034_10_gram391_right_eq : splitChild? row27034Orientation.signs box27034_10_gram369_right 0 0 4 6 (-161990188302143) true = box27034_10_gram391_right := by decide +kernel

private def box27034_10_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram391_left.bind (run row27034Orientation.signs 2 0xb4966394))).map Grid.toRows)
private def box27034_10_gram392_run0 : Option (Grid 12) := box27034_10_gram392_run0Rows.map Grid.ofRows
private theorem box27034_10_gram392_run0_eq : (box27034_10_gram391_left.bind (run row27034Orientation.signs 2 0xb4966394)) = box27034_10_gram392_run0 := by decide +kernel

private theorem box27034_10_gram392_run : box27034_10_gram391_left.bind (run row27034Orientation.signs 2 0xb4966394) = box27034_10_gram392_run0 :=
  box27034_10_gram392_run0_eq

private def box27034_10_gram392_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram392_run0 0 0 0 11 (137516423338274) false).map Grid.toRows)
private def box27034_10_gram392_left : Option (Grid 12) := box27034_10_gram392_leftRows.map Grid.ofRows
private theorem box27034_10_gram392_left_eq : splitChild? row27034Orientation.signs box27034_10_gram392_run0 0 0 0 11 (137516423338274) false = box27034_10_gram392_left := by decide +kernel

private def box27034_10_gram392_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram392_run0 0 0 0 11 (137516423338274) true).map Grid.toRows)
private def box27034_10_gram392_right : Option (Grid 12) := box27034_10_gram392_rightRows.map Grid.ofRows
private theorem box27034_10_gram392_right_eq : splitChild? row27034Orientation.signs box27034_10_gram392_run0 0 0 0 11 (137516423338274) true = box27034_10_gram392_right := by decide +kernel

private def box27034_10_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram392_left.bind (run row27034Orientation.signs 1 0xb310))).map Grid.toRows)
private def box27034_10_gram393_run0 : Option (Grid 12) := box27034_10_gram393_run0Rows.map Grid.ofRows
private theorem box27034_10_gram393_run0_eq : (box27034_10_gram392_left.bind (run row27034Orientation.signs 1 0xb310)) = box27034_10_gram393_run0 := by decide +kernel

private theorem box27034_10_gram393_run : box27034_10_gram392_left.bind (run row27034Orientation.signs 1 0xb310) = box27034_10_gram393_run0 :=
  box27034_10_gram393_run0_eq

private def box27034_10_gram393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram393_run0 0 0 0 6 (93197953583196) false).map Grid.toRows)
private def box27034_10_gram393_left : Option (Grid 12) := box27034_10_gram393_leftRows.map Grid.ofRows
private theorem box27034_10_gram393_left_eq : splitChild? row27034Orientation.signs box27034_10_gram393_run0 0 0 0 6 (93197953583196) false = box27034_10_gram393_left := by decide +kernel

private def box27034_10_gram393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram393_run0 0 0 0 6 (93197953583196) true).map Grid.toRows)
private def box27034_10_gram393_right : Option (Grid 12) := box27034_10_gram393_rightRows.map Grid.ofRows
private theorem box27034_10_gram393_right_eq : splitChild? row27034Orientation.signs box27034_10_gram393_run0 0 0 0 6 (93197953583196) true = box27034_10_gram393_right := by decide +kernel

private theorem box27034_10_gram394_run : box27034_10_gram393_left.bind (run row27034Orientation.signs 0 0x0) = box27034_10_gram393_left :=
  run_from_zero row27034Orientation.signs 0 box27034_10_gram393_left

private def box27034_10_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram393_left 0 0 4 6 (-184920933208459) false).map Grid.toRows)
private def box27034_10_gram394_left : Option (Grid 12) := box27034_10_gram394_leftRows.map Grid.ofRows
private theorem box27034_10_gram394_left_eq : splitChild? row27034Orientation.signs box27034_10_gram393_left 0 0 4 6 (-184920933208459) false = box27034_10_gram394_left := by decide +kernel

private def box27034_10_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram393_left 0 0 4 6 (-184920933208459) true).map Grid.toRows)
private def box27034_10_gram394_right : Option (Grid 12) := box27034_10_gram394_rightRows.map Grid.ofRows
private theorem box27034_10_gram394_right_eq : splitChild? row27034Orientation.signs box27034_10_gram393_left 0 0 4 6 (-184920933208459) true = box27034_10_gram394_right := by decide +kernel

private def box27034_10_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram394_left.bind (run row27034Orientation.signs 9 0x60949064904390b69364b963634063949364))).map Grid.toRows)
private def box27034_10_gram395_run0 : Option (Grid 12) := box27034_10_gram395_run0Rows.map Grid.ofRows
private theorem box27034_10_gram395_run0_eq : (box27034_10_gram394_left.bind (run row27034Orientation.signs 9 0x60949064904390b69364b963634063949364)) = box27034_10_gram395_run0 := by decide +kernel

private theorem box27034_10_gram395_run : box27034_10_gram394_left.bind (run row27034Orientation.signs 9 0x60949064904390b69364b963634063949364) = box27034_10_gram395_run0 :=
  box27034_10_gram395_run0_eq

def box27034_10_gram395 : Tree 12 := .close 9 0x60949064904390b69364b963634063949364
private theorem box27034_10_gram395_checked : box27034_10_gram395.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram394_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram395_run (by decide +kernel)

private def box27034_10_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram394_right.bind (run row27034Orientation.signs 3 0xb463b4606340))).map Grid.toRows)
private def box27034_10_gram396_run0 : Option (Grid 12) := box27034_10_gram396_run0Rows.map Grid.ofRows
private theorem box27034_10_gram396_run0_eq : (box27034_10_gram394_right.bind (run row27034Orientation.signs 3 0xb463b4606340)) = box27034_10_gram396_run0 := by decide +kernel

private theorem box27034_10_gram396_run : box27034_10_gram394_right.bind (run row27034Orientation.signs 3 0xb463b4606340) = box27034_10_gram396_run0 :=
  box27034_10_gram396_run0_eq

def box27034_10_gram396 : Tree 12 := .close 3 0xb463b4606340
private theorem box27034_10_gram396_checked : box27034_10_gram396.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram394_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram396_run (by decide +kernel)

def box27034_10_gram394 : Tree 12 := .split 0 0x0 4 6 (-184920933208459) box27034_10_gram395 box27034_10_gram396
private theorem box27034_10_gram394_checked : box27034_10_gram394.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram393_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram394_run box27034_10_gram394_left_eq box27034_10_gram394_right_eq box27034_10_gram395_checked box27034_10_gram396_checked

private def box27034_10_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram393_right.bind (run row27034Orientation.signs 3 0xb310b120b260))).map Grid.toRows)
private def box27034_10_gram397_run0 : Option (Grid 12) := box27034_10_gram397_run0Rows.map Grid.ofRows
private theorem box27034_10_gram397_run0_eq : (box27034_10_gram393_right.bind (run row27034Orientation.signs 3 0xb310b120b260)) = box27034_10_gram397_run0 := by decide +kernel

private theorem box27034_10_gram397_run : box27034_10_gram393_right.bind (run row27034Orientation.signs 3 0xb310b120b260) = box27034_10_gram397_run0 :=
  box27034_10_gram397_run0_eq

private def box27034_10_gram397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram397_run0 0 0 4 6 (-184920933208459) false).map Grid.toRows)
private def box27034_10_gram397_left : Option (Grid 12) := box27034_10_gram397_leftRows.map Grid.ofRows
private theorem box27034_10_gram397_left_eq : splitChild? row27034Orientation.signs box27034_10_gram397_run0 0 0 4 6 (-184920933208459) false = box27034_10_gram397_left := by decide +kernel

private def box27034_10_gram397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram397_run0 0 0 4 6 (-184920933208459) true).map Grid.toRows)
private def box27034_10_gram397_right : Option (Grid 12) := box27034_10_gram397_rightRows.map Grid.ofRows
private theorem box27034_10_gram397_right_eq : splitChild? row27034Orientation.signs box27034_10_gram397_run0 0 0 4 6 (-184920933208459) true = box27034_10_gram397_right := by decide +kernel

private def box27034_10_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram397_left.bind (run row27034Orientation.signs 18 0x906490629231903191b0b96390639143321090b69364b96321b0b140b496639493646340))).map Grid.toRows)
private def box27034_10_gram398_run0 : Option (Grid 12) := box27034_10_gram398_run0Rows.map Grid.ofRows
private theorem box27034_10_gram398_run0_eq : (box27034_10_gram397_left.bind (run row27034Orientation.signs 18 0x906490629231903191b0b96390639143321090b69364b96321b0b140b496639493646340)) = box27034_10_gram398_run0 := by decide +kernel

private theorem box27034_10_gram398_run : box27034_10_gram397_left.bind (run row27034Orientation.signs 18 0x906490629231903191b0b96390639143321090b69364b96321b0b140b496639493646340) = box27034_10_gram398_run0 :=
  box27034_10_gram398_run0_eq

def box27034_10_gram398 : Tree 12 := .close 18 0x906490629231903191b0b96390639143321090b69364b96321b0b140b496639493646340
private theorem box27034_10_gram398_checked : box27034_10_gram398.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram397_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram398_run (by decide +kernel)

private def box27034_10_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram397_right.bind (run row27034Orientation.signs 10 0x9064906364b0b46090b6b9649364b064b4636340))).map Grid.toRows)
private def box27034_10_gram399_run0 : Option (Grid 12) := box27034_10_gram399_run0Rows.map Grid.ofRows
private theorem box27034_10_gram399_run0_eq : (box27034_10_gram397_right.bind (run row27034Orientation.signs 10 0x9064906364b0b46090b6b9649364b064b4636340)) = box27034_10_gram399_run0 := by decide +kernel

private theorem box27034_10_gram399_run : box27034_10_gram397_right.bind (run row27034Orientation.signs 10 0x9064906364b0b46090b6b9649364b064b4636340) = box27034_10_gram399_run0 :=
  box27034_10_gram399_run0_eq

def box27034_10_gram399 : Tree 12 := .close 10 0x9064906364b0b46090b6b9649364b064b4636340
private theorem box27034_10_gram399_checked : box27034_10_gram399.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram397_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram399_run (by decide +kernel)

def box27034_10_gram397 : Tree 12 := .split 3 0xb310b120b260 4 6 (-184920933208459) box27034_10_gram398 box27034_10_gram399
private theorem box27034_10_gram397_checked : box27034_10_gram397.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram393_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram397_run box27034_10_gram397_left_eq box27034_10_gram397_right_eq box27034_10_gram398_checked box27034_10_gram399_checked

def box27034_10_gram393 : Tree 12 := .split 1 0xb310 0 6 (93197953583196) box27034_10_gram394 box27034_10_gram397
private theorem box27034_10_gram393_checked : box27034_10_gram393.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram392_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram393_run box27034_10_gram393_left_eq box27034_10_gram393_right_eq box27034_10_gram394_checked box27034_10_gram397_checked

private def box27034_10_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram392_right.bind (run row27034Orientation.signs 1 0xb130))).map Grid.toRows)
private def box27034_10_gram400_run0 : Option (Grid 12) := box27034_10_gram400_run0Rows.map Grid.ofRows
private theorem box27034_10_gram400_run0_eq : (box27034_10_gram392_right.bind (run row27034Orientation.signs 1 0xb130)) = box27034_10_gram400_run0 := by decide +kernel

private theorem box27034_10_gram400_run : box27034_10_gram392_right.bind (run row27034Orientation.signs 1 0xb130) = box27034_10_gram400_run0 :=
  box27034_10_gram400_run0_eq

private def box27034_10_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram400_run0 0 0 0 6 (93197953583196) false).map Grid.toRows)
private def box27034_10_gram400_left : Option (Grid 12) := box27034_10_gram400_leftRows.map Grid.ofRows
private theorem box27034_10_gram400_left_eq : splitChild? row27034Orientation.signs box27034_10_gram400_run0 0 0 0 6 (93197953583196) false = box27034_10_gram400_left := by decide +kernel

private def box27034_10_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram400_run0 0 0 0 6 (93197953583196) true).map Grid.toRows)
private def box27034_10_gram400_right : Option (Grid 12) := box27034_10_gram400_rightRows.map Grid.ofRows
private theorem box27034_10_gram400_right_eq : splitChild? row27034Orientation.signs box27034_10_gram400_run0 0 0 0 6 (93197953583196) true = box27034_10_gram400_right := by decide +kernel

private def box27034_10_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram400_left.bind (run row27034Orientation.signs 1 0xb310))).map Grid.toRows)
private def box27034_10_gram401_run0 : Option (Grid 12) := box27034_10_gram401_run0Rows.map Grid.ofRows
private theorem box27034_10_gram401_run0_eq : (box27034_10_gram400_left.bind (run row27034Orientation.signs 1 0xb310)) = box27034_10_gram401_run0 := by decide +kernel

private theorem box27034_10_gram401_run : box27034_10_gram400_left.bind (run row27034Orientation.signs 1 0xb310) = box27034_10_gram401_run0 :=
  box27034_10_gram401_run0_eq

private def box27034_10_gram401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram401_run0 0 0 4 6 (-184920933208459) false).map Grid.toRows)
private def box27034_10_gram401_left : Option (Grid 12) := box27034_10_gram401_leftRows.map Grid.ofRows
private theorem box27034_10_gram401_left_eq : splitChild? row27034Orientation.signs box27034_10_gram401_run0 0 0 4 6 (-184920933208459) false = box27034_10_gram401_left := by decide +kernel

private def box27034_10_gram401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram401_run0 0 0 4 6 (-184920933208459) true).map Grid.toRows)
private def box27034_10_gram401_right : Option (Grid 12) := box27034_10_gram401_rightRows.map Grid.ofRows
private theorem box27034_10_gram401_right_eq : splitChild? row27034Orientation.signs box27034_10_gram401_run0 0 0 4 6 (-184920933208459) true = box27034_10_gram401_right := by decide +kernel

private def box27034_10_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram401_left.bind (run row27034Orientation.signs 4 0xb364b460b4966394))).map Grid.toRows)
private def box27034_10_gram402_run0 : Option (Grid 12) := box27034_10_gram402_run0Rows.map Grid.ofRows
private theorem box27034_10_gram402_run0_eq : (box27034_10_gram401_left.bind (run row27034Orientation.signs 4 0xb364b460b4966394)) = box27034_10_gram402_run0 := by decide +kernel

private theorem box27034_10_gram402_run : box27034_10_gram401_left.bind (run row27034Orientation.signs 4 0xb364b460b4966394) = box27034_10_gram402_run0 :=
  box27034_10_gram402_run0_eq

def box27034_10_gram402 : Tree 12 := .close 4 0xb364b460b4966394
private theorem box27034_10_gram402_checked : box27034_10_gram402.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram401_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram402_run (by decide +kernel)

private def box27034_10_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram401_right.bind (run row27034Orientation.signs 3 0xb463b4606340))).map Grid.toRows)
private def box27034_10_gram403_run0 : Option (Grid 12) := box27034_10_gram403_run0Rows.map Grid.ofRows
private theorem box27034_10_gram403_run0_eq : (box27034_10_gram401_right.bind (run row27034Orientation.signs 3 0xb463b4606340)) = box27034_10_gram403_run0 := by decide +kernel

private theorem box27034_10_gram403_run : box27034_10_gram401_right.bind (run row27034Orientation.signs 3 0xb463b4606340) = box27034_10_gram403_run0 :=
  box27034_10_gram403_run0_eq

def box27034_10_gram403 : Tree 12 := .close 3 0xb463b4606340
private theorem box27034_10_gram403_checked : box27034_10_gram403.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram401_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram403_run (by decide +kernel)

def box27034_10_gram401 : Tree 12 := .split 1 0xb310 4 6 (-184920933208459) box27034_10_gram402 box27034_10_gram403
private theorem box27034_10_gram401_checked : box27034_10_gram401.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram400_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram401_run box27034_10_gram401_left_eq box27034_10_gram401_right_eq box27034_10_gram402_checked box27034_10_gram403_checked

private def box27034_10_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram400_right.bind (run row27034Orientation.signs 5 0xb310321021b0b120b260))).map Grid.toRows)
private def box27034_10_gram404_run0 : Option (Grid 12) := box27034_10_gram404_run0Rows.map Grid.ofRows
private theorem box27034_10_gram404_run0_eq : (box27034_10_gram400_right.bind (run row27034Orientation.signs 5 0xb310321021b0b120b260)) = box27034_10_gram404_run0 := by decide +kernel

private theorem box27034_10_gram404_run : box27034_10_gram400_right.bind (run row27034Orientation.signs 5 0xb310321021b0b120b260) = box27034_10_gram404_run0 :=
  box27034_10_gram404_run0_eq

private def box27034_10_gram404_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram404_run0 0 0 4 6 (-184920933208459) false).map Grid.toRows)
private def box27034_10_gram404_left : Option (Grid 12) := box27034_10_gram404_leftRows.map Grid.ofRows
private theorem box27034_10_gram404_left_eq : splitChild? row27034Orientation.signs box27034_10_gram404_run0 0 0 4 6 (-184920933208459) false = box27034_10_gram404_left := by decide +kernel

private def box27034_10_gram404_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram404_run0 0 0 4 6 (-184920933208459) true).map Grid.toRows)
private def box27034_10_gram404_right : Option (Grid 12) := box27034_10_gram404_rightRows.map Grid.ofRows
private theorem box27034_10_gram404_right_eq : splitChild? row27034Orientation.signs box27034_10_gram404_run0 0 0 4 6 (-184920933208459) true = box27034_10_gram404_right := by decide +kernel

private def box27034_10_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram404_left.bind (run row27034Orientation.signs 16 0x32403210429692b33241423121404296936492b3b96342314296639493646340))).map Grid.toRows)
private def box27034_10_gram405_run0 : Option (Grid 12) := box27034_10_gram405_run0Rows.map Grid.ofRows
private theorem box27034_10_gram405_run0_eq : (box27034_10_gram404_left.bind (run row27034Orientation.signs 16 0x32403210429692b33241423121404296936492b3b96342314296639493646340)) = box27034_10_gram405_run0 := by decide +kernel

private theorem box27034_10_gram405_run : box27034_10_gram404_left.bind (run row27034Orientation.signs 16 0x32403210429692b33241423121404296936492b3b96342314296639493646340) = box27034_10_gram405_run0 :=
  box27034_10_gram405_run0_eq

def box27034_10_gram405 : Tree 12 := .close 16 0x32403210429692b33241423121404296936492b3b96342314296639493646340
private theorem box27034_10_gram405_checked : box27034_10_gram405.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram404_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram405_run (by decide +kernel)

private def box27034_10_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram404_right.bind (run row27034Orientation.signs 7 0x9064906390b6b9649364b4636340))).map Grid.toRows)
private def box27034_10_gram406_run0 : Option (Grid 12) := box27034_10_gram406_run0Rows.map Grid.ofRows
private theorem box27034_10_gram406_run0_eq : (box27034_10_gram404_right.bind (run row27034Orientation.signs 7 0x9064906390b6b9649364b4636340)) = box27034_10_gram406_run0 := by decide +kernel

private theorem box27034_10_gram406_run : box27034_10_gram404_right.bind (run row27034Orientation.signs 7 0x9064906390b6b9649364b4636340) = box27034_10_gram406_run0 :=
  box27034_10_gram406_run0_eq

def box27034_10_gram406 : Tree 12 := .close 7 0x9064906390b6b9649364b4636340
private theorem box27034_10_gram406_checked : box27034_10_gram406.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram404_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram406_run (by decide +kernel)

def box27034_10_gram404 : Tree 12 := .split 5 0xb310321021b0b120b260 4 6 (-184920933208459) box27034_10_gram405 box27034_10_gram406
private theorem box27034_10_gram404_checked : box27034_10_gram404.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram400_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram404_run box27034_10_gram404_left_eq box27034_10_gram404_right_eq box27034_10_gram405_checked box27034_10_gram406_checked

def box27034_10_gram400 : Tree 12 := .split 1 0xb130 0 6 (93197953583196) box27034_10_gram401 box27034_10_gram404
private theorem box27034_10_gram400_checked : box27034_10_gram400.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram392_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram400_run box27034_10_gram400_left_eq box27034_10_gram400_right_eq box27034_10_gram401_checked box27034_10_gram404_checked

def box27034_10_gram392 : Tree 12 := .split 2 0xb4966394 0 11 (137516423338274) box27034_10_gram393 box27034_10_gram400
private theorem box27034_10_gram392_checked : box27034_10_gram392.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram391_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram392_run box27034_10_gram392_left_eq box27034_10_gram392_right_eq box27034_10_gram393_checked box27034_10_gram400_checked

private theorem box27034_10_gram407_run : box27034_10_gram391_right.bind (run row27034Orientation.signs 0 0x0) = box27034_10_gram391_right :=
  run_from_zero row27034Orientation.signs 0 box27034_10_gram391_right

private def box27034_10_gram407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram391_right 0 0 0 11 (137516423338274) false).map Grid.toRows)
private def box27034_10_gram407_left : Option (Grid 12) := box27034_10_gram407_leftRows.map Grid.ofRows
private theorem box27034_10_gram407_left_eq : splitChild? row27034Orientation.signs box27034_10_gram391_right 0 0 0 11 (137516423338274) false = box27034_10_gram407_left := by decide +kernel

private def box27034_10_gram407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram391_right 0 0 0 11 (137516423338274) true).map Grid.toRows)
private def box27034_10_gram407_right : Option (Grid 12) := box27034_10_gram407_rightRows.map Grid.ofRows
private theorem box27034_10_gram407_right_eq : splitChild? row27034Orientation.signs box27034_10_gram391_right 0 0 0 11 (137516423338274) true = box27034_10_gram407_right := by decide +kernel

private def box27034_10_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram407_left.bind (run row27034Orientation.signs 6 0x4210321021b0b260b430b130))).map Grid.toRows)
private def box27034_10_gram408_run0 : Option (Grid 12) := box27034_10_gram408_run0Rows.map Grid.ofRows
private theorem box27034_10_gram408_run0_eq : (box27034_10_gram407_left.bind (run row27034Orientation.signs 6 0x4210321021b0b260b430b130)) = box27034_10_gram408_run0 := by decide +kernel

private theorem box27034_10_gram408_run : box27034_10_gram407_left.bind (run row27034Orientation.signs 6 0x4210321021b0b260b430b130) = box27034_10_gram408_run0 :=
  box27034_10_gram408_run0_eq

private def box27034_10_gram408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram408_run0 0 0 0 6 (93197953583196) false).map Grid.toRows)
private def box27034_10_gram408_left : Option (Grid 12) := box27034_10_gram408_leftRows.map Grid.ofRows
private theorem box27034_10_gram408_left_eq : splitChild? row27034Orientation.signs box27034_10_gram408_run0 0 0 0 6 (93197953583196) false = box27034_10_gram408_left := by decide +kernel

private def box27034_10_gram408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram408_run0 0 0 0 6 (93197953583196) true).map Grid.toRows)
private def box27034_10_gram408_right : Option (Grid 12) := box27034_10_gram408_rightRows.map Grid.ofRows
private theorem box27034_10_gram408_right_eq : splitChild? row27034Orientation.signs box27034_10_gram408_run0 0 0 0 6 (93197953583196) true = box27034_10_gram408_right := by decide +kernel

private def box27034_10_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram408_left.bind (run row27034Orientation.signs 9 0xb054b462b4604260b42042b6423121b0b260))).map Grid.toRows)
private def box27034_10_gram409_run0 : Option (Grid 12) := box27034_10_gram409_run0Rows.map Grid.ofRows
private theorem box27034_10_gram409_run0_eq : (box27034_10_gram408_left.bind (run row27034Orientation.signs 9 0xb054b462b4604260b42042b6423121b0b260)) = box27034_10_gram409_run0 := by decide +kernel

private theorem box27034_10_gram409_run : box27034_10_gram408_left.bind (run row27034Orientation.signs 9 0xb054b462b4604260b42042b6423121b0b260) = box27034_10_gram409_run0 :=
  box27034_10_gram409_run0_eq

def box27034_10_gram409 : Tree 12 := .close 9 0xb054b462b4604260b42042b6423121b0b260
private theorem box27034_10_gram409_checked : box27034_10_gram409.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram408_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram409_run (by decide +kernel)

private def box27034_10_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram408_right.bind (run row27034Orientation.signs 4 0xb410b310b120b260))).map Grid.toRows)
private def box27034_10_gram410_run0 : Option (Grid 12) := box27034_10_gram410_run0Rows.map Grid.ofRows
private theorem box27034_10_gram410_run0_eq : (box27034_10_gram408_right.bind (run row27034Orientation.signs 4 0xb410b310b120b260)) = box27034_10_gram410_run0 := by decide +kernel

private theorem box27034_10_gram410_run : box27034_10_gram408_right.bind (run row27034Orientation.signs 4 0xb410b310b120b260) = box27034_10_gram410_run0 :=
  box27034_10_gram410_run0_eq

private def box27034_10_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram410_run0 0 0 4 6 (-139059443395828) false).map Grid.toRows)
private def box27034_10_gram410_left : Option (Grid 12) := box27034_10_gram410_leftRows.map Grid.ofRows
private theorem box27034_10_gram410_left_eq : splitChild? row27034Orientation.signs box27034_10_gram410_run0 0 0 4 6 (-139059443395828) false = box27034_10_gram410_left := by decide +kernel

private def box27034_10_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram410_run0 0 0 4 6 (-139059443395828) true).map Grid.toRows)
private def box27034_10_gram410_right : Option (Grid 12) := box27034_10_gram410_rightRows.map Grid.ofRows
private theorem box27034_10_gram410_right_eq : splitChild? row27034Orientation.signs box27034_10_gram410_run0 0 0 4 6 (-139059443395828) true = box27034_10_gram410_right := by decide +kernel

private def box27034_10_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram410_left.bind (run row27034Orientation.signs 5 0xb064b4636340b4966394))).map Grid.toRows)
private def box27034_10_gram411_run0 : Option (Grid 12) := box27034_10_gram411_run0Rows.map Grid.ofRows
private theorem box27034_10_gram411_run0_eq : (box27034_10_gram410_left.bind (run row27034Orientation.signs 5 0xb064b4636340b4966394)) = box27034_10_gram411_run0 := by decide +kernel

private theorem box27034_10_gram411_run : box27034_10_gram410_left.bind (run row27034Orientation.signs 5 0xb064b4636340b4966394) = box27034_10_gram411_run0 :=
  box27034_10_gram411_run0_eq

def box27034_10_gram411 : Tree 12 := .close 5 0xb064b4636340b4966394
private theorem box27034_10_gram411_checked : box27034_10_gram411.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram410_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram411_run (by decide +kernel)

private def box27034_10_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram410_right.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_10_gram412_run0 : Option (Grid 12) := box27034_10_gram412_run0Rows.map Grid.ofRows
private theorem box27034_10_gram412_run0_eq : (box27034_10_gram410_right.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_10_gram412_run0 := by decide +kernel

private theorem box27034_10_gram412_run : box27034_10_gram410_right.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_10_gram412_run0 :=
  box27034_10_gram412_run0_eq

def box27034_10_gram412 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_10_gram412_checked : box27034_10_gram412.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram410_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram412_run (by decide +kernel)

def box27034_10_gram410 : Tree 12 := .split 4 0xb410b310b120b260 4 6 (-139059443395828) box27034_10_gram411 box27034_10_gram412
private theorem box27034_10_gram410_checked : box27034_10_gram410.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram408_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram410_run box27034_10_gram410_left_eq box27034_10_gram410_right_eq box27034_10_gram411_checked box27034_10_gram412_checked

def box27034_10_gram408 : Tree 12 := .split 6 0x4210321021b0b260b430b130 0 6 (93197953583196) box27034_10_gram409 box27034_10_gram410
private theorem box27034_10_gram408_checked : box27034_10_gram408.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram407_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram408_run box27034_10_gram408_left_eq box27034_10_gram408_right_eq box27034_10_gram409_checked box27034_10_gram410_checked

private def box27034_10_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram407_right.bind (run row27034Orientation.signs 16 0x426064206042423121b0b2104210321042b6b14321b0b460b260b430b130b310))).map Grid.toRows)
private def box27034_10_gram413_run0 : Option (Grid 12) := box27034_10_gram413_run0Rows.map Grid.ofRows
private theorem box27034_10_gram413_run0_eq : (box27034_10_gram407_right.bind (run row27034Orientation.signs 16 0x426064206042423121b0b2104210321042b6b14321b0b460b260b430b130b310)) = box27034_10_gram413_run0 := by decide +kernel

private theorem box27034_10_gram413_run : box27034_10_gram407_right.bind (run row27034Orientation.signs 16 0x426064206042423121b0b2104210321042b6b14321b0b460b260b430b130b310) = box27034_10_gram413_run0 :=
  box27034_10_gram413_run0_eq

def box27034_10_gram413 : Tree 12 := .close 16 0x426064206042423121b0b2104210321042b6b14321b0b460b260b430b130b310
private theorem box27034_10_gram413_checked : box27034_10_gram413.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram407_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram413_run (by decide +kernel)

def box27034_10_gram407 : Tree 12 := .split 0 0x0 0 11 (137516423338274) box27034_10_gram408 box27034_10_gram413
private theorem box27034_10_gram407_checked : box27034_10_gram407.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram391_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram407_run box27034_10_gram407_left_eq box27034_10_gram407_right_eq box27034_10_gram408_checked box27034_10_gram413_checked

def box27034_10_gram391 : Tree 12 := .split 0 0x0 4 6 (-161990188302143) box27034_10_gram392 box27034_10_gram407
private theorem box27034_10_gram391_checked : box27034_10_gram391.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram369_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram391_run box27034_10_gram391_left_eq box27034_10_gram391_right_eq box27034_10_gram392_checked box27034_10_gram407_checked

def box27034_10_gram369 : Tree 12 := .split 0 0x0 0 6 (70267208676881) box27034_10_gram370 box27034_10_gram391
private theorem box27034_10_gram369_checked : box27034_10_gram369.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram368_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram369_run box27034_10_gram369_left_eq box27034_10_gram369_right_eq box27034_10_gram370_checked box27034_10_gram391_checked

private def box27034_10_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram368_right.bind (run row27034Orientation.signs 7 0x5410b21054b350b3b143b430b310))).map Grid.toRows)
private def box27034_10_gram414_run0 : Option (Grid 12) := box27034_10_gram414_run0Rows.map Grid.ofRows
private theorem box27034_10_gram414_run0_eq : (box27034_10_gram368_right.bind (run row27034Orientation.signs 7 0x5410b21054b350b3b143b430b310)) = box27034_10_gram414_run0 := by decide +kernel

private theorem box27034_10_gram414_run : box27034_10_gram368_right.bind (run row27034Orientation.signs 7 0x5410b21054b350b3b143b430b310) = box27034_10_gram414_run0 :=
  box27034_10_gram414_run0_eq

private def box27034_10_gram414_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram414_run0 0 0 0 6 (70267208676881) false).map Grid.toRows)
private def box27034_10_gram414_left : Option (Grid 12) := box27034_10_gram414_leftRows.map Grid.ofRows
private theorem box27034_10_gram414_left_eq : splitChild? row27034Orientation.signs box27034_10_gram414_run0 0 0 0 6 (70267208676881) false = box27034_10_gram414_left := by decide +kernel

private def box27034_10_gram414_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram414_run0 0 0 0 6 (70267208676881) true).map Grid.toRows)
private def box27034_10_gram414_right : Option (Grid 12) := box27034_10_gram414_rightRows.map Grid.ofRows
private theorem box27034_10_gram414_right_eq : splitChild? row27034Orientation.signs box27034_10_gram414_run0 0 0 0 6 (70267208676881) true = box27034_10_gram414_right := by decide +kernel

private theorem box27034_10_gram415_run : box27034_10_gram414_left.bind (run row27034Orientation.signs 0 0x0) = box27034_10_gram414_left :=
  run_from_zero row27034Orientation.signs 0 box27034_10_gram414_left

private def box27034_10_gram415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram414_left 0 0 4 6 (-161990188302143) false).map Grid.toRows)
private def box27034_10_gram415_left : Option (Grid 12) := box27034_10_gram415_leftRows.map Grid.ofRows
private theorem box27034_10_gram415_left_eq : splitChild? row27034Orientation.signs box27034_10_gram414_left 0 0 4 6 (-161990188302143) false = box27034_10_gram415_left := by decide +kernel

private def box27034_10_gram415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram414_left 0 0 4 6 (-161990188302143) true).map Grid.toRows)
private def box27034_10_gram415_right : Option (Grid 12) := box27034_10_gram415_rightRows.map Grid.ofRows
private theorem box27034_10_gram415_right_eq : splitChild? row27034Orientation.signs box27034_10_gram414_left 0 0 4 6 (-161990188302143) true = box27034_10_gram415_right := by decide +kernel

private def box27034_10_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram415_left.bind (run row27034Orientation.signs 1 0x6394))).map Grid.toRows)
private def box27034_10_gram416_run0 : Option (Grid 12) := box27034_10_gram416_run0Rows.map Grid.ofRows
private theorem box27034_10_gram416_run0_eq : (box27034_10_gram415_left.bind (run row27034Orientation.signs 1 0x6394)) = box27034_10_gram416_run0 := by decide +kernel

private theorem box27034_10_gram416_run : box27034_10_gram415_left.bind (run row27034Orientation.signs 1 0x6394) = box27034_10_gram416_run0 :=
  box27034_10_gram416_run0_eq

private def box27034_10_gram416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram416_run0 0 0 0 11 (184406593189274) false).map Grid.toRows)
private def box27034_10_gram416_left : Option (Grid 12) := box27034_10_gram416_leftRows.map Grid.ofRows
private theorem box27034_10_gram416_left_eq : splitChild? row27034Orientation.signs box27034_10_gram416_run0 0 0 0 11 (184406593189274) false = box27034_10_gram416_left := by decide +kernel

private def box27034_10_gram416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram416_run0 0 0 0 11 (184406593189274) true).map Grid.toRows)
private def box27034_10_gram416_right : Option (Grid 12) := box27034_10_gram416_rightRows.map Grid.ofRows
private theorem box27034_10_gram416_right_eq : splitChild? row27034Orientation.signs box27034_10_gram416_run0 0 0 0 11 (184406593189274) true = box27034_10_gram416_right := by decide +kernel

private def box27034_10_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram416_left.bind (run row27034Orientation.signs 6 0x936486b0b18063b480b3b310))).map Grid.toRows)
private def box27034_10_gram417_run0 : Option (Grid 12) := box27034_10_gram417_run0Rows.map Grid.ofRows
private theorem box27034_10_gram417_run0_eq : (box27034_10_gram416_left.bind (run row27034Orientation.signs 6 0x936486b0b18063b480b3b310)) = box27034_10_gram417_run0 := by decide +kernel

private theorem box27034_10_gram417_run : box27034_10_gram416_left.bind (run row27034Orientation.signs 6 0x936486b0b18063b480b3b310) = box27034_10_gram417_run0 :=
  box27034_10_gram417_run0_eq

private def box27034_10_gram417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram417_run0 0 0 0 6 (47336463770565) false).map Grid.toRows)
private def box27034_10_gram417_left : Option (Grid 12) := box27034_10_gram417_leftRows.map Grid.ofRows
private theorem box27034_10_gram417_left_eq : splitChild? row27034Orientation.signs box27034_10_gram417_run0 0 0 0 6 (47336463770565) false = box27034_10_gram417_left := by decide +kernel

private def box27034_10_gram417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram417_run0 0 0 0 6 (47336463770565) true).map Grid.toRows)
private def box27034_10_gram417_right : Option (Grid 12) := box27034_10_gram417_rightRows.map Grid.ofRows
private theorem box27034_10_gram417_right_eq : splitChild? row27034Orientation.signs box27034_10_gram417_run0 0 0 0 6 (47336463770565) true = box27034_10_gram417_right := by decide +kernel

private def box27034_10_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram417_left.bind (run row27034Orientation.signs 10 0x64808460864084b680b660b586b065b0b4606540))).map Grid.toRows)
private def box27034_10_gram418_run0 : Option (Grid 12) := box27034_10_gram418_run0Rows.map Grid.ofRows
private theorem box27034_10_gram418_run0_eq : (box27034_10_gram417_left.bind (run row27034Orientation.signs 10 0x64808460864084b680b660b586b065b0b4606540)) = box27034_10_gram418_run0 := by decide +kernel

private theorem box27034_10_gram418_run : box27034_10_gram417_left.bind (run row27034Orientation.signs 10 0x64808460864084b680b660b586b065b0b4606540) = box27034_10_gram418_run0 :=
  box27034_10_gram418_run0_eq

def box27034_10_gram418 : Tree 12 := .close 10 0x64808460864084b680b660b586b065b0b4606540
private theorem box27034_10_gram418_checked : box27034_10_gram418.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram417_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram418_run (by decide +kernel)

private def box27034_10_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram417_right.bind (run row27034Orientation.signs 15 0x3194918221b0b14098b693b692b682b663b4b964b453b943b460b260b310))).map Grid.toRows)
private def box27034_10_gram419_run0 : Option (Grid 12) := box27034_10_gram419_run0Rows.map Grid.ofRows
private theorem box27034_10_gram419_run0_eq : (box27034_10_gram417_right.bind (run row27034Orientation.signs 15 0x3194918221b0b14098b693b692b682b663b4b964b453b943b460b260b310)) = box27034_10_gram419_run0 := by decide +kernel

private theorem box27034_10_gram419_run : box27034_10_gram417_right.bind (run row27034Orientation.signs 15 0x3194918221b0b14098b693b692b682b663b4b964b453b943b460b260b310) = box27034_10_gram419_run0 :=
  box27034_10_gram419_run0_eq

def box27034_10_gram419 : Tree 12 := .close 15 0x3194918221b0b14098b693b692b682b663b4b964b453b943b460b260b310
private theorem box27034_10_gram419_checked : box27034_10_gram419.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram417_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram419_run (by decide +kernel)

def box27034_10_gram417 : Tree 12 := .split 6 0x936486b0b18063b480b3b310 0 6 (47336463770565) box27034_10_gram418 box27034_10_gram419
private theorem box27034_10_gram417_checked : box27034_10_gram417.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram416_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram417_run box27034_10_gram417_left_eq box27034_10_gram417_right_eq box27034_10_gram418_checked box27034_10_gram419_checked

private def box27034_10_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram416_right.bind (run row27034Orientation.signs 1 0xb130))).map Grid.toRows)
private def box27034_10_gram420_run0 : Option (Grid 12) := box27034_10_gram420_run0Rows.map Grid.ofRows
private theorem box27034_10_gram420_run0_eq : (box27034_10_gram416_right.bind (run row27034Orientation.signs 1 0xb130)) = box27034_10_gram420_run0 := by decide +kernel

private theorem box27034_10_gram420_run : box27034_10_gram416_right.bind (run row27034Orientation.signs 1 0xb130) = box27034_10_gram420_run0 :=
  box27034_10_gram420_run0_eq

def box27034_10_gram420 : Tree 12 := .close 1 0xb130
private theorem box27034_10_gram420_checked : box27034_10_gram420.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram416_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram420_run (by decide +kernel)

def box27034_10_gram416 : Tree 12 := .split 1 0x6394 0 11 (184406593189274) box27034_10_gram417 box27034_10_gram420
private theorem box27034_10_gram416_checked : box27034_10_gram416.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram415_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram416_run box27034_10_gram416_left_eq box27034_10_gram416_right_eq box27034_10_gram417_checked box27034_10_gram420_checked

private def box27034_10_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram415_right.bind (run row27034Orientation.signs 2 0x60b56540))).map Grid.toRows)
private def box27034_10_gram421_run0 : Option (Grid 12) := box27034_10_gram421_run0Rows.map Grid.ofRows
private theorem box27034_10_gram421_run0_eq : (box27034_10_gram415_right.bind (run row27034Orientation.signs 2 0x60b56540)) = box27034_10_gram421_run0 := by decide +kernel

private theorem box27034_10_gram421_run : box27034_10_gram415_right.bind (run row27034Orientation.signs 2 0x60b56540) = box27034_10_gram421_run0 :=
  box27034_10_gram421_run0_eq

def box27034_10_gram421 : Tree 12 := .close 2 0x60b56540
private theorem box27034_10_gram421_checked : box27034_10_gram421.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram415_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram421_run (by decide +kernel)

def box27034_10_gram415 : Tree 12 := .split 0 0x0 4 6 (-161990188302143) box27034_10_gram416 box27034_10_gram421
private theorem box27034_10_gram415_checked : box27034_10_gram415.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram414_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram415_run box27034_10_gram415_left_eq box27034_10_gram415_right_eq box27034_10_gram416_checked box27034_10_gram421_checked

private theorem box27034_10_gram422_run : box27034_10_gram414_right.bind (run row27034Orientation.signs 0 0x0) = box27034_10_gram414_right :=
  run_from_zero row27034Orientation.signs 0 box27034_10_gram414_right

private def box27034_10_gram422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram414_right 0 0 4 6 (-161990188302143) false).map Grid.toRows)
private def box27034_10_gram422_left : Option (Grid 12) := box27034_10_gram422_leftRows.map Grid.ofRows
private theorem box27034_10_gram422_left_eq : splitChild? row27034Orientation.signs box27034_10_gram414_right 0 0 4 6 (-161990188302143) false = box27034_10_gram422_left := by decide +kernel

private def box27034_10_gram422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram414_right 0 0 4 6 (-161990188302143) true).map Grid.toRows)
private def box27034_10_gram422_right : Option (Grid 12) := box27034_10_gram422_rightRows.map Grid.ofRows
private theorem box27034_10_gram422_right_eq : splitChild? row27034Orientation.signs box27034_10_gram414_right 0 0 4 6 (-161990188302143) true = box27034_10_gram422_right := by decide +kernel

private def box27034_10_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram422_left.bind (run row27034Orientation.signs 3 0x936463946340))).map Grid.toRows)
private def box27034_10_gram423_run0 : Option (Grid 12) := box27034_10_gram423_run0Rows.map Grid.ofRows
private theorem box27034_10_gram423_run0_eq : (box27034_10_gram422_left.bind (run row27034Orientation.signs 3 0x936463946340)) = box27034_10_gram423_run0 := by decide +kernel

private theorem box27034_10_gram423_run : box27034_10_gram422_left.bind (run row27034Orientation.signs 3 0x936463946340) = box27034_10_gram423_run0 :=
  box27034_10_gram423_run0_eq

private def box27034_10_gram423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram423_run0 0 0 0 11 (184406593189274) false).map Grid.toRows)
private def box27034_10_gram423_left : Option (Grid 12) := box27034_10_gram423_leftRows.map Grid.ofRows
private theorem box27034_10_gram423_left_eq : splitChild? row27034Orientation.signs box27034_10_gram423_run0 0 0 0 11 (184406593189274) false = box27034_10_gram423_left := by decide +kernel

private def box27034_10_gram423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram423_run0 0 0 0 11 (184406593189274) true).map Grid.toRows)
private def box27034_10_gram423_right : Option (Grid 12) := box27034_10_gram423_rightRows.map Grid.ofRows
private theorem box27034_10_gram423_right_eq : splitChild? row27034Orientation.signs box27034_10_gram423_run0 0 0 0 11 (184406593189274) true = box27034_10_gram423_right := by decide +kernel

private def box27034_10_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram423_left.bind (run row27034Orientation.signs 7 0x21b0b18042b6b21080b3b430b130))).map Grid.toRows)
private def box27034_10_gram424_run0 : Option (Grid 12) := box27034_10_gram424_run0Rows.map Grid.ofRows
private theorem box27034_10_gram424_run0_eq : (box27034_10_gram423_left.bind (run row27034Orientation.signs 7 0x21b0b18042b6b21080b3b430b130)) = box27034_10_gram424_run0 := by decide +kernel

private theorem box27034_10_gram424_run : box27034_10_gram423_left.bind (run row27034Orientation.signs 7 0x21b0b18042b6b21080b3b430b130) = box27034_10_gram424_run0 :=
  box27034_10_gram424_run0_eq

private def box27034_10_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram424_run0 0 0 0 6 (93197953583196) false).map Grid.toRows)
private def box27034_10_gram424_left : Option (Grid 12) := box27034_10_gram424_leftRows.map Grid.ofRows
private theorem box27034_10_gram424_left_eq : splitChild? row27034Orientation.signs box27034_10_gram424_run0 0 0 0 6 (93197953583196) false = box27034_10_gram424_left := by decide +kernel

private def box27034_10_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram424_run0 0 0 0 6 (93197953583196) true).map Grid.toRows)
private def box27034_10_gram424_right : Option (Grid 12) := box27034_10_gram424_rightRows.map Grid.ofRows
private theorem box27034_10_gram424_right_eq : splitChild? row27034Orientation.signs box27034_10_gram424_run0 0 0 0 6 (93197953583196) true = box27034_10_gram424_right := by decide +kernel

private def box27034_10_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram424_left.bind (run row27034Orientation.signs 9 0xb3966394b94393b663b4b453b943b460b310))).map Grid.toRows)
private def box27034_10_gram425_run0 : Option (Grid 12) := box27034_10_gram425_run0Rows.map Grid.ofRows
private theorem box27034_10_gram425_run0_eq : (box27034_10_gram424_left.bind (run row27034Orientation.signs 9 0xb3966394b94393b663b4b453b943b460b310)) = box27034_10_gram425_run0 := by decide +kernel

private theorem box27034_10_gram425_run : box27034_10_gram424_left.bind (run row27034Orientation.signs 9 0xb3966394b94393b663b4b453b943b460b310) = box27034_10_gram425_run0 :=
  box27034_10_gram425_run0_eq

def box27034_10_gram425 : Tree 12 := .close 9 0xb3966394b94393b663b4b453b943b460b310
private theorem box27034_10_gram425_checked : box27034_10_gram425.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram424_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram425_run (by decide +kernel)

private def box27034_10_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram424_right.bind (run row27034Orientation.signs 25 0x429692b4b462423121404230b410321092b6b963b94332412140b120b31042b69364b431423121b0b260b160634061203210))).map Grid.toRows)
private def box27034_10_gram426_run0 : Option (Grid 12) := box27034_10_gram426_run0Rows.map Grid.ofRows
private theorem box27034_10_gram426_run0_eq : (box27034_10_gram424_right.bind (run row27034Orientation.signs 25 0x429692b4b462423121404230b410321092b6b963b94332412140b120b31042b69364b431423121b0b260b160634061203210)) = box27034_10_gram426_run0 := by decide +kernel

private theorem box27034_10_gram426_run : box27034_10_gram424_right.bind (run row27034Orientation.signs 25 0x429692b4b462423121404230b410321092b6b963b94332412140b120b31042b69364b431423121b0b260b160634061203210) = box27034_10_gram426_run0 :=
  box27034_10_gram426_run0_eq

def box27034_10_gram426 : Tree 12 := .close 25 0x429692b4b462423121404230b410321092b6b963b94332412140b120b31042b69364b431423121b0b260b160634061203210
private theorem box27034_10_gram426_checked : box27034_10_gram426.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram424_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram426_run (by decide +kernel)

def box27034_10_gram424 : Tree 12 := .split 7 0x21b0b18042b6b21080b3b430b130 0 6 (93197953583196) box27034_10_gram425 box27034_10_gram426
private theorem box27034_10_gram424_checked : box27034_10_gram424.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram423_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram424_run box27034_10_gram424_left_eq box27034_10_gram424_right_eq box27034_10_gram425_checked box27034_10_gram426_checked

private def box27034_10_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram423_right.bind (run row27034Orientation.signs 1 0xb130))).map Grid.toRows)
private def box27034_10_gram427_run0 : Option (Grid 12) := box27034_10_gram427_run0Rows.map Grid.ofRows
private theorem box27034_10_gram427_run0_eq : (box27034_10_gram423_right.bind (run row27034Orientation.signs 1 0xb130)) = box27034_10_gram427_run0 := by decide +kernel

private theorem box27034_10_gram427_run : box27034_10_gram423_right.bind (run row27034Orientation.signs 1 0xb130) = box27034_10_gram427_run0 :=
  box27034_10_gram427_run0_eq

def box27034_10_gram427 : Tree 12 := .close 1 0xb130
private theorem box27034_10_gram427_checked : box27034_10_gram427.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram423_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram427_run (by decide +kernel)

def box27034_10_gram423 : Tree 12 := .split 3 0x936463946340 0 11 (184406593189274) box27034_10_gram424 box27034_10_gram427
private theorem box27034_10_gram423_checked : box27034_10_gram423.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram422_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram423_run box27034_10_gram423_left_eq box27034_10_gram423_right_eq box27034_10_gram424_checked box27034_10_gram427_checked

private def box27034_10_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram422_right.bind (run row27034Orientation.signs 14 0x65405420541052b650b660b565b052b06540541042b650b660b56540))).map Grid.toRows)
private def box27034_10_gram428_run0 : Option (Grid 12) := box27034_10_gram428_run0Rows.map Grid.ofRows
private theorem box27034_10_gram428_run0_eq : (box27034_10_gram422_right.bind (run row27034Orientation.signs 14 0x65405420541052b650b660b565b052b06540541042b650b660b56540)) = box27034_10_gram428_run0 := by decide +kernel

private theorem box27034_10_gram428_run : box27034_10_gram422_right.bind (run row27034Orientation.signs 14 0x65405420541052b650b660b565b052b06540541042b650b660b56540) = box27034_10_gram428_run0 :=
  box27034_10_gram428_run0_eq

def box27034_10_gram428 : Tree 12 := .close 14 0x65405420541052b650b660b565b052b06540541042b650b660b56540
private theorem box27034_10_gram428_checked : box27034_10_gram428.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram422_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram428_run (by decide +kernel)

def box27034_10_gram422 : Tree 12 := .split 0 0x0 4 6 (-161990188302143) box27034_10_gram423 box27034_10_gram428
private theorem box27034_10_gram422_checked : box27034_10_gram422.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram414_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram422_run box27034_10_gram422_left_eq box27034_10_gram422_right_eq box27034_10_gram423_checked box27034_10_gram428_checked

def box27034_10_gram414 : Tree 12 := .split 7 0x5410b21054b350b3b143b430b310 0 6 (70267208676881) box27034_10_gram415 box27034_10_gram422
private theorem box27034_10_gram414_checked : box27034_10_gram414.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram368_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram414_run box27034_10_gram414_left_eq box27034_10_gram414_right_eq box27034_10_gram415_checked box27034_10_gram422_checked

def box27034_10_gram368 : Tree 12 := .split 0 0x0 0 11 (160961508263774) box27034_10_gram369 box27034_10_gram414
private theorem box27034_10_gram368_checked : box27034_10_gram368.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram367_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram368_run box27034_10_gram368_left_eq box27034_10_gram368_right_eq box27034_10_gram369_checked box27034_10_gram414_checked

private theorem box27034_10_gram429_run : box27034_10_gram367_right.bind (run row27034Orientation.signs 0 0x0) = box27034_10_gram367_right :=
  run_from_zero row27034Orientation.signs 0 box27034_10_gram367_right

private def box27034_10_gram429_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram367_right 0 0 0 11 (160961508263774) false).map Grid.toRows)
private def box27034_10_gram429_left : Option (Grid 12) := box27034_10_gram429_leftRows.map Grid.ofRows
private theorem box27034_10_gram429_left_eq : splitChild? row27034Orientation.signs box27034_10_gram367_right 0 0 0 11 (160961508263774) false = box27034_10_gram429_left := by decide +kernel

private def box27034_10_gram429_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram367_right 0 0 0 11 (160961508263774) true).map Grid.toRows)
private def box27034_10_gram429_right : Option (Grid 12) := box27034_10_gram429_rightRows.map Grid.ofRows
private theorem box27034_10_gram429_right_eq : splitChild? row27034Orientation.signs box27034_10_gram367_right 0 0 0 11 (160961508263774) true = box27034_10_gram429_right := by decide +kernel

private def box27034_10_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram429_left.bind (run row27034Orientation.signs 2 0xb430b310))).map Grid.toRows)
private def box27034_10_gram430_run0 : Option (Grid 12) := box27034_10_gram430_run0Rows.map Grid.ofRows
private theorem box27034_10_gram430_run0_eq : (box27034_10_gram429_left.bind (run row27034Orientation.signs 2 0xb430b310)) = box27034_10_gram430_run0 := by decide +kernel

private theorem box27034_10_gram430_run : box27034_10_gram429_left.bind (run row27034Orientation.signs 2 0xb430b310) = box27034_10_gram430_run0 :=
  box27034_10_gram430_run0_eq

private def box27034_10_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram430_run0 0 0 0 6 (70267208676881) false).map Grid.toRows)
private def box27034_10_gram430_left : Option (Grid 12) := box27034_10_gram430_leftRows.map Grid.ofRows
private theorem box27034_10_gram430_left_eq : splitChild? row27034Orientation.signs box27034_10_gram430_run0 0 0 0 6 (70267208676881) false = box27034_10_gram430_left := by decide +kernel

private def box27034_10_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram430_run0 0 0 0 6 (70267208676881) true).map Grid.toRows)
private def box27034_10_gram430_right : Option (Grid 12) := box27034_10_gram430_rightRows.map Grid.ofRows
private theorem box27034_10_gram430_right_eq : splitChild? row27034Orientation.signs box27034_10_gram430_run0 0 0 0 6 (70267208676881) true = box27034_10_gram430_right := by decide +kernel

private def box27034_10_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram430_left.bind (run row27034Orientation.signs 10 0xb36464b3b46363406310614361b0b46063406320))).map Grid.toRows)
private def box27034_10_gram431_run0 : Option (Grid 12) := box27034_10_gram431_run0Rows.map Grid.ofRows
private theorem box27034_10_gram431_run0_eq : (box27034_10_gram430_left.bind (run row27034Orientation.signs 10 0xb36464b3b46363406310614361b0b46063406320)) = box27034_10_gram431_run0 := by decide +kernel

private theorem box27034_10_gram431_run : box27034_10_gram430_left.bind (run row27034Orientation.signs 10 0xb36464b3b46363406310614361b0b46063406320) = box27034_10_gram431_run0 :=
  box27034_10_gram431_run0_eq

def box27034_10_gram431 : Tree 12 := .close 10 0xb36464b3b46363406310614361b0b46063406320
private theorem box27034_10_gram431_checked : box27034_10_gram431.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram430_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram431_run (by decide +kernel)

private def box27034_10_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram430_right.bind (run row27034Orientation.signs 7 0x6320321061b021b0b140b460b260))).map Grid.toRows)
private def box27034_10_gram432_run0 : Option (Grid 12) := box27034_10_gram432_run0Rows.map Grid.ofRows
private theorem box27034_10_gram432_run0_eq : (box27034_10_gram430_right.bind (run row27034Orientation.signs 7 0x6320321061b021b0b140b460b260)) = box27034_10_gram432_run0 := by decide +kernel

private theorem box27034_10_gram432_run : box27034_10_gram430_right.bind (run row27034Orientation.signs 7 0x6320321061b021b0b140b460b260) = box27034_10_gram432_run0 :=
  box27034_10_gram432_run0_eq

private def box27034_10_gram432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram432_run0 0 0 4 6 (-70267208676881) false).map Grid.toRows)
private def box27034_10_gram432_left : Option (Grid 12) := box27034_10_gram432_leftRows.map Grid.ofRows
private theorem box27034_10_gram432_left_eq : splitChild? row27034Orientation.signs box27034_10_gram432_run0 0 0 4 6 (-70267208676881) false = box27034_10_gram432_left := by decide +kernel

private def box27034_10_gram432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram432_run0 0 0 4 6 (-70267208676881) true).map Grid.toRows)
private def box27034_10_gram432_right : Option (Grid 12) := box27034_10_gram432_rightRows.map Grid.ofRows
private theorem box27034_10_gram432_right_eq : splitChild? row27034Orientation.signs box27034_10_gram432_run0 0 0 4 6 (-70267208676881) true = box27034_10_gram432_right := by decide +kernel

private def box27034_10_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram432_left.bind (run row27034Orientation.signs 7 0x61436341614061b0b140b4606340))).map Grid.toRows)
private def box27034_10_gram433_run0 : Option (Grid 12) := box27034_10_gram433_run0Rows.map Grid.ofRows
private theorem box27034_10_gram433_run0_eq : (box27034_10_gram432_left.bind (run row27034Orientation.signs 7 0x61436341614061b0b140b4606340)) = box27034_10_gram433_run0 := by decide +kernel

private theorem box27034_10_gram433_run : box27034_10_gram432_left.bind (run row27034Orientation.signs 7 0x61436341614061b0b140b4606340) = box27034_10_gram433_run0 :=
  box27034_10_gram433_run0_eq

def box27034_10_gram433 : Tree 12 := .close 7 0x61436341614061b0b140b4606340
private theorem box27034_10_gram433_checked : box27034_10_gram433.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram432_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram433_run (by decide +kernel)

private def box27034_10_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram432_right.bind (run row27034Orientation.signs 3 0x643163406140))).map Grid.toRows)
private def box27034_10_gram434_run0 : Option (Grid 12) := box27034_10_gram434_run0Rows.map Grid.ofRows
private theorem box27034_10_gram434_run0_eq : (box27034_10_gram432_right.bind (run row27034Orientation.signs 3 0x643163406140)) = box27034_10_gram434_run0 := by decide +kernel

private theorem box27034_10_gram434_run : box27034_10_gram432_right.bind (run row27034Orientation.signs 3 0x643163406140) = box27034_10_gram434_run0 :=
  box27034_10_gram434_run0_eq

def box27034_10_gram434 : Tree 12 := .close 3 0x643163406140
private theorem box27034_10_gram434_checked : box27034_10_gram434.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram432_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram434_run (by decide +kernel)

def box27034_10_gram432 : Tree 12 := .split 7 0x6320321061b021b0b140b460b260 4 6 (-70267208676881) box27034_10_gram433 box27034_10_gram434
private theorem box27034_10_gram432_checked : box27034_10_gram432.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram430_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram432_run box27034_10_gram432_left_eq box27034_10_gram432_right_eq box27034_10_gram433_checked box27034_10_gram434_checked

def box27034_10_gram430 : Tree 12 := .split 2 0xb430b310 0 6 (70267208676881) box27034_10_gram431 box27034_10_gram432
private theorem box27034_10_gram430_checked : box27034_10_gram430.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram429_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram430_run box27034_10_gram430_left_eq box27034_10_gram430_right_eq box27034_10_gram431_checked box27034_10_gram432_checked

private def box27034_10_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram429_right.bind (run row27034Orientation.signs 17 0x5420541052b642b650b660b5b46365405410b21063b454b350b3b14363b0b430b310))).map Grid.toRows)
private def box27034_10_gram435_run0 : Option (Grid 12) := box27034_10_gram435_run0Rows.map Grid.ofRows
private theorem box27034_10_gram435_run0_eq : (box27034_10_gram429_right.bind (run row27034Orientation.signs 17 0x5420541052b642b650b660b5b46365405410b21063b454b350b3b14363b0b430b310)) = box27034_10_gram435_run0 := by decide +kernel

private theorem box27034_10_gram435_run : box27034_10_gram429_right.bind (run row27034Orientation.signs 17 0x5420541052b642b650b660b5b46365405410b21063b454b350b3b14363b0b430b310) = box27034_10_gram435_run0 :=
  box27034_10_gram435_run0_eq

def box27034_10_gram435 : Tree 12 := .close 17 0x5420541052b642b650b660b5b46365405410b21063b454b350b3b14363b0b430b310
private theorem box27034_10_gram435_checked : box27034_10_gram435.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram429_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram435_run (by decide +kernel)

def box27034_10_gram429 : Tree 12 := .split 0 0x0 0 11 (160961508263774) box27034_10_gram430 box27034_10_gram435
private theorem box27034_10_gram429_checked : box27034_10_gram429.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram367_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram429_run box27034_10_gram429_left_eq box27034_10_gram429_right_eq box27034_10_gram430_checked box27034_10_gram435_checked

def box27034_10_gram367 : Tree 12 := .split 0 0x0 4 6 (-116128698489512) box27034_10_gram368 box27034_10_gram429
theorem box27034_10_gram367_checked : box27034_10_gram367.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram366_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram367_run box27034_10_gram367_left_eq box27034_10_gram367_right_eq box27034_10_gram368_checked box27034_10_gram429_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
