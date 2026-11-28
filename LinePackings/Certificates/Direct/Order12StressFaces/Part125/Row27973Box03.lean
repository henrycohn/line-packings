module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27973Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27973Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27973 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27973_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27973Pattern row27973Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box27973_3_start : Option (Grid 12) := box27973_3_startRows.map Grid.ofRows
private theorem box27973_3_start_eq : (some (angleStart row27973Pattern row27973Cuts (205265626766245, 205635062673177))) = box27973_3_start := by decide +kernel

private def box27973_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_3_start.bind (run row27973Orientation.signs 10 0x32104360924061302130321094bab4a76042b781))).map Grid.toRows)
private def box27973_3_gram0_run0 : Option (Grid 12) := box27973_3_gram0_run0Rows.map Grid.ofRows
private theorem box27973_3_gram0_run0_eq : (box27973_3_start.bind (run row27973Orientation.signs 10 0x32104360924061302130321094bab4a76042b781)) = box27973_3_gram0_run0 := by decide +kernel

private theorem box27973_3_gram0_run : box27973_3_start.bind (run row27973Orientation.signs 10 0x32104360924061302130321094bab4a76042b781) = box27973_3_gram0_run0 :=
  box27973_3_gram0_run0_eq

private def box27973_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_3_gram0_run0 0 0 1 9 (113982879940022) false).map Grid.toRows)
private def box27973_3_gram0_left : Option (Grid 12) := box27973_3_gram0_leftRows.map Grid.ofRows
private theorem box27973_3_gram0_left_eq : splitChild? row27973Orientation.signs box27973_3_gram0_run0 0 0 1 9 (113982879940022) false = box27973_3_gram0_left := by decide +kernel

private def box27973_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_3_gram0_run0 0 0 1 9 (113982879940022) true).map Grid.toRows)
private def box27973_3_gram0_right : Option (Grid 12) := box27973_3_gram0_rightRows.map Grid.ofRows
private theorem box27973_3_gram0_right_eq : splitChild? row27973Orientation.signs box27973_3_gram0_run0 0 0 1 9 (113982879940022) true = box27973_3_gram0_right := by decide +kernel

private theorem box27973_3_gram1_run : box27973_3_gram0_left.bind (run row27973Orientation.signs 0 0x0) = box27973_3_gram0_left :=
  run_from_zero row27973Orientation.signs 0 box27973_3_gram0_left

private def box27973_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_3_gram0_left 0 0 5 9 (-101662612729069) false).map Grid.toRows)
private def box27973_3_gram1_left : Option (Grid 12) := box27973_3_gram1_leftRows.map Grid.ofRows
private theorem box27973_3_gram1_left_eq : splitChild? row27973Orientation.signs box27973_3_gram0_left 0 0 5 9 (-101662612729069) false = box27973_3_gram1_left := by decide +kernel

private def box27973_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_3_gram0_left 0 0 5 9 (-101662612729069) true).map Grid.toRows)
private def box27973_3_gram1_right : Option (Grid 12) := box27973_3_gram1_rightRows.map Grid.ofRows
private theorem box27973_3_gram1_right_eq : splitChild? row27973Orientation.signs box27973_3_gram0_left 0 0 5 9 (-101662612729069) true = box27973_3_gram1_right := by decide +kernel

private def box27973_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_3_gram1_left.bind (run row27973Orientation.signs 10 0x5142425152412130321052962154924052969465))).map Grid.toRows)
private def box27973_3_gram2_run0 : Option (Grid 12) := box27973_3_gram2_run0Rows.map Grid.ofRows
private theorem box27973_3_gram2_run0_eq : (box27973_3_gram1_left.bind (run row27973Orientation.signs 10 0x5142425152412130321052962154924052969465)) = box27973_3_gram2_run0 := by decide +kernel

private theorem box27973_3_gram2_run : box27973_3_gram1_left.bind (run row27973Orientation.signs 10 0x5142425152412130321052962154924052969465) = box27973_3_gram2_run0 :=
  box27973_3_gram2_run0_eq

def box27973_3_gram2 : Tree 12 := .close 10 0x5142425152412130321052962154924052969465
private theorem box27973_3_gram2_checked : box27973_3_gram2.checkToFrom row27973Orientation.signs (fun _ => false) box27973_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box27973_3_gram2_run (by decide +kernel)

private theorem box27973_3_gram3_run : box27973_3_gram1_right.bind (run row27973Orientation.signs 0 0x0) = box27973_3_gram1_right :=
  run_from_zero row27973Orientation.signs 0 box27973_3_gram1_right

private def box27973_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_3_gram1_right 0 0 1 9 (68240427840248) false).map Grid.toRows)
private def box27973_3_gram3_left : Option (Grid 12) := box27973_3_gram3_leftRows.map Grid.ofRows
private theorem box27973_3_gram3_left_eq : splitChild? row27973Orientation.signs box27973_3_gram1_right 0 0 1 9 (68240427840248) false = box27973_3_gram3_left := by decide +kernel

private def box27973_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_3_gram1_right 0 0 1 9 (68240427840248) true).map Grid.toRows)
private def box27973_3_gram3_right : Option (Grid 12) := box27973_3_gram3_rightRows.map Grid.ofRows
private theorem box27973_3_gram3_right_eq : splitChild? row27973Orientation.signs box27973_3_gram1_right 0 0 1 9 (68240427840248) true = box27973_3_gram3_right := by decide +kernel

private def box27973_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_3_gram3_left.bind (run row27973Orientation.signs 2 0x918398b1))).map Grid.toRows)
private def box27973_3_gram4_run0 : Option (Grid 12) := box27973_3_gram4_run0Rows.map Grid.ofRows
private theorem box27973_3_gram4_run0_eq : (box27973_3_gram3_left.bind (run row27973Orientation.signs 2 0x918398b1)) = box27973_3_gram4_run0 := by decide +kernel

private theorem box27973_3_gram4_run : box27973_3_gram3_left.bind (run row27973Orientation.signs 2 0x918398b1) = box27973_3_gram4_run0 :=
  box27973_3_gram4_run0_eq

def box27973_3_gram4 : Tree 12 := .close 2 0x918398b1
private theorem box27973_3_gram4_checked : box27973_3_gram4.checkToFrom row27973Orientation.signs (fun _ => false) box27973_3_gram3_left = true :=
  Tree.checkToFrom_close_eq box27973_3_gram4_run (by decide +kernel)

private def box27973_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_3_gram3_right.bind (run row27973Orientation.signs 1 0x9031))).map Grid.toRows)
private def box27973_3_gram5_run0 : Option (Grid 12) := box27973_3_gram5_run0Rows.map Grid.ofRows
private theorem box27973_3_gram5_run0_eq : (box27973_3_gram3_right.bind (run row27973Orientation.signs 1 0x9031)) = box27973_3_gram5_run0 := by decide +kernel

private theorem box27973_3_gram5_run : box27973_3_gram3_right.bind (run row27973Orientation.signs 1 0x9031) = box27973_3_gram5_run0 :=
  box27973_3_gram5_run0_eq

private def box27973_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_3_gram5_run0 0 0 5 9 (-59783776328490) false).map Grid.toRows)
private def box27973_3_gram5_left : Option (Grid 12) := box27973_3_gram5_leftRows.map Grid.ofRows
private theorem box27973_3_gram5_left_eq : splitChild? row27973Orientation.signs box27973_3_gram5_run0 0 0 5 9 (-59783776328490) false = box27973_3_gram5_left := by decide +kernel

private def box27973_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_3_gram5_run0 0 0 5 9 (-59783776328490) true).map Grid.toRows)
private def box27973_3_gram5_right : Option (Grid 12) := box27973_3_gram5_rightRows.map Grid.ofRows
private theorem box27973_3_gram5_right_eq : splitChild? row27973Orientation.signs box27973_3_gram5_run0 0 0 5 9 (-59783776328490) true = box27973_3_gram5_right := by decide +kernel

private def box27973_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_3_gram5_left.bind (run row27973Orientation.signs 5 0x506252969240b6959451))).map Grid.toRows)
private def box27973_3_gram6_run0 : Option (Grid 12) := box27973_3_gram6_run0Rows.map Grid.ofRows
private theorem box27973_3_gram6_run0_eq : (box27973_3_gram5_left.bind (run row27973Orientation.signs 5 0x506252969240b6959451)) = box27973_3_gram6_run0 := by decide +kernel

private theorem box27973_3_gram6_run : box27973_3_gram5_left.bind (run row27973Orientation.signs 5 0x506252969240b6959451) = box27973_3_gram6_run0 :=
  box27973_3_gram6_run0_eq

private def box27973_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_3_gram6_run0 0 0 1 9 (91111653890135) false).map Grid.toRows)
private def box27973_3_gram6_left : Option (Grid 12) := box27973_3_gram6_leftRows.map Grid.ofRows
private theorem box27973_3_gram6_left_eq : splitChild? row27973Orientation.signs box27973_3_gram6_run0 0 0 1 9 (91111653890135) false = box27973_3_gram6_left := by decide +kernel

private def box27973_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_3_gram6_run0 0 0 1 9 (91111653890135) true).map Grid.toRows)
private def box27973_3_gram6_right : Option (Grid 12) := box27973_3_gram6_rightRows.map Grid.ofRows
private theorem box27973_3_gram6_right_eq : splitChild? row27973Orientation.signs box27973_3_gram6_run0 0 0 1 9 (91111653890135) true = box27973_3_gram6_right := by decide +kernel

private def box27973_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_3_gram6_left.bind (run row27973Orientation.signs 17 0x90b8b09660424091946080b960b9b096b065604298b1b09150914091945198319031))).map Grid.toRows)
private def box27973_3_gram7_run0 : Option (Grid 12) := box27973_3_gram7_run0Rows.map Grid.ofRows
private theorem box27973_3_gram7_run0_eq : (box27973_3_gram6_left.bind (run row27973Orientation.signs 17 0x90b8b09660424091946080b960b9b096b065604298b1b09150914091945198319031)) = box27973_3_gram7_run0 := by decide +kernel

private theorem box27973_3_gram7_run : box27973_3_gram6_left.bind (run row27973Orientation.signs 17 0x90b8b09660424091946080b960b9b096b065604298b1b09150914091945198319031) = box27973_3_gram7_run0 :=
  box27973_3_gram7_run0_eq

def box27973_3_gram7 : Tree 12 := .close 17 0x90b8b09660424091946080b960b9b096b065604298b1b09150914091945198319031
private theorem box27973_3_gram7_checked : box27973_3_gram7.checkToFrom row27973Orientation.signs (fun _ => false) box27973_3_gram6_left = true :=
  Tree.checkToFrom_close_eq box27973_3_gram7_run (by decide +kernel)

private def box27973_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_3_gram6_right.bind (run row27973Orientation.signs 18 0x509660425061403161904360613060b9b065604360424391b09150914091945194319031))).map Grid.toRows)
private def box27973_3_gram8_run0 : Option (Grid 12) := box27973_3_gram8_run0Rows.map Grid.ofRows
private theorem box27973_3_gram8_run0_eq : (box27973_3_gram6_right.bind (run row27973Orientation.signs 18 0x509660425061403161904360613060b9b065604360424391b09150914091945194319031)) = box27973_3_gram8_run0 := by decide +kernel

private theorem box27973_3_gram8_run : box27973_3_gram6_right.bind (run row27973Orientation.signs 18 0x509660425061403161904360613060b9b065604360424391b09150914091945194319031) = box27973_3_gram8_run0 :=
  box27973_3_gram8_run0_eq

def box27973_3_gram8 : Tree 12 := .close 18 0x509660425061403161904360613060b9b065604360424391b09150914091945194319031
private theorem box27973_3_gram8_checked : box27973_3_gram8.checkToFrom row27973Orientation.signs (fun _ => false) box27973_3_gram6_right = true :=
  Tree.checkToFrom_close_eq box27973_3_gram8_run (by decide +kernel)

def box27973_3_gram6 : Tree 12 := .split 5 0x506252969240b6959451 1 9 (91111653890135) box27973_3_gram7 box27973_3_gram8
private theorem box27973_3_gram6_checked : box27973_3_gram6.checkToFrom row27973Orientation.signs (fun _ => false) box27973_3_gram5_left = true :=
  Tree.checkToFrom_split_eq box27973_3_gram6_run box27973_3_gram6_left_eq box27973_3_gram6_right_eq box27973_3_gram7_checked box27973_3_gram8_checked

private def box27973_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_3_gram5_right.bind (run row27973Orientation.signs 2 0xb596b695))).map Grid.toRows)
private def box27973_3_gram9_run0 : Option (Grid 12) := box27973_3_gram9_run0Rows.map Grid.ofRows
private theorem box27973_3_gram9_run0_eq : (box27973_3_gram5_right.bind (run row27973Orientation.signs 2 0xb596b695)) = box27973_3_gram9_run0 := by decide +kernel

private theorem box27973_3_gram9_run : box27973_3_gram5_right.bind (run row27973Orientation.signs 2 0xb596b695) = box27973_3_gram9_run0 :=
  box27973_3_gram9_run0_eq

def box27973_3_gram9 : Tree 12 := .close 2 0xb596b695
private theorem box27973_3_gram9_checked : box27973_3_gram9.checkToFrom row27973Orientation.signs (fun _ => false) box27973_3_gram5_right = true :=
  Tree.checkToFrom_close_eq box27973_3_gram9_run (by decide +kernel)

def box27973_3_gram5 : Tree 12 := .split 1 0x9031 5 9 (-59783776328490) box27973_3_gram6 box27973_3_gram9
private theorem box27973_3_gram5_checked : box27973_3_gram5.checkToFrom row27973Orientation.signs (fun _ => false) box27973_3_gram3_right = true :=
  Tree.checkToFrom_split_eq box27973_3_gram5_run box27973_3_gram5_left_eq box27973_3_gram5_right_eq box27973_3_gram6_checked box27973_3_gram9_checked

def box27973_3_gram3 : Tree 12 := .split 0 0x0 1 9 (68240427840248) box27973_3_gram4 box27973_3_gram5
private theorem box27973_3_gram3_checked : box27973_3_gram3.checkToFrom row27973Orientation.signs (fun _ => false) box27973_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box27973_3_gram3_run box27973_3_gram3_left_eq box27973_3_gram3_right_eq box27973_3_gram4_checked box27973_3_gram5_checked

def box27973_3_gram1 : Tree 12 := .split 0 0x0 5 9 (-101662612729069) box27973_3_gram2 box27973_3_gram3
private theorem box27973_3_gram1_checked : box27973_3_gram1.checkToFrom row27973Orientation.signs (fun _ => false) box27973_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box27973_3_gram1_run box27973_3_gram1_left_eq box27973_3_gram1_right_eq box27973_3_gram2_checked box27973_3_gram3_checked

private def box27973_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_3_gram0_right.bind (run row27973Orientation.signs 23 0x94a74361619797a494a797a47694439194a797a494a797a494a797a494a797a494a797a494a797a494a797a49431))).map Grid.toRows)
private def box27973_3_gram10_run0 : Option (Grid 12) := box27973_3_gram10_run0Rows.map Grid.ofRows
private theorem box27973_3_gram10_run0_eq : (box27973_3_gram0_right.bind (run row27973Orientation.signs 23 0x94a74361619797a494a797a47694439194a797a494a797a494a797a494a797a494a797a494a797a494a797a49431)) = box27973_3_gram10_run0 := by decide +kernel

private theorem box27973_3_gram10_run : box27973_3_gram0_right.bind (run row27973Orientation.signs 23 0x94a74361619797a494a797a47694439194a797a494a797a494a797a494a797a494a797a494a797a494a797a49431) = box27973_3_gram10_run0 :=
  box27973_3_gram10_run0_eq

private def box27973_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_3_gram10_run0 0 0 5 9 (-65027125589274) false).map Grid.toRows)
private def box27973_3_gram10_left : Option (Grid 12) := box27973_3_gram10_leftRows.map Grid.ofRows
private theorem box27973_3_gram10_left_eq : splitChild? row27973Orientation.signs box27973_3_gram10_run0 0 0 5 9 (-65027125589274) false = box27973_3_gram10_left := by decide +kernel

private def box27973_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_3_gram10_run0 0 0 5 9 (-65027125589274) true).map Grid.toRows)
private def box27973_3_gram10_right : Option (Grid 12) := box27973_3_gram10_rightRows.map Grid.ofRows
private theorem box27973_3_gram10_right_eq : splitChild? row27973Orientation.signs box27973_3_gram10_run0 0 0 5 9 (-65027125589274) true = box27973_3_gram10_right := by decide +kernel

private def box27973_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_3_gram10_left.bind (run row27973Orientation.signs 13 0x5142425121303210215452434391943121305296915392403240))).map Grid.toRows)
private def box27973_3_gram11_run0 : Option (Grid 12) := box27973_3_gram11_run0Rows.map Grid.ofRows
private theorem box27973_3_gram11_run0_eq : (box27973_3_gram10_left.bind (run row27973Orientation.signs 13 0x5142425121303210215452434391943121305296915392403240)) = box27973_3_gram11_run0 := by decide +kernel

private theorem box27973_3_gram11_run : box27973_3_gram10_left.bind (run row27973Orientation.signs 13 0x5142425121303210215452434391943121305296915392403240) = box27973_3_gram11_run0 :=
  box27973_3_gram11_run0_eq

def box27973_3_gram11 : Tree 12 := .close 13 0x5142425121303210215452434391943121305296915392403240
private theorem box27973_3_gram11_checked : box27973_3_gram11.checkToFrom row27973Orientation.signs (fun _ => false) box27973_3_gram10_left = true :=
  Tree.checkToFrom_close_eq box27973_3_gram11_run (by decide +kernel)

private def box27973_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_3_gram10_right.bind (run row27973Orientation.signs 13 0x6042603140314360613063b9b3a8b395a3956195b36595b6b695))).map Grid.toRows)
private def box27973_3_gram12_run0 : Option (Grid 12) := box27973_3_gram12_run0Rows.map Grid.ofRows
private theorem box27973_3_gram12_run0_eq : (box27973_3_gram10_right.bind (run row27973Orientation.signs 13 0x6042603140314360613063b9b3a8b395a3956195b36595b6b695)) = box27973_3_gram12_run0 := by decide +kernel

private theorem box27973_3_gram12_run : box27973_3_gram10_right.bind (run row27973Orientation.signs 13 0x6042603140314360613063b9b3a8b395a3956195b36595b6b695) = box27973_3_gram12_run0 :=
  box27973_3_gram12_run0_eq

def box27973_3_gram12 : Tree 12 := .close 13 0x6042603140314360613063b9b3a8b395a3956195b36595b6b695
private theorem box27973_3_gram12_checked : box27973_3_gram12.checkToFrom row27973Orientation.signs (fun _ => false) box27973_3_gram10_right = true :=
  Tree.checkToFrom_close_eq box27973_3_gram12_run (by decide +kernel)

def box27973_3_gram10 : Tree 12 := .split 23 0x94a74361619797a494a797a47694439194a797a494a797a494a797a494a797a494a797a494a797a494a797a49431 5 9 (-65027125589274) box27973_3_gram11 box27973_3_gram12
private theorem box27973_3_gram10_checked : box27973_3_gram10.checkToFrom row27973Orientation.signs (fun _ => false) box27973_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box27973_3_gram10_run box27973_3_gram10_left_eq box27973_3_gram10_right_eq box27973_3_gram11_checked box27973_3_gram12_checked

def box27973_3_gram0 : Tree 12 := .split 10 0x32104360924061302130321094bab4a76042b781 1 9 (113982879940022) box27973_3_gram1 box27973_3_gram10
private theorem box27973_3_gram0_checked : box27973_3_gram0.checkToFrom row27973Orientation.signs (fun _ => false) box27973_3_start = true :=
  Tree.checkToFrom_split_eq box27973_3_gram0_run box27973_3_gram0_left_eq box27973_3_gram0_right_eq box27973_3_gram1_checked box27973_3_gram10_checked

def box27973_3 : CoherenceTree 12 := .box box27973_3_gram0

theorem box27973_3_checked : box27973_3.withAngles row27973Pattern row27973Orientation.signs row27973Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27973Pattern) (s := row27973Orientation.signs) (cuts := row27973Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box27973_3_gram0)
    box27973_3_start_eq box27973_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
