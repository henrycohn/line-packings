module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30233Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30233Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30233 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30233_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30233Pattern row30233Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box30233_3_start : Option (Grid 12) := box30233_3_startRows.map Grid.ofRows
private theorem box30233_3_start_eq : (some (angleStart row30233Pattern row30233Cuts (204896190859312, 205265626766245))) = box30233_3_start := by decide +kernel

private def box30233_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_3_start.bind (run row30233Orientation.signs 3 0x87a6a3866072))).map Grid.toRows)
private def box30233_3_gram0_run0 : Option (Grid 12) := box30233_3_gram0_run0Rows.map Grid.ofRows
private theorem box30233_3_gram0_run0_eq : (box30233_3_start.bind (run row30233Orientation.signs 3 0x87a6a3866072)) = box30233_3_gram0_run0 := by decide +kernel

private theorem box30233_3_gram0_run : box30233_3_start.bind (run row30233Orientation.signs 3 0x87a6a3866072) = box30233_3_gram0_run0 :=
  box30233_3_gram0_run0_eq

private def box30233_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_3_gram0_run0 0 0 0 6 (126192800193955) false).map Grid.toRows)
private def box30233_3_gram0_left : Option (Grid 12) := box30233_3_gram0_leftRows.map Grid.ofRows
private theorem box30233_3_gram0_left_eq : splitChild? row30233Orientation.signs box30233_3_gram0_run0 0 0 0 6 (126192800193955) false = box30233_3_gram0_left := by decide +kernel

private def box30233_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_3_gram0_run0 0 0 0 6 (126192800193955) true).map Grid.toRows)
private def box30233_3_gram0_right : Option (Grid 12) := box30233_3_gram0_rightRows.map Grid.ofRows
private theorem box30233_3_gram0_right_eq : splitChild? row30233Orientation.signs box30233_3_gram0_run0 0 0 0 6 (126192800193955) true = box30233_3_gram0_right := by decide +kernel

private def box30233_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_3_gram0_left.bind (run row30233Orientation.signs 32 0xb130b31031b8b3a8a387b08387a2ba81b04140313180813031b8b3a8ba82807281b08270813031b8b3a8a387a286b08387a2ba8280728270813087a28072827087a28072827087a2823082a680a6a086823080a6a072a062a086a083a0638063a3623260))).map Grid.toRows)
private def box30233_3_gram1_run0 : Option (Grid 12) := box30233_3_gram1_run0Rows.map Grid.ofRows
private theorem box30233_3_gram1_run0_eq : (box30233_3_gram0_left.bind (run row30233Orientation.signs 32 0xb130b31031b8b3a8a387b08387a2ba81b04140313180813031b8b3a8ba82807281b08270813031b8b3a8a387a286b08387a2ba8280728270813087a28072827087a28072827087a2823082a680a6a086823080a6a072a062a086a083a0638063a3623260)) = box30233_3_gram1_run0 := by decide +kernel

private def box30233_3_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_3_gram1_run0.bind (run row30233Orientation.signs 18 0xb130b31031b8b3a8a387b08387a2ba81b04140313180813031b8b3a8ba82807281b08270))).map Grid.toRows)
private def box30233_3_gram1_run32 : Option (Grid 12) := box30233_3_gram1_run32Rows.map Grid.ofRows
private theorem box30233_3_gram1_run32_eq : (box30233_3_gram1_run0.bind (run row30233Orientation.signs 18 0xb130b31031b8b3a8a387b08387a2ba81b04140313180813031b8b3a8ba82807281b08270)) = box30233_3_gram1_run32 := by decide +kernel

private theorem box30233_3_gram1_run : box30233_3_gram0_left.bind (run row30233Orientation.signs 50 0xb130b31031b8b3a8a387b08387a2ba81b04140313180813031b8b3a8ba82807281b08270813031b8b3a8a387a286b08387a2ba8280728270813087a28072827087a28072827087a2823082a680a6a086823080a6a072a062a086a083a0638063a3623260) = box30233_3_gram1_run32 :=
  run_from_eq row30233Orientation.signs 32 18 0xb130b31031b8b3a8a387b08387a2ba81b04140313180813031b8b3a8ba82807281b08270813031b8b3a8a387a286b08387a2ba8280728270813087a28072827087a28072827087a2823082a680a6a086823080a6a072a062a086a083a0638063a3623260 box30233_3_gram1_run0_eq (box30233_3_gram1_run32_eq)

def box30233_3_gram1 : Tree 12 := .close 50 0xb130b31031b8b3a8a387b08387a2ba81b04140313180813031b8b3a8ba82807281b08270813031b8b3a8a387a286b08387a2ba8280728270813087a28072827087a28072827087a2823082a680a6a086823080a6a072a062a086a083a0638063a3623260
private theorem box30233_3_gram1_checked : box30233_3_gram1.checkToFrom row30233Orientation.signs (fun _ => false) box30233_3_gram0_left = true :=
  Tree.checkToFrom_close_eq box30233_3_gram1_run (by decide +kernel)

private def box30233_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_3_gram0_right.bind (run row30233Orientation.signs 2 0x32707063))).map Grid.toRows)
private def box30233_3_gram2_run0 : Option (Grid 12) := box30233_3_gram2_run0Rows.map Grid.ofRows
private theorem box30233_3_gram2_run0_eq : (box30233_3_gram0_right.bind (run row30233Orientation.signs 2 0x32707063)) = box30233_3_gram2_run0 := by decide +kernel

private theorem box30233_3_gram2_run : box30233_3_gram0_right.bind (run row30233Orientation.signs 2 0x32707063) = box30233_3_gram2_run0 :=
  box30233_3_gram2_run0_eq

private def box30233_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_3_gram2_run0 0 0 1 3 (77890455955218) false).map Grid.toRows)
private def box30233_3_gram2_left : Option (Grid 12) := box30233_3_gram2_leftRows.map Grid.ofRows
private theorem box30233_3_gram2_left_eq : splitChild? row30233Orientation.signs box30233_3_gram2_run0 0 0 1 3 (77890455955218) false = box30233_3_gram2_left := by decide +kernel

private def box30233_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_3_gram2_run0 0 0 1 3 (77890455955218) true).map Grid.toRows)
private def box30233_3_gram2_right : Option (Grid 12) := box30233_3_gram2_rightRows.map Grid.ofRows
private theorem box30233_3_gram2_right_eq : splitChild? row30233Orientation.signs box30233_3_gram2_run0 0 0 1 3 (77890455955218) true = box30233_3_gram2_right := by decide +kernel

private theorem box30233_3_gram3_run : box30233_3_gram2_left.bind (run row30233Orientation.signs 0 0x0) = box30233_3_gram2_left :=
  run_from_zero row30233Orientation.signs 0 box30233_3_gram2_left

private def box30233_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_3_gram2_left 0 0 0 6 (165729213480100) false).map Grid.toRows)
private def box30233_3_gram3_left : Option (Grid 12) := box30233_3_gram3_leftRows.map Grid.ofRows
private theorem box30233_3_gram3_left_eq : splitChild? row30233Orientation.signs box30233_3_gram2_left 0 0 0 6 (165729213480100) false = box30233_3_gram3_left := by decide +kernel

private def box30233_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_3_gram2_left 0 0 0 6 (165729213480100) true).map Grid.toRows)
private def box30233_3_gram3_right : Option (Grid 12) := box30233_3_gram3_rightRows.map Grid.ofRows
private theorem box30233_3_gram3_right_eq : splitChild? row30233Orientation.signs box30233_3_gram2_left 0 0 0 6 (165729213480100) true = box30233_3_gram3_right := by decide +kernel

private def box30233_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_3_gram3_left.bind (run row30233Orientation.signs 11 0x60a860a780a6706360a2a062a076a0637063a3623260))).map Grid.toRows)
private def box30233_3_gram4_run0 : Option (Grid 12) := box30233_3_gram4_run0Rows.map Grid.ofRows
private theorem box30233_3_gram4_run0_eq : (box30233_3_gram3_left.bind (run row30233Orientation.signs 11 0x60a860a780a6706360a2a062a076a0637063a3623260)) = box30233_3_gram4_run0 := by decide +kernel

private theorem box30233_3_gram4_run : box30233_3_gram3_left.bind (run row30233Orientation.signs 11 0x60a860a780a6706360a2a062a076a0637063a3623260) = box30233_3_gram4_run0 :=
  box30233_3_gram4_run0_eq

def box30233_3_gram4 : Tree 12 := .close 11 0x60a860a780a6706360a2a062a076a0637063a3623260
private theorem box30233_3_gram4_checked : box30233_3_gram4.checkToFrom row30233Orientation.signs (fun _ => false) box30233_3_gram3_left = true :=
  Tree.checkToFrom_close_eq box30233_3_gram4_run (by decide +kernel)

private def box30233_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_3_gram3_right.bind (run row30233Orientation.signs 11 0x7062603272a032a7a073a372a3623270a07670633260))).map Grid.toRows)
private def box30233_3_gram5_run0 : Option (Grid 12) := box30233_3_gram5_run0Rows.map Grid.ofRows
private theorem box30233_3_gram5_run0_eq : (box30233_3_gram3_right.bind (run row30233Orientation.signs 11 0x7062603272a032a7a073a372a3623270a07670633260)) = box30233_3_gram5_run0 := by decide +kernel

private theorem box30233_3_gram5_run : box30233_3_gram3_right.bind (run row30233Orientation.signs 11 0x7062603272a032a7a073a372a3623270a07670633260) = box30233_3_gram5_run0 :=
  box30233_3_gram5_run0_eq

def box30233_3_gram5 : Tree 12 := .close 11 0x7062603272a032a7a073a372a3623270a07670633260
private theorem box30233_3_gram5_checked : box30233_3_gram5.checkToFrom row30233Orientation.signs (fun _ => false) box30233_3_gram3_right = true :=
  Tree.checkToFrom_close_eq box30233_3_gram5_run (by decide +kernel)

def box30233_3_gram3 : Tree 12 := .split 0 0x0 0 6 (165729213480100) box30233_3_gram4 box30233_3_gram5
private theorem box30233_3_gram3_checked : box30233_3_gram3.checkToFrom row30233Orientation.signs (fun _ => false) box30233_3_gram2_left = true :=
  Tree.checkToFrom_split_eq box30233_3_gram3_run box30233_3_gram3_left_eq box30233_3_gram3_right_eq box30233_3_gram4_checked box30233_3_gram5_checked

private def box30233_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_3_gram2_right.bind (run row30233Orientation.signs 22 0x61535310a1525361502121503140613061535361a05140313140613053105062a15240313140652050212130))).map Grid.toRows)
private def box30233_3_gram6_run0 : Option (Grid 12) := box30233_3_gram6_run0Rows.map Grid.ofRows
private theorem box30233_3_gram6_run0_eq : (box30233_3_gram2_right.bind (run row30233Orientation.signs 22 0x61535310a1525361502121503140613061535361a05140313140613053105062a15240313140652050212130)) = box30233_3_gram6_run0 := by decide +kernel

private theorem box30233_3_gram6_run : box30233_3_gram2_right.bind (run row30233Orientation.signs 22 0x61535310a1525361502121503140613061535361a05140313140613053105062a15240313140652050212130) = box30233_3_gram6_run0 :=
  box30233_3_gram6_run0_eq

private def box30233_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_3_gram6_run0 0 0 0 6 (165729213480100) false).map Grid.toRows)
private def box30233_3_gram6_left : Option (Grid 12) := box30233_3_gram6_leftRows.map Grid.ofRows
private theorem box30233_3_gram6_left_eq : splitChild? row30233Orientation.signs box30233_3_gram6_run0 0 0 0 6 (165729213480100) false = box30233_3_gram6_left := by decide +kernel

private def box30233_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_3_gram6_run0 0 0 0 6 (165729213480100) true).map Grid.toRows)
private def box30233_3_gram6_right : Option (Grid 12) := box30233_3_gram6_rightRows.map Grid.ofRows
private theorem box30233_3_gram6_right_eq : splitChild? row30233Orientation.signs box30233_3_gram6_run0 0 0 0 6 (165729213480100) true = box30233_3_gram6_right := by decide +kernel

private def box30233_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_3_gram6_left.bind (run row30233Orientation.signs 13 0x6320321060a721a6a16370636153a372a362a062536132606130))).map Grid.toRows)
private def box30233_3_gram7_run0 : Option (Grid 12) := box30233_3_gram7_run0Rows.map Grid.ofRows
private theorem box30233_3_gram7_run0_eq : (box30233_3_gram6_left.bind (run row30233Orientation.signs 13 0x6320321060a721a6a16370636153a372a362a062536132606130)) = box30233_3_gram7_run0 := by decide +kernel

private theorem box30233_3_gram7_run : box30233_3_gram6_left.bind (run row30233Orientation.signs 13 0x6320321060a721a6a16370636153a372a362a062536132606130) = box30233_3_gram7_run0 :=
  box30233_3_gram7_run0_eq

def box30233_3_gram7 : Tree 12 := .close 13 0x6320321060a721a6a16370636153a372a362a062536132606130
private theorem box30233_3_gram7_checked : box30233_3_gram7.checkToFrom row30233Orientation.signs (fun _ => false) box30233_3_gram6_left = true :=
  Tree.checkToFrom_close_eq box30233_3_gram7_run (by decide +kernel)

private def box30233_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_3_gram6_right.bind (run row30233Orientation.signs 14 0x20a6a673a073706360a2a372a362a0513270a0767063506232606520))).map Grid.toRows)
private def box30233_3_gram8_run0 : Option (Grid 12) := box30233_3_gram8_run0Rows.map Grid.ofRows
private theorem box30233_3_gram8_run0_eq : (box30233_3_gram6_right.bind (run row30233Orientation.signs 14 0x20a6a673a073706360a2a372a362a0513270a0767063506232606520)) = box30233_3_gram8_run0 := by decide +kernel

private theorem box30233_3_gram8_run : box30233_3_gram6_right.bind (run row30233Orientation.signs 14 0x20a6a673a073706360a2a372a362a0513270a0767063506232606520) = box30233_3_gram8_run0 :=
  box30233_3_gram8_run0_eq

def box30233_3_gram8 : Tree 12 := .close 14 0x20a6a673a073706360a2a372a362a0513270a0767063506232606520
private theorem box30233_3_gram8_checked : box30233_3_gram8.checkToFrom row30233Orientation.signs (fun _ => false) box30233_3_gram6_right = true :=
  Tree.checkToFrom_close_eq box30233_3_gram8_run (by decide +kernel)

def box30233_3_gram6 : Tree 12 := .split 22 0x61535310a1525361502121503140613061535361a05140313140613053105062a15240313140652050212130 0 6 (165729213480100) box30233_3_gram7 box30233_3_gram8
private theorem box30233_3_gram6_checked : box30233_3_gram6.checkToFrom row30233Orientation.signs (fun _ => false) box30233_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box30233_3_gram6_run box30233_3_gram6_left_eq box30233_3_gram6_right_eq box30233_3_gram7_checked box30233_3_gram8_checked

def box30233_3_gram2 : Tree 12 := .split 2 0x32707063 1 3 (77890455955218) box30233_3_gram3 box30233_3_gram6
private theorem box30233_3_gram2_checked : box30233_3_gram2.checkToFrom row30233Orientation.signs (fun _ => false) box30233_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box30233_3_gram2_run box30233_3_gram2_left_eq box30233_3_gram2_right_eq box30233_3_gram3_checked box30233_3_gram6_checked

def box30233_3_gram0 : Tree 12 := .split 3 0x87a6a3866072 0 6 (126192800193955) box30233_3_gram1 box30233_3_gram2
private theorem box30233_3_gram0_checked : box30233_3_gram0.checkToFrom row30233Orientation.signs (fun _ => false) box30233_3_start = true :=
  Tree.checkToFrom_split_eq box30233_3_gram0_run box30233_3_gram0_left_eq box30233_3_gram0_right_eq box30233_3_gram1_checked box30233_3_gram2_checked

def box30233_3 : CoherenceTree 12 := .box box30233_3_gram0

theorem box30233_3_checked : box30233_3.withAngles row30233Pattern row30233Orientation.signs row30233Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30233Pattern) (s := row30233Orientation.signs) (cuts := row30233Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box30233_3_gram0)
    box30233_3_start_eq box30233_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
