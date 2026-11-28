module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11105Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11105Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11105 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11105_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11105Pattern row11105Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box11105_14_start : Option (Grid 12) := box11105_14_startRows.map Grid.ofRows
private theorem box11105_14_start_eq : (some (angleStart row11105Pattern row11105Cuts (208959985835573, 209329421742506))) = box11105_14_start := by decide +kernel

private def box11105_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_14_start.bind (run row11105Orientation.signs 10 0xa3b7b3a72140a3b7b3a7402197baa3b797a4a674))).map Grid.toRows)
private def box11105_14_gram0_run0 : Option (Grid 12) := box11105_14_gram0_run0Rows.map Grid.ofRows
private theorem box11105_14_gram0_run0_eq : (box11105_14_start.bind (run row11105Orientation.signs 10 0xa3b7b3a72140a3b7b3a7402197baa3b797a4a674)) = box11105_14_gram0_run0 := by decide +kernel

private theorem box11105_14_gram0_run : box11105_14_start.bind (run row11105Orientation.signs 10 0xa3b7b3a72140a3b7b3a7402197baa3b797a4a674) = box11105_14_gram0_run0 :=
  box11105_14_gram0_run0_eq

private def box11105_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_14_gram0_run0 0 0 4 5 (115734377894740) false).map Grid.toRows)
private def box11105_14_gram0_left : Option (Grid 12) := box11105_14_gram0_leftRows.map Grid.ofRows
private theorem box11105_14_gram0_left_eq : splitChild? row11105Orientation.signs box11105_14_gram0_run0 0 0 4 5 (115734377894740) false = box11105_14_gram0_left := by decide +kernel

private def box11105_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_14_gram0_run0 0 0 4 5 (115734377894740) true).map Grid.toRows)
private def box11105_14_gram0_right : Option (Grid 12) := box11105_14_gram0_rightRows.map Grid.ofRows
private theorem box11105_14_gram0_right_eq : splitChild? row11105Orientation.signs box11105_14_gram0_run0 0 0 4 5 (115734377894740) true = box11105_14_gram0_right := by decide +kernel

private def box11105_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_14_gram0_left.bind (run row11105Orientation.signs 1 0x76ba))).map Grid.toRows)
private def box11105_14_gram1_run0 : Option (Grid 12) := box11105_14_gram1_run0Rows.map Grid.ofRows
private theorem box11105_14_gram1_run0_eq : (box11105_14_gram0_left.bind (run row11105Orientation.signs 1 0x76ba)) = box11105_14_gram1_run0 := by decide +kernel

private theorem box11105_14_gram1_run : box11105_14_gram0_left.bind (run row11105Orientation.signs 1 0x76ba) = box11105_14_gram1_run0 :=
  box11105_14_gram1_run0_eq

private def box11105_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_14_gram1_run0 0 0 6 10 (-120337813672801) false).map Grid.toRows)
private def box11105_14_gram1_left : Option (Grid 12) := box11105_14_gram1_leftRows.map Grid.ofRows
private theorem box11105_14_gram1_left_eq : splitChild? row11105Orientation.signs box11105_14_gram1_run0 0 0 6 10 (-120337813672801) false = box11105_14_gram1_left := by decide +kernel

private def box11105_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_14_gram1_run0 0 0 6 10 (-120337813672801) true).map Grid.toRows)
private def box11105_14_gram1_right : Option (Grid 12) := box11105_14_gram1_rightRows.map Grid.ofRows
private theorem box11105_14_gram1_right_eq : splitChild? row11105Orientation.signs box11105_14_gram1_run0 0 0 6 10 (-120337813672801) true = box11105_14_gram1_right := by decide +kernel

private def box11105_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_14_gram1_left.bind (run row11105Orientation.signs 5 0xa7b676baa6b776baa6b7))).map Grid.toRows)
private def box11105_14_gram2_run0 : Option (Grid 12) := box11105_14_gram2_run0Rows.map Grid.ofRows
private theorem box11105_14_gram2_run0_eq : (box11105_14_gram1_left.bind (run row11105Orientation.signs 5 0xa7b676baa6b776baa6b7)) = box11105_14_gram2_run0 := by decide +kernel

private theorem box11105_14_gram2_run : box11105_14_gram1_left.bind (run row11105Orientation.signs 5 0xa7b676baa6b776baa6b7) = box11105_14_gram2_run0 :=
  box11105_14_gram2_run0_eq

def box11105_14_gram2 : Tree 12 := .close 5 0xa7b676baa6b776baa6b7
private theorem box11105_14_gram2_checked : box11105_14_gram2.checkToFrom row11105Orientation.signs (fun _ => false) box11105_14_gram1_left = true :=
  Tree.checkToFrom_close_eq box11105_14_gram2_run (by decide +kernel)

private theorem box11105_14_gram3_run : box11105_14_gram1_right.bind (run row11105Orientation.signs 0 0x0) = box11105_14_gram1_right :=
  run_from_zero row11105Orientation.signs 0 box11105_14_gram1_right

private def box11105_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_14_gram1_right 0 0 4 5 (74225948362707) false).map Grid.toRows)
private def box11105_14_gram3_left : Option (Grid 12) := box11105_14_gram3_leftRows.map Grid.ofRows
private theorem box11105_14_gram3_left_eq : splitChild? row11105Orientation.signs box11105_14_gram1_right 0 0 4 5 (74225948362707) false = box11105_14_gram3_left := by decide +kernel

private def box11105_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_14_gram1_right 0 0 4 5 (74225948362707) true).map Grid.toRows)
private def box11105_14_gram3_right : Option (Grid 12) := box11105_14_gram3_rightRows.map Grid.ofRows
private theorem box11105_14_gram3_right_eq : splitChild? row11105Orientation.signs box11105_14_gram1_right 0 0 4 5 (74225948362707) true = box11105_14_gram3_right := by decide +kernel

private theorem box11105_14_gram4_run : box11105_14_gram3_left.bind (run row11105Orientation.signs 0 0x0) = box11105_14_gram3_left :=
  run_from_zero row11105Orientation.signs 0 box11105_14_gram3_left

private def box11105_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_14_gram3_left 0 0 6 10 (-88769210140326) false).map Grid.toRows)
private def box11105_14_gram4_left : Option (Grid 12) := box11105_14_gram4_leftRows.map Grid.ofRows
private theorem box11105_14_gram4_left_eq : splitChild? row11105Orientation.signs box11105_14_gram3_left 0 0 6 10 (-88769210140326) false = box11105_14_gram4_left := by decide +kernel

private def box11105_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_14_gram3_left 0 0 6 10 (-88769210140326) true).map Grid.toRows)
private def box11105_14_gram4_right : Option (Grid 12) := box11105_14_gram4_rightRows.map Grid.ofRows
private theorem box11105_14_gram4_right_eq : splitChild? row11105Orientation.signs box11105_14_gram3_left 0 0 6 10 (-88769210140326) true = box11105_14_gram4_right := by decide +kernel

private def box11105_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_14_gram4_left.bind (run row11105Orientation.signs 1 0x76ba))).map Grid.toRows)
private def box11105_14_gram5_run0 : Option (Grid 12) := box11105_14_gram5_run0Rows.map Grid.ofRows
private theorem box11105_14_gram5_run0_eq : (box11105_14_gram4_left.bind (run row11105Orientation.signs 1 0x76ba)) = box11105_14_gram5_run0 := by decide +kernel

private theorem box11105_14_gram5_run : box11105_14_gram4_left.bind (run row11105Orientation.signs 1 0x76ba) = box11105_14_gram5_run0 :=
  box11105_14_gram5_run0_eq

private def box11105_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_14_gram5_run0 0 0 4 5 (53471733596690) false).map Grid.toRows)
private def box11105_14_gram5_left : Option (Grid 12) := box11105_14_gram5_leftRows.map Grid.ofRows
private theorem box11105_14_gram5_left_eq : splitChild? row11105Orientation.signs box11105_14_gram5_run0 0 0 4 5 (53471733596690) false = box11105_14_gram5_left := by decide +kernel

private def box11105_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_14_gram5_run0 0 0 4 5 (53471733596690) true).map Grid.toRows)
private def box11105_14_gram5_right : Option (Grid 12) := box11105_14_gram5_rightRows.map Grid.ofRows
private theorem box11105_14_gram5_right_eq : splitChild? row11105Orientation.signs box11105_14_gram5_run0 0 0 4 5 (53471733596690) true = box11105_14_gram5_right := by decide +kernel

private def box11105_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_14_gram5_left.bind (run row11105Orientation.signs 4 0xb4a572a575a4a254))).map Grid.toRows)
private def box11105_14_gram6_run0 : Option (Grid 12) := box11105_14_gram6_run0Rows.map Grid.ofRows
private theorem box11105_14_gram6_run0_eq : (box11105_14_gram5_left.bind (run row11105Orientation.signs 4 0xb4a572a575a4a254)) = box11105_14_gram6_run0 := by decide +kernel

private theorem box11105_14_gram6_run : box11105_14_gram5_left.bind (run row11105Orientation.signs 4 0xb4a572a575a4a254) = box11105_14_gram6_run0 :=
  box11105_14_gram6_run0_eq

private def box11105_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_14_gram6_run0 0 0 6 10 (-104553511906564) false).map Grid.toRows)
private def box11105_14_gram6_left : Option (Grid 12) := box11105_14_gram6_leftRows.map Grid.ofRows
private theorem box11105_14_gram6_left_eq : splitChild? row11105Orientation.signs box11105_14_gram6_run0 0 0 6 10 (-104553511906564) false = box11105_14_gram6_left := by decide +kernel

private def box11105_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_14_gram6_run0 0 0 6 10 (-104553511906564) true).map Grid.toRows)
private def box11105_14_gram6_right : Option (Grid 12) := box11105_14_gram6_rightRows.map Grid.ofRows
private theorem box11105_14_gram6_right_eq : splitChild? row11105Orientation.signs box11105_14_gram6_run0 0 0 6 10 (-104553511906564) true = box11105_14_gram6_right := by decide +kernel

private def box11105_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_14_gram6_left.bind (run row11105Orientation.signs 20 0x978595a4a9649764875376ba95ba5398a6b7b5a753a775a49374976476ba74bab9a6b4a695a4a964))).map Grid.toRows)
private def box11105_14_gram7_run0 : Option (Grid 12) := box11105_14_gram7_run0Rows.map Grid.ofRows
private theorem box11105_14_gram7_run0_eq : (box11105_14_gram6_left.bind (run row11105Orientation.signs 20 0x978595a4a9649764875376ba95ba5398a6b7b5a753a775a49374976476ba74bab9a6b4a695a4a964)) = box11105_14_gram7_run0 := by decide +kernel

private theorem box11105_14_gram7_run : box11105_14_gram6_left.bind (run row11105Orientation.signs 20 0x978595a4a9649764875376ba95ba5398a6b7b5a753a775a49374976476ba74bab9a6b4a695a4a964) = box11105_14_gram7_run0 :=
  box11105_14_gram7_run0_eq

def box11105_14_gram7 : Tree 12 := .close 20 0x978595a4a9649764875376ba95ba5398a6b7b5a753a775a49374976476ba74bab9a6b4a695a4a964
private theorem box11105_14_gram7_checked : box11105_14_gram7.checkToFrom row11105Orientation.signs (fun _ => false) box11105_14_gram6_left = true :=
  Tree.checkToFrom_close_eq box11105_14_gram7_run (by decide +kernel)

private def box11105_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_14_gram6_right.bind (run row11105Orientation.signs 23 0x9783875393ba5398b3a793a6a3766372321021767254213032104276217675a497ba76ba74bab4a695a4a9647254))).map Grid.toRows)
private def box11105_14_gram8_run0 : Option (Grid 12) := box11105_14_gram8_run0Rows.map Grid.ofRows
private theorem box11105_14_gram8_run0_eq : (box11105_14_gram6_right.bind (run row11105Orientation.signs 23 0x9783875393ba5398b3a793a6a3766372321021767254213032104276217675a497ba76ba74bab4a695a4a9647254)) = box11105_14_gram8_run0 := by decide +kernel

private theorem box11105_14_gram8_run : box11105_14_gram6_right.bind (run row11105Orientation.signs 23 0x9783875393ba5398b3a793a6a3766372321021767254213032104276217675a497ba76ba74bab4a695a4a9647254) = box11105_14_gram8_run0 :=
  box11105_14_gram8_run0_eq

def box11105_14_gram8 : Tree 12 := .close 23 0x9783875393ba5398b3a793a6a3766372321021767254213032104276217675a497ba76ba74bab4a695a4a9647254
private theorem box11105_14_gram8_checked : box11105_14_gram8.checkToFrom row11105Orientation.signs (fun _ => false) box11105_14_gram6_right = true :=
  Tree.checkToFrom_close_eq box11105_14_gram8_run (by decide +kernel)

def box11105_14_gram6 : Tree 12 := .split 4 0xb4a572a575a4a254 6 10 (-104553511906564) box11105_14_gram7 box11105_14_gram8
private theorem box11105_14_gram6_checked : box11105_14_gram6.checkToFrom row11105Orientation.signs (fun _ => false) box11105_14_gram5_left = true :=
  Tree.checkToFrom_split_eq box11105_14_gram6_run box11105_14_gram6_left_eq box11105_14_gram6_right_eq box11105_14_gram7_checked box11105_14_gram8_checked

private def box11105_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_14_gram5_right.bind (run row11105Orientation.signs 3 0x72a575a4a254))).map Grid.toRows)
private def box11105_14_gram9_run0 : Option (Grid 12) := box11105_14_gram9_run0Rows.map Grid.ofRows
private theorem box11105_14_gram9_run0_eq : (box11105_14_gram5_right.bind (run row11105Orientation.signs 3 0x72a575a4a254)) = box11105_14_gram9_run0 := by decide +kernel

private theorem box11105_14_gram9_run : box11105_14_gram5_right.bind (run row11105Orientation.signs 3 0x72a575a4a254) = box11105_14_gram9_run0 :=
  box11105_14_gram9_run0_eq

private def box11105_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_14_gram9_run0 0 0 6 10 (-104553511906564) false).map Grid.toRows)
private def box11105_14_gram9_left : Option (Grid 12) := box11105_14_gram9_leftRows.map Grid.ofRows
private theorem box11105_14_gram9_left_eq : splitChild? row11105Orientation.signs box11105_14_gram9_run0 0 0 6 10 (-104553511906564) false = box11105_14_gram9_left := by decide +kernel

private def box11105_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_14_gram9_run0 0 0 6 10 (-104553511906564) true).map Grid.toRows)
private def box11105_14_gram9_right : Option (Grid 12) := box11105_14_gram9_rightRows.map Grid.ofRows
private theorem box11105_14_gram9_right_eq : splitChild? row11105Orientation.signs box11105_14_gram9_run0 0 0 6 10 (-104553511906564) true = box11105_14_gram9_right := by decide +kernel

private def box11105_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_14_gram9_left.bind (run row11105Orientation.signs 32 0xa67363212130321076ba63bab3a963a9a6b7b3a7a376217661747254637272612130321076ba74ba93baa6b763b7b3a7b4a6a3764276217672542130321076baa6b763b772a6427621766174725476ba74bab4a672a6a96463a2))).map Grid.toRows)
private def box11105_14_gram10_run0 : Option (Grid 12) := box11105_14_gram10_run0Rows.map Grid.ofRows
private theorem box11105_14_gram10_run0_eq : (box11105_14_gram9_left.bind (run row11105Orientation.signs 32 0xa67363212130321076ba63bab3a963a9a6b7b3a7a376217661747254637272612130321076ba74ba93baa6b763b7b3a7b4a6a3764276217672542130321076baa6b763b772a6427621766174725476ba74bab4a672a6a96463a2)) = box11105_14_gram10_run0 := by decide +kernel

private def box11105_14_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_14_gram10_run0.bind (run row11105Orientation.signs 13 0xa67363212130321076ba63bab3a963a9a6b7b3a7a37621766174))).map Grid.toRows)
private def box11105_14_gram10_run32 : Option (Grid 12) := box11105_14_gram10_run32Rows.map Grid.ofRows
private theorem box11105_14_gram10_run32_eq : (box11105_14_gram10_run0.bind (run row11105Orientation.signs 13 0xa67363212130321076ba63bab3a963a9a6b7b3a7a37621766174)) = box11105_14_gram10_run32 := by decide +kernel

private theorem box11105_14_gram10_run : box11105_14_gram9_left.bind (run row11105Orientation.signs 45 0xa67363212130321076ba63bab3a963a9a6b7b3a7a376217661747254637272612130321076ba74ba93baa6b763b7b3a7b4a6a3764276217672542130321076baa6b763b772a6427621766174725476ba74bab4a672a6a96463a2) = box11105_14_gram10_run32 :=
  run_from_eq row11105Orientation.signs 32 13 0xa67363212130321076ba63bab3a963a9a6b7b3a7a376217661747254637272612130321076ba74ba93baa6b763b7b3a7b4a6a3764276217672542130321076baa6b763b772a6427621766174725476ba74bab4a672a6a96463a2 box11105_14_gram10_run0_eq (box11105_14_gram10_run32_eq)

def box11105_14_gram10 : Tree 12 := .close 45 0xa67363212130321076ba63bab3a963a9a6b7b3a7a376217661747254637272612130321076ba74ba93baa6b763b7b3a7b4a6a3764276217672542130321076baa6b763b772a6427621766174725476ba74bab4a672a6a96463a2
private theorem box11105_14_gram10_checked : box11105_14_gram10.checkToFrom row11105Orientation.signs (fun _ => false) box11105_14_gram9_left = true :=
  Tree.checkToFrom_close_eq box11105_14_gram10_run (by decide +kernel)

private def box11105_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_14_gram9_right.bind (run row11105Orientation.signs 10 0x427672544276725472a697ba76ba74bab4a6a964))).map Grid.toRows)
private def box11105_14_gram11_run0 : Option (Grid 12) := box11105_14_gram11_run0Rows.map Grid.ofRows
private theorem box11105_14_gram11_run0_eq : (box11105_14_gram9_right.bind (run row11105Orientation.signs 10 0x427672544276725472a697ba76ba74bab4a6a964)) = box11105_14_gram11_run0 := by decide +kernel

private theorem box11105_14_gram11_run : box11105_14_gram9_right.bind (run row11105Orientation.signs 10 0x427672544276725472a697ba76ba74bab4a6a964) = box11105_14_gram11_run0 :=
  box11105_14_gram11_run0_eq

private def box11105_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_14_gram11_run0 0 0 4 5 (63848840979698) false).map Grid.toRows)
private def box11105_14_gram11_left : Option (Grid 12) := box11105_14_gram11_leftRows.map Grid.ofRows
private theorem box11105_14_gram11_left_eq : splitChild? row11105Orientation.signs box11105_14_gram11_run0 0 0 4 5 (63848840979698) false = box11105_14_gram11_left := by decide +kernel

private def box11105_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_14_gram11_run0 0 0 4 5 (63848840979698) true).map Grid.toRows)
private def box11105_14_gram11_right : Option (Grid 12) := box11105_14_gram11_rightRows.map Grid.ofRows
private theorem box11105_14_gram11_right_eq : splitChild? row11105Orientation.signs box11105_14_gram11_run0 0 0 4 5 (63848840979698) true = box11105_14_gram11_right := by decide +kernel

private def box11105_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_14_gram11_left.bind (run row11105Orientation.signs 27 0x9783875393bab3a95398b3a7a37272612130321093bab3a772a62176a254a3722130321072a642762176a2547254427695a475a47254))).map Grid.toRows)
private def box11105_14_gram12_run0 : Option (Grid 12) := box11105_14_gram12_run0Rows.map Grid.ofRows
private theorem box11105_14_gram12_run0_eq : (box11105_14_gram11_left.bind (run row11105Orientation.signs 27 0x9783875393bab3a95398b3a7a37272612130321093bab3a772a62176a254a3722130321072a642762176a2547254427695a475a47254)) = box11105_14_gram12_run0 := by decide +kernel

private theorem box11105_14_gram12_run : box11105_14_gram11_left.bind (run row11105Orientation.signs 27 0x9783875393bab3a95398b3a7a37272612130321093bab3a772a62176a254a3722130321072a642762176a2547254427695a475a47254) = box11105_14_gram12_run0 :=
  box11105_14_gram12_run0_eq

def box11105_14_gram12 : Tree 12 := .close 27 0x9783875393bab3a95398b3a7a37272612130321093bab3a772a62176a254a3722130321072a642762176a2547254427695a475a47254
private theorem box11105_14_gram12_checked : box11105_14_gram12.checkToFrom row11105Orientation.signs (fun _ => false) box11105_14_gram11_left = true :=
  Tree.checkToFrom_close_eq box11105_14_gram12_run (by decide +kernel)

private def box11105_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_14_gram11_right.bind (run row11105Orientation.signs 21 0x9783875393ba5398b3a793a2a37272612130321092a672a62176a25442b6b2a672a695a475a4b254a254))).map Grid.toRows)
private def box11105_14_gram13_run0 : Option (Grid 12) := box11105_14_gram13_run0Rows.map Grid.ofRows
private theorem box11105_14_gram13_run0_eq : (box11105_14_gram11_right.bind (run row11105Orientation.signs 21 0x9783875393ba5398b3a793a2a37272612130321092a672a62176a25442b6b2a672a695a475a4b254a254)) = box11105_14_gram13_run0 := by decide +kernel

private theorem box11105_14_gram13_run : box11105_14_gram11_right.bind (run row11105Orientation.signs 21 0x9783875393ba5398b3a793a2a37272612130321092a672a62176a25442b6b2a672a695a475a4b254a254) = box11105_14_gram13_run0 :=
  box11105_14_gram13_run0_eq

def box11105_14_gram13 : Tree 12 := .close 21 0x9783875393ba5398b3a793a2a37272612130321092a672a62176a25442b6b2a672a695a475a4b254a254
private theorem box11105_14_gram13_checked : box11105_14_gram13.checkToFrom row11105Orientation.signs (fun _ => false) box11105_14_gram11_right = true :=
  Tree.checkToFrom_close_eq box11105_14_gram13_run (by decide +kernel)

def box11105_14_gram11 : Tree 12 := .split 10 0x427672544276725472a697ba76ba74bab4a6a964 4 5 (63848840979698) box11105_14_gram12 box11105_14_gram13
private theorem box11105_14_gram11_checked : box11105_14_gram11.checkToFrom row11105Orientation.signs (fun _ => false) box11105_14_gram9_right = true :=
  Tree.checkToFrom_split_eq box11105_14_gram11_run box11105_14_gram11_left_eq box11105_14_gram11_right_eq box11105_14_gram12_checked box11105_14_gram13_checked

def box11105_14_gram9 : Tree 12 := .split 3 0x72a575a4a254 6 10 (-104553511906564) box11105_14_gram10 box11105_14_gram11
private theorem box11105_14_gram9_checked : box11105_14_gram9.checkToFrom row11105Orientation.signs (fun _ => false) box11105_14_gram5_right = true :=
  Tree.checkToFrom_split_eq box11105_14_gram9_run box11105_14_gram9_left_eq box11105_14_gram9_right_eq box11105_14_gram10_checked box11105_14_gram11_checked

def box11105_14_gram5 : Tree 12 := .split 1 0x76ba 4 5 (53471733596690) box11105_14_gram6 box11105_14_gram9
private theorem box11105_14_gram5_checked : box11105_14_gram5.checkToFrom row11105Orientation.signs (fun _ => false) box11105_14_gram4_left = true :=
  Tree.checkToFrom_split_eq box11105_14_gram5_run box11105_14_gram5_left_eq box11105_14_gram5_right_eq box11105_14_gram6_checked box11105_14_gram9_checked

private def box11105_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_14_gram4_right.bind (run row11105Orientation.signs 9 0x74ba72b6b4a6a674b254a04174bab4a6a164))).map Grid.toRows)
private def box11105_14_gram14_run0 : Option (Grid 12) := box11105_14_gram14_run0Rows.map Grid.ofRows
private theorem box11105_14_gram14_run0_eq : (box11105_14_gram4_right.bind (run row11105Orientation.signs 9 0x74ba72b6b4a6a674b254a04174bab4a6a164)) = box11105_14_gram14_run0 := by decide +kernel

private theorem box11105_14_gram14_run : box11105_14_gram4_right.bind (run row11105Orientation.signs 9 0x74ba72b6b4a6a674b254a04174bab4a6a164) = box11105_14_gram14_run0 :=
  box11105_14_gram14_run0_eq

private def box11105_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_14_gram14_run0 0 0 4 5 (53471733596690) false).map Grid.toRows)
private def box11105_14_gram14_left : Option (Grid 12) := box11105_14_gram14_leftRows.map Grid.ofRows
private theorem box11105_14_gram14_left_eq : splitChild? row11105Orientation.signs box11105_14_gram14_run0 0 0 4 5 (53471733596690) false = box11105_14_gram14_left := by decide +kernel

private def box11105_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_14_gram14_run0 0 0 4 5 (53471733596690) true).map Grid.toRows)
private def box11105_14_gram14_right : Option (Grid 12) := box11105_14_gram14_rightRows.map Grid.ofRows
private theorem box11105_14_gram14_right_eq : splitChild? row11105Orientation.signs box11105_14_gram14_run0 0 0 4 5 (53471733596690) true = box11105_14_gram14_right := by decide +kernel

private def box11105_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_14_gram14_left.bind (run row11105Orientation.signs 1 0x75a4))).map Grid.toRows)
private def box11105_14_gram15_run0 : Option (Grid 12) := box11105_14_gram15_run0Rows.map Grid.ofRows
private theorem box11105_14_gram15_run0_eq : (box11105_14_gram14_left.bind (run row11105Orientation.signs 1 0x75a4)) = box11105_14_gram15_run0 := by decide +kernel

private theorem box11105_14_gram15_run : box11105_14_gram14_left.bind (run row11105Orientation.signs 1 0x75a4) = box11105_14_gram15_run0 :=
  box11105_14_gram15_run0_eq

private def box11105_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_14_gram15_run0 0 0 6 10 (-75915374084328) false).map Grid.toRows)
private def box11105_14_gram15_left : Option (Grid 12) := box11105_14_gram15_leftRows.map Grid.ofRows
private theorem box11105_14_gram15_left_eq : splitChild? row11105Orientation.signs box11105_14_gram15_run0 0 0 6 10 (-75915374084328) false = box11105_14_gram15_left := by decide +kernel

private def box11105_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_14_gram15_run0 0 0 6 10 (-75915374084328) true).map Grid.toRows)
private def box11105_14_gram15_right : Option (Grid 12) := box11105_14_gram15_rightRows.map Grid.ofRows
private theorem box11105_14_gram15_right_eq : splitChild? row11105Orientation.signs box11105_14_gram15_run0 0 0 6 10 (-75915374084328) true = box11105_14_gram15_right := by decide +kernel

private def box11105_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_14_gram15_left.bind (run row11105Orientation.signs 22 0x9783875393ba5398b3a793a6a3766372726121303210217672542130321042762176725497ba76ba95a4a964))).map Grid.toRows)
private def box11105_14_gram16_run0 : Option (Grid 12) := box11105_14_gram16_run0Rows.map Grid.ofRows
private theorem box11105_14_gram16_run0_eq : (box11105_14_gram15_left.bind (run row11105Orientation.signs 22 0x9783875393ba5398b3a793a6a3766372726121303210217672542130321042762176725497ba76ba95a4a964)) = box11105_14_gram16_run0 := by decide +kernel

private theorem box11105_14_gram16_run : box11105_14_gram15_left.bind (run row11105Orientation.signs 22 0x9783875393ba5398b3a793a6a3766372726121303210217672542130321042762176725497ba76ba95a4a964) = box11105_14_gram16_run0 :=
  box11105_14_gram16_run0_eq

def box11105_14_gram16 : Tree 12 := .close 22 0x9783875393ba5398b3a793a6a3766372726121303210217672542130321042762176725497ba76ba95a4a964
private theorem box11105_14_gram16_checked : box11105_14_gram16.checkToFrom row11105Orientation.signs (fun _ => false) box11105_14_gram15_left = true :=
  Tree.checkToFrom_close_eq box11105_14_gram16_run (by decide +kernel)

private def box11105_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_14_gram15_right.bind (run row11105Orientation.signs 17 0x9783875393bab3a95398b3a7b9a6a37695a493749764637263b7a9b674a676a47254))).map Grid.toRows)
private def box11105_14_gram17_run0 : Option (Grid 12) := box11105_14_gram17_run0Rows.map Grid.ofRows
private theorem box11105_14_gram17_run0_eq : (box11105_14_gram15_right.bind (run row11105Orientation.signs 17 0x9783875393bab3a95398b3a7b9a6a37695a493749764637263b7a9b674a676a47254)) = box11105_14_gram17_run0 := by decide +kernel

private theorem box11105_14_gram17_run : box11105_14_gram15_right.bind (run row11105Orientation.signs 17 0x9783875393bab3a95398b3a7b9a6a37695a493749764637263b7a9b674a676a47254) = box11105_14_gram17_run0 :=
  box11105_14_gram17_run0_eq

def box11105_14_gram17 : Tree 12 := .close 17 0x9783875393bab3a95398b3a7b9a6a37695a493749764637263b7a9b674a676a47254
private theorem box11105_14_gram17_checked : box11105_14_gram17.checkToFrom row11105Orientation.signs (fun _ => false) box11105_14_gram15_right = true :=
  Tree.checkToFrom_close_eq box11105_14_gram17_run (by decide +kernel)

def box11105_14_gram15 : Tree 12 := .split 1 0x75a4 6 10 (-75915374084328) box11105_14_gram16 box11105_14_gram17
private theorem box11105_14_gram15_checked : box11105_14_gram15.checkToFrom row11105Orientation.signs (fun _ => false) box11105_14_gram14_left = true :=
  Tree.checkToFrom_split_eq box11105_14_gram15_run box11105_14_gram15_left_eq box11105_14_gram15_right_eq box11105_14_gram16_checked box11105_14_gram17_checked

private def box11105_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_14_gram14_right.bind (run row11105Orientation.signs 4 0x725475a4a2545342))).map Grid.toRows)
private def box11105_14_gram18_run0 : Option (Grid 12) := box11105_14_gram18_run0Rows.map Grid.ofRows
private theorem box11105_14_gram18_run0_eq : (box11105_14_gram14_right.bind (run row11105Orientation.signs 4 0x725475a4a2545342)) = box11105_14_gram18_run0 := by decide +kernel

private theorem box11105_14_gram18_run : box11105_14_gram14_right.bind (run row11105Orientation.signs 4 0x725475a4a2545342) = box11105_14_gram18_run0 :=
  box11105_14_gram18_run0_eq

private def box11105_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_14_gram18_run0 0 0 6 10 (-75915374084328) false).map Grid.toRows)
private def box11105_14_gram18_left : Option (Grid 12) := box11105_14_gram18_leftRows.map Grid.ofRows
private theorem box11105_14_gram18_left_eq : splitChild? row11105Orientation.signs box11105_14_gram18_run0 0 0 6 10 (-75915374084328) false = box11105_14_gram18_left := by decide +kernel

private def box11105_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_14_gram18_run0 0 0 6 10 (-75915374084328) true).map Grid.toRows)
private def box11105_14_gram18_right : Option (Grid 12) := box11105_14_gram18_rightRows.map Grid.ofRows
private theorem box11105_14_gram18_right_eq : splitChild? row11105Orientation.signs box11105_14_gram18_run0 0 0 6 10 (-75915374084328) true = box11105_14_gram18_right := by decide +kernel

private def box11105_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_14_gram18_left.bind (run row11105Orientation.signs 32 0x98738790874093ba84a97098b3a7a3769042703272619041403143212130321063a9a376427621766394927390a2637243729342a0324321321092a672a6a2544372213032104276217697a672a6907497ba76baa964))).map Grid.toRows)
private def box11105_14_gram19_run0 : Option (Grid 12) := box11105_14_gram19_run0Rows.map Grid.ofRows
private theorem box11105_14_gram19_run0_eq : (box11105_14_gram18_left.bind (run row11105Orientation.signs 32 0x98738790874093ba84a97098b3a7a3769042703272619041403143212130321063a9a376427621766394927390a2637243729342a0324321321092a672a6a2544372213032104276217697a672a6907497ba76baa964)) = box11105_14_gram19_run0 := by decide +kernel

private def box11105_14_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_14_gram19_run0.bind (run row11105Orientation.signs 11 0x98738790874093ba84a97098b3a7a376904270327261))).map Grid.toRows)
private def box11105_14_gram19_run32 : Option (Grid 12) := box11105_14_gram19_run32Rows.map Grid.ofRows
private theorem box11105_14_gram19_run32_eq : (box11105_14_gram19_run0.bind (run row11105Orientation.signs 11 0x98738790874093ba84a97098b3a7a376904270327261)) = box11105_14_gram19_run32 := by decide +kernel

private theorem box11105_14_gram19_run : box11105_14_gram18_left.bind (run row11105Orientation.signs 43 0x98738790874093ba84a97098b3a7a3769042703272619041403143212130321063a9a376427621766394927390a2637243729342a0324321321092a672a6a2544372213032104276217697a672a6907497ba76baa964) = box11105_14_gram19_run32 :=
  run_from_eq row11105Orientation.signs 32 11 0x98738790874093ba84a97098b3a7a3769042703272619041403143212130321063a9a376427621766394927390a2637243729342a0324321321092a672a6a2544372213032104276217697a672a6907497ba76baa964 box11105_14_gram19_run0_eq (box11105_14_gram19_run32_eq)

def box11105_14_gram19 : Tree 12 := .close 43 0x98738790874093ba84a97098b3a7a3769042703272619041403143212130321063a9a376427621766394927390a2637243729342a0324321321092a672a6a2544372213032104276217697a672a6907497ba76baa964
private theorem box11105_14_gram19_checked : box11105_14_gram19.checkToFrom row11105Orientation.signs (fun _ => false) box11105_14_gram18_left = true :=
  Tree.checkToFrom_close_eq box11105_14_gram19_run (by decide +kernel)

private def box11105_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_14_gram18_right.bind (run row11105Orientation.signs 29 0x98738753937275627261213032105397217695b4b5a495a475a465a497649372321097ba74ba93bab3a7a9b6b9a6b4a692a672a6217676a4a964))).map Grid.toRows)
private def box11105_14_gram20_run0 : Option (Grid 12) := box11105_14_gram20_run0Rows.map Grid.ofRows
private theorem box11105_14_gram20_run0_eq : (box11105_14_gram18_right.bind (run row11105Orientation.signs 29 0x98738753937275627261213032105397217695b4b5a495a475a465a497649372321097ba74ba93bab3a7a9b6b9a6b4a692a672a6217676a4a964)) = box11105_14_gram20_run0 := by decide +kernel

private theorem box11105_14_gram20_run : box11105_14_gram18_right.bind (run row11105Orientation.signs 29 0x98738753937275627261213032105397217695b4b5a495a475a465a497649372321097ba74ba93bab3a7a9b6b9a6b4a692a672a6217676a4a964) = box11105_14_gram20_run0 :=
  box11105_14_gram20_run0_eq

def box11105_14_gram20 : Tree 12 := .close 29 0x98738753937275627261213032105397217695b4b5a495a475a465a497649372321097ba74ba93bab3a7a9b6b9a6b4a692a672a6217676a4a964
private theorem box11105_14_gram20_checked : box11105_14_gram20.checkToFrom row11105Orientation.signs (fun _ => false) box11105_14_gram18_right = true :=
  Tree.checkToFrom_close_eq box11105_14_gram20_run (by decide +kernel)

def box11105_14_gram18 : Tree 12 := .split 4 0x725475a4a2545342 6 10 (-75915374084328) box11105_14_gram19 box11105_14_gram20
private theorem box11105_14_gram18_checked : box11105_14_gram18.checkToFrom row11105Orientation.signs (fun _ => false) box11105_14_gram14_right = true :=
  Tree.checkToFrom_split_eq box11105_14_gram18_run box11105_14_gram18_left_eq box11105_14_gram18_right_eq box11105_14_gram19_checked box11105_14_gram20_checked

def box11105_14_gram14 : Tree 12 := .split 9 0x74ba72b6b4a6a674b254a04174bab4a6a164 4 5 (53471733596690) box11105_14_gram15 box11105_14_gram18
private theorem box11105_14_gram14_checked : box11105_14_gram14.checkToFrom row11105Orientation.signs (fun _ => false) box11105_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box11105_14_gram14_run box11105_14_gram14_left_eq box11105_14_gram14_right_eq box11105_14_gram15_checked box11105_14_gram18_checked

def box11105_14_gram4 : Tree 12 := .split 0 0x0 6 10 (-88769210140326) box11105_14_gram5 box11105_14_gram14
private theorem box11105_14_gram4_checked : box11105_14_gram4.checkToFrom row11105Orientation.signs (fun _ => false) box11105_14_gram3_left = true :=
  Tree.checkToFrom_split_eq box11105_14_gram4_run box11105_14_gram4_left_eq box11105_14_gram4_right_eq box11105_14_gram5_checked box11105_14_gram14_checked

private def box11105_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_14_gram3_right.bind (run row11105Orientation.signs 2 0x82545342))).map Grid.toRows)
private def box11105_14_gram21_run0 : Option (Grid 12) := box11105_14_gram21_run0Rows.map Grid.ofRows
private theorem box11105_14_gram21_run0_eq : (box11105_14_gram3_right.bind (run row11105Orientation.signs 2 0x82545342)) = box11105_14_gram21_run0 := by decide +kernel

private theorem box11105_14_gram21_run : box11105_14_gram3_right.bind (run row11105Orientation.signs 2 0x82545342) = box11105_14_gram21_run0 :=
  box11105_14_gram21_run0_eq

private def box11105_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_14_gram21_run0 0 0 6 10 (-88769210140326) false).map Grid.toRows)
private def box11105_14_gram21_left : Option (Grid 12) := box11105_14_gram21_leftRows.map Grid.ofRows
private theorem box11105_14_gram21_left_eq : splitChild? row11105Orientation.signs box11105_14_gram21_run0 0 0 6 10 (-88769210140326) false = box11105_14_gram21_left := by decide +kernel

private def box11105_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_14_gram21_run0 0 0 6 10 (-88769210140326) true).map Grid.toRows)
private def box11105_14_gram21_right : Option (Grid 12) := box11105_14_gram21_rightRows.map Grid.ofRows
private theorem box11105_14_gram21_right_eq : splitChild? row11105Orientation.signs box11105_14_gram21_run0 0 0 6 10 (-88769210140326) true = box11105_14_gram21_right := by decide +kernel

private def box11105_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_14_gram21_left.bind (run row11105Orientation.signs 1 0xa964))).map Grid.toRows)
private def box11105_14_gram22_run0 : Option (Grid 12) := box11105_14_gram22_run0Rows.map Grid.ofRows
private theorem box11105_14_gram22_run0_eq : (box11105_14_gram21_left.bind (run row11105Orientation.signs 1 0xa964)) = box11105_14_gram22_run0 := by decide +kernel

private theorem box11105_14_gram22_run : box11105_14_gram21_left.bind (run row11105Orientation.signs 1 0xa964) = box11105_14_gram22_run0 :=
  box11105_14_gram22_run0_eq

private def box11105_14_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_14_gram22_run0 0 0 4 5 (94980163128723) false).map Grid.toRows)
private def box11105_14_gram22_left : Option (Grid 12) := box11105_14_gram22_leftRows.map Grid.ofRows
private theorem box11105_14_gram22_left_eq : splitChild? row11105Orientation.signs box11105_14_gram22_run0 0 0 4 5 (94980163128723) false = box11105_14_gram22_left := by decide +kernel

private def box11105_14_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_14_gram22_run0 0 0 4 5 (94980163128723) true).map Grid.toRows)
private def box11105_14_gram22_right : Option (Grid 12) := box11105_14_gram22_rightRows.map Grid.ofRows
private theorem box11105_14_gram22_right_eq : splitChild? row11105Orientation.signs box11105_14_gram22_run0 0 0 4 5 (94980163128723) true = box11105_14_gram22_right := by decide +kernel

private def box11105_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_14_gram22_left.bind (run row11105Orientation.signs 1 0xa254))).map Grid.toRows)
private def box11105_14_gram23_run0 : Option (Grid 12) := box11105_14_gram23_run0Rows.map Grid.ofRows
private theorem box11105_14_gram23_run0_eq : (box11105_14_gram22_left.bind (run row11105Orientation.signs 1 0xa254)) = box11105_14_gram23_run0 := by decide +kernel

private theorem box11105_14_gram23_run : box11105_14_gram22_left.bind (run row11105Orientation.signs 1 0xa254) = box11105_14_gram23_run0 :=
  box11105_14_gram23_run0_eq

private def box11105_14_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_14_gram23_run0 0 0 6 10 (-104553511906564) false).map Grid.toRows)
private def box11105_14_gram23_left : Option (Grid 12) := box11105_14_gram23_leftRows.map Grid.ofRows
private theorem box11105_14_gram23_left_eq : splitChild? row11105Orientation.signs box11105_14_gram23_run0 0 0 6 10 (-104553511906564) false = box11105_14_gram23_left := by decide +kernel

private def box11105_14_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_14_gram23_run0 0 0 6 10 (-104553511906564) true).map Grid.toRows)
private def box11105_14_gram23_right : Option (Grid 12) := box11105_14_gram23_rightRows.map Grid.ofRows
private theorem box11105_14_gram23_right_eq : splitChild? row11105Orientation.signs box11105_14_gram23_run0 0 0 6 10 (-104553511906564) true = box11105_14_gram23_right := by decide +kernel

private def box11105_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_14_gram23_left.bind (run row11105Orientation.signs 22 0x9873875397ba93bab3a9b3a75397b9a697a6a37695a475a4a96476ba74baa6b763b7b4a676baa6b776ba63a2))).map Grid.toRows)
private def box11105_14_gram24_run0 : Option (Grid 12) := box11105_14_gram24_run0Rows.map Grid.ofRows
private theorem box11105_14_gram24_run0_eq : (box11105_14_gram23_left.bind (run row11105Orientation.signs 22 0x9873875397ba93bab3a9b3a75397b9a697a6a37695a475a4a96476ba74baa6b763b7b4a676baa6b776ba63a2)) = box11105_14_gram24_run0 := by decide +kernel

private theorem box11105_14_gram24_run : box11105_14_gram23_left.bind (run row11105Orientation.signs 22 0x9873875397ba93bab3a9b3a75397b9a697a6a37695a475a4a96476ba74baa6b763b7b4a676baa6b776ba63a2) = box11105_14_gram24_run0 :=
  box11105_14_gram24_run0_eq

def box11105_14_gram24 : Tree 12 := .close 22 0x9873875397ba93bab3a9b3a75397b9a697a6a37695a475a4a96476ba74baa6b763b7b4a676baa6b776ba63a2
private theorem box11105_14_gram24_checked : box11105_14_gram24.checkToFrom row11105Orientation.signs (fun _ => false) box11105_14_gram23_left = true :=
  Tree.checkToFrom_close_eq box11105_14_gram24_run (by decide +kernel)

private def box11105_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_14_gram23_right.bind (run row11105Orientation.signs 9 0x72a672a575a497ba76ba74bab4a6a964a164))).map Grid.toRows)
private def box11105_14_gram25_run0 : Option (Grid 12) := box11105_14_gram25_run0Rows.map Grid.ofRows
private theorem box11105_14_gram25_run0_eq : (box11105_14_gram23_right.bind (run row11105Orientation.signs 9 0x72a672a575a497ba76ba74bab4a6a964a164)) = box11105_14_gram25_run0 := by decide +kernel

private theorem box11105_14_gram25_run : box11105_14_gram23_right.bind (run row11105Orientation.signs 9 0x72a672a575a497ba76ba74bab4a6a964a164) = box11105_14_gram25_run0 :=
  box11105_14_gram25_run0_eq

private def box11105_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_14_gram25_run0 0 0 4 5 (84603055745715) false).map Grid.toRows)
private def box11105_14_gram25_left : Option (Grid 12) := box11105_14_gram25_leftRows.map Grid.ofRows
private theorem box11105_14_gram25_left_eq : splitChild? row11105Orientation.signs box11105_14_gram25_run0 0 0 4 5 (84603055745715) false = box11105_14_gram25_left := by decide +kernel

private def box11105_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_14_gram25_run0 0 0 4 5 (84603055745715) true).map Grid.toRows)
private def box11105_14_gram25_right : Option (Grid 12) := box11105_14_gram25_rightRows.map Grid.ofRows
private theorem box11105_14_gram25_right_eq : splitChild? row11105Orientation.signs box11105_14_gram25_run0 0 0 4 5 (84603055745715) true = box11105_14_gram25_right := by decide +kernel

private def box11105_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_14_gram25_left.bind (run row11105Orientation.signs 32 0x987393a28792a37287429732726184902130321084a992a672a642762176a2549273827393a290a2a372a0427261904140212130321092a672a642762176a254905250422130321092a672a642762176a2547254))).map Grid.toRows)
private def box11105_14_gram26_run0 : Option (Grid 12) := box11105_14_gram26_run0Rows.map Grid.ofRows
private theorem box11105_14_gram26_run0_eq : (box11105_14_gram25_left.bind (run row11105Orientation.signs 32 0x987393a28792a37287429732726184902130321084a992a672a642762176a2549273827393a290a2a372a0427261904140212130321092a672a642762176a254905250422130321092a672a642762176a2547254)) = box11105_14_gram26_run0 := by decide +kernel

private def box11105_14_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_14_gram26_run0.bind (run row11105Orientation.signs 10 0x987393a28792a372874297327261849021303210))).map Grid.toRows)
private def box11105_14_gram26_run32 : Option (Grid 12) := box11105_14_gram26_run32Rows.map Grid.ofRows
private theorem box11105_14_gram26_run32_eq : (box11105_14_gram26_run0.bind (run row11105Orientation.signs 10 0x987393a28792a372874297327261849021303210)) = box11105_14_gram26_run32 := by decide +kernel

private theorem box11105_14_gram26_run : box11105_14_gram25_left.bind (run row11105Orientation.signs 42 0x987393a28792a37287429732726184902130321084a992a672a642762176a2549273827393a290a2a372a0427261904140212130321092a672a642762176a254905250422130321092a672a642762176a2547254) = box11105_14_gram26_run32 :=
  run_from_eq row11105Orientation.signs 32 10 0x987393a28792a37287429732726184902130321084a992a672a642762176a2549273827393a290a2a372a0427261904140212130321092a672a642762176a254905250422130321092a672a642762176a2547254 box11105_14_gram26_run0_eq (box11105_14_gram26_run32_eq)

def box11105_14_gram26 : Tree 12 := .close 42 0x987393a28792a37287429732726184902130321084a992a672a642762176a2549273827393a290a2a372a0427261904140212130321092a672a642762176a254905250422130321092a672a642762176a2547254
private theorem box11105_14_gram26_checked : box11105_14_gram26.checkToFrom row11105Orientation.signs (fun _ => false) box11105_14_gram25_left = true :=
  Tree.checkToFrom_close_eq box11105_14_gram26_run (by decide +kernel)

private def box11105_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_14_gram25_right.bind (run row11105Orientation.signs 26 0x987393a2a372876172612130321092a672a68694a2548152213032108496427621768694865484a972a672a575a465a451a4a254))).map Grid.toRows)
private def box11105_14_gram27_run0 : Option (Grid 12) := box11105_14_gram27_run0Rows.map Grid.ofRows
private theorem box11105_14_gram27_run0_eq : (box11105_14_gram25_right.bind (run row11105Orientation.signs 26 0x987393a2a372876172612130321092a672a68694a2548152213032108496427621768694865484a972a672a575a465a451a4a254)) = box11105_14_gram27_run0 := by decide +kernel

private theorem box11105_14_gram27_run : box11105_14_gram25_right.bind (run row11105Orientation.signs 26 0x987393a2a372876172612130321092a672a68694a2548152213032108496427621768694865484a972a672a575a465a451a4a254) = box11105_14_gram27_run0 :=
  box11105_14_gram27_run0_eq

def box11105_14_gram27 : Tree 12 := .close 26 0x987393a2a372876172612130321092a672a68694a2548152213032108496427621768694865484a972a672a575a465a451a4a254
private theorem box11105_14_gram27_checked : box11105_14_gram27.checkToFrom row11105Orientation.signs (fun _ => false) box11105_14_gram25_right = true :=
  Tree.checkToFrom_close_eq box11105_14_gram27_run (by decide +kernel)

def box11105_14_gram25 : Tree 12 := .split 9 0x72a672a575a497ba76ba74bab4a6a964a164 4 5 (84603055745715) box11105_14_gram26 box11105_14_gram27
private theorem box11105_14_gram25_checked : box11105_14_gram25.checkToFrom row11105Orientation.signs (fun _ => false) box11105_14_gram23_right = true :=
  Tree.checkToFrom_split_eq box11105_14_gram25_run box11105_14_gram25_left_eq box11105_14_gram25_right_eq box11105_14_gram26_checked box11105_14_gram27_checked

def box11105_14_gram23 : Tree 12 := .split 1 0xa254 6 10 (-104553511906564) box11105_14_gram24 box11105_14_gram25
private theorem box11105_14_gram23_checked : box11105_14_gram23.checkToFrom row11105Orientation.signs (fun _ => false) box11105_14_gram22_left = true :=
  Tree.checkToFrom_split_eq box11105_14_gram23_run box11105_14_gram23_left_eq box11105_14_gram23_right_eq box11105_14_gram24_checked box11105_14_gram25_checked

private def box11105_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_14_gram22_right.bind (run row11105Orientation.signs 6 0x93b586948452534242a595a4))).map Grid.toRows)
private def box11105_14_gram28_run0 : Option (Grid 12) := box11105_14_gram28_run0Rows.map Grid.ofRows
private theorem box11105_14_gram28_run0_eq : (box11105_14_gram22_right.bind (run row11105Orientation.signs 6 0x93b586948452534242a595a4)) = box11105_14_gram28_run0 := by decide +kernel

private theorem box11105_14_gram28_run : box11105_14_gram22_right.bind (run row11105Orientation.signs 6 0x93b586948452534242a595a4) = box11105_14_gram28_run0 :=
  box11105_14_gram28_run0_eq

private def box11105_14_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_14_gram28_run0 0 0 6 10 (-104553511906564) false).map Grid.toRows)
private def box11105_14_gram28_left : Option (Grid 12) := box11105_14_gram28_leftRows.map Grid.ofRows
private theorem box11105_14_gram28_left_eq : splitChild? row11105Orientation.signs box11105_14_gram28_run0 0 0 6 10 (-104553511906564) false = box11105_14_gram28_left := by decide +kernel

private def box11105_14_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_14_gram28_run0 0 0 6 10 (-104553511906564) true).map Grid.toRows)
private def box11105_14_gram28_right : Option (Grid 12) := box11105_14_gram28_rightRows.map Grid.ofRows
private theorem box11105_14_gram28_right_eq : splitChild? row11105Orientation.signs box11105_14_gram28_run0 0 0 6 10 (-104553511906564) true = box11105_14_gram28_right := by decide +kernel

private def box11105_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_14_gram28_left.bind (run row11105Orientation.signs 30 0xa67376ba63ba63a9a6b7a3b7b3a7a397a9649764978376ba93bab3a9a6b7a3b763b7b3a7b3958764865476ba74baa3b7b9a6b4a6b39595a465a4a964))).map Grid.toRows)
private def box11105_14_gram29_run0 : Option (Grid 12) := box11105_14_gram29_run0Rows.map Grid.ofRows
private theorem box11105_14_gram29_run0_eq : (box11105_14_gram28_left.bind (run row11105Orientation.signs 30 0xa67376ba63ba63a9a6b7a3b7b3a7a397a9649764978376ba93bab3a9a6b7a3b763b7b3a7b3958764865476ba74baa3b7b9a6b4a6b39595a465a4a964)) = box11105_14_gram29_run0 := by decide +kernel

private theorem box11105_14_gram29_run : box11105_14_gram28_left.bind (run row11105Orientation.signs 30 0xa67376ba63ba63a9a6b7a3b7b3a7a397a9649764978376ba93bab3a9a6b7a3b763b7b3a7b3958764865476ba74baa3b7b9a6b4a6b39595a465a4a964) = box11105_14_gram29_run0 :=
  box11105_14_gram29_run0_eq

def box11105_14_gram29 : Tree 12 := .close 30 0xa67376ba63ba63a9a6b7a3b7b3a7a397a9649764978376ba93bab3a9a6b7a3b763b7b3a7b3958764865476ba74baa3b7b9a6b4a6b39595a465a4a964
private theorem box11105_14_gram29_checked : box11105_14_gram29.checkToFrom row11105Orientation.signs (fun _ => false) box11105_14_gram28_left = true :=
  Tree.checkToFrom_close_eq box11105_14_gram29_run (by decide +kernel)

private def box11105_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_14_gram28_right.bind (run row11105Orientation.signs 32 0x9783876193baa3b7b3a7b395869461949174978381538761a3b75397849681b5b395937551a486949783876175a98496a17693b581b5b5a475a4b1a4a174b854865497ba76ba74bab8a9b9a6b4a695a465a451a4a964a164))).map Grid.toRows)
private def box11105_14_gram30_run0 : Option (Grid 12) := box11105_14_gram30_run0Rows.map Grid.ofRows
private theorem box11105_14_gram30_run0_eq : (box11105_14_gram28_right.bind (run row11105Orientation.signs 32 0x9783876193baa3b7b3a7b395869461949174978381538761a3b75397849681b5b395937551a486949783876175a98496a17693b581b5b5a475a4b1a4a174b854865497ba76ba74bab8a9b9a6b4a695a465a451a4a964a164)) = box11105_14_gram30_run0 := by decide +kernel

private def box11105_14_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_14_gram30_run0.bind (run row11105Orientation.signs 12 0x9783876193baa3b7b3a7b395869461949174978381538761))).map Grid.toRows)
private def box11105_14_gram30_run32 : Option (Grid 12) := box11105_14_gram30_run32Rows.map Grid.ofRows
private theorem box11105_14_gram30_run32_eq : (box11105_14_gram30_run0.bind (run row11105Orientation.signs 12 0x9783876193baa3b7b3a7b395869461949174978381538761)) = box11105_14_gram30_run32 := by decide +kernel

private theorem box11105_14_gram30_run : box11105_14_gram28_right.bind (run row11105Orientation.signs 44 0x9783876193baa3b7b3a7b395869461949174978381538761a3b75397849681b5b395937551a486949783876175a98496a17693b581b5b5a475a4b1a4a174b854865497ba76ba74bab8a9b9a6b4a695a465a451a4a964a164) = box11105_14_gram30_run32 :=
  run_from_eq row11105Orientation.signs 32 12 0x9783876193baa3b7b3a7b395869461949174978381538761a3b75397849681b5b395937551a486949783876175a98496a17693b581b5b5a475a4b1a4a174b854865497ba76ba74bab8a9b9a6b4a695a465a451a4a964a164 box11105_14_gram30_run0_eq (box11105_14_gram30_run32_eq)

def box11105_14_gram30 : Tree 12 := .close 44 0x9783876193baa3b7b3a7b395869461949174978381538761a3b75397849681b5b395937551a486949783876175a98496a17693b581b5b5a475a4b1a4a174b854865497ba76ba74bab8a9b9a6b4a695a465a451a4a964a164
private theorem box11105_14_gram30_checked : box11105_14_gram30.checkToFrom row11105Orientation.signs (fun _ => false) box11105_14_gram28_right = true :=
  Tree.checkToFrom_close_eq box11105_14_gram30_run (by decide +kernel)

def box11105_14_gram28 : Tree 12 := .split 6 0x93b586948452534242a595a4 6 10 (-104553511906564) box11105_14_gram29 box11105_14_gram30
private theorem box11105_14_gram28_checked : box11105_14_gram28.checkToFrom row11105Orientation.signs (fun _ => false) box11105_14_gram22_right = true :=
  Tree.checkToFrom_split_eq box11105_14_gram28_run box11105_14_gram28_left_eq box11105_14_gram28_right_eq box11105_14_gram29_checked box11105_14_gram30_checked

def box11105_14_gram22 : Tree 12 := .split 1 0xa964 4 5 (94980163128723) box11105_14_gram23 box11105_14_gram28
private theorem box11105_14_gram22_checked : box11105_14_gram22.checkToFrom row11105Orientation.signs (fun _ => false) box11105_14_gram21_left = true :=
  Tree.checkToFrom_split_eq box11105_14_gram22_run box11105_14_gram22_left_eq box11105_14_gram22_right_eq box11105_14_gram23_checked box11105_14_gram28_checked

private def box11105_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_14_gram21_right.bind (run row11105Orientation.signs 20 0x75a997baa96476ba74bab8a9b9a6b4a691a675a4b1a4a674a17474bab4a6a67474bab4a6a964a164))).map Grid.toRows)
private def box11105_14_gram31_run0 : Option (Grid 12) := box11105_14_gram31_run0Rows.map Grid.ofRows
private theorem box11105_14_gram31_run0_eq : (box11105_14_gram21_right.bind (run row11105Orientation.signs 20 0x75a997baa96476ba74bab8a9b9a6b4a691a675a4b1a4a674a17474bab4a6a67474bab4a6a964a164)) = box11105_14_gram31_run0 := by decide +kernel

private theorem box11105_14_gram31_run : box11105_14_gram21_right.bind (run row11105Orientation.signs 20 0x75a997baa96476ba74bab8a9b9a6b4a691a675a4b1a4a674a17474bab4a6a67474bab4a6a964a164) = box11105_14_gram31_run0 :=
  box11105_14_gram31_run0_eq

private def box11105_14_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_14_gram31_run0 0 0 4 5 (94980163128723) false).map Grid.toRows)
private def box11105_14_gram31_left : Option (Grid 12) := box11105_14_gram31_leftRows.map Grid.ofRows
private theorem box11105_14_gram31_left_eq : splitChild? row11105Orientation.signs box11105_14_gram31_run0 0 0 4 5 (94980163128723) false = box11105_14_gram31_left := by decide +kernel

private def box11105_14_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_14_gram31_run0 0 0 4 5 (94980163128723) true).map Grid.toRows)
private def box11105_14_gram31_right : Option (Grid 12) := box11105_14_gram31_rightRows.map Grid.ofRows
private theorem box11105_14_gram31_right_eq : splitChild? row11105Orientation.signs box11105_14_gram31_run0 0 0 4 5 (94980163128723) true = box11105_14_gram31_right := by decide +kernel

private def box11105_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_14_gram31_left.bind (run row11105Orientation.signs 12 0x21303210b2962194b8548654725492a672a5b5a465a4a254))).map Grid.toRows)
private def box11105_14_gram32_run0 : Option (Grid 12) := box11105_14_gram32_run0Rows.map Grid.ofRows
private theorem box11105_14_gram32_run0_eq : (box11105_14_gram31_left.bind (run row11105Orientation.signs 12 0x21303210b2962194b8548654725492a672a5b5a465a4a254)) = box11105_14_gram32_run0 := by decide +kernel

private theorem box11105_14_gram32_run : box11105_14_gram31_left.bind (run row11105Orientation.signs 12 0x21303210b2962194b8548654725492a672a5b5a465a4a254) = box11105_14_gram32_run0 :=
  box11105_14_gram32_run0_eq

private def box11105_14_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_14_gram32_run0 0 0 6 10 (-75915374084328) false).map Grid.toRows)
private def box11105_14_gram32_left : Option (Grid 12) := box11105_14_gram32_leftRows.map Grid.ofRows
private theorem box11105_14_gram32_left_eq : splitChild? row11105Orientation.signs box11105_14_gram32_run0 0 0 6 10 (-75915374084328) false = box11105_14_gram32_left := by decide +kernel

private def box11105_14_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_14_gram32_run0 0 0 6 10 (-75915374084328) true).map Grid.toRows)
private def box11105_14_gram32_right : Option (Grid 12) := box11105_14_gram32_rightRows.map Grid.ofRows
private theorem box11105_14_gram32_right_eq : splitChild? row11105Orientation.signs box11105_14_gram32_run0 0 0 6 10 (-75915374084328) true = box11105_14_gram32_right := by decide +kernel

private def box11105_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_14_gram32_left.bind (run row11105Orientation.signs 27 0x312032a992a6a37621766394a254439293726372437272612130321092a672a642762176a2542130321076ba42b621b6b2a672a6a964))).map Grid.toRows)
private def box11105_14_gram33_run0 : Option (Grid 12) := box11105_14_gram33_run0Rows.map Grid.ofRows
private theorem box11105_14_gram33_run0_eq : (box11105_14_gram32_left.bind (run row11105Orientation.signs 27 0x312032a992a6a37621766394a254439293726372437272612130321092a672a642762176a2542130321076ba42b621b6b2a672a6a964)) = box11105_14_gram33_run0 := by decide +kernel

private theorem box11105_14_gram33_run : box11105_14_gram32_left.bind (run row11105Orientation.signs 27 0x312032a992a6a37621766394a254439293726372437272612130321092a672a642762176a2542130321076ba42b621b6b2a672a6a964) = box11105_14_gram33_run0 :=
  box11105_14_gram33_run0_eq

def box11105_14_gram33 : Tree 12 := .close 27 0x312032a992a6a37621766394a254439293726372437272612130321092a672a642762176a2542130321076ba42b621b6b2a672a6a964
private theorem box11105_14_gram33_checked : box11105_14_gram33.checkToFrom row11105Orientation.signs (fun _ => false) box11105_14_gram32_left = true :=
  Tree.checkToFrom_close_eq box11105_14_gram33_run (by decide +kernel)

private def box11105_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_14_gram32_right.bind (run row11105Orientation.signs 17 0x978393728761321097baa9b621b6b9a6b2a692a672a681b576a4b1a461a451a4a164))).map Grid.toRows)
private def box11105_14_gram34_run0 : Option (Grid 12) := box11105_14_gram34_run0Rows.map Grid.ofRows
private theorem box11105_14_gram34_run0_eq : (box11105_14_gram32_right.bind (run row11105Orientation.signs 17 0x978393728761321097baa9b621b6b9a6b2a692a672a681b576a4b1a461a451a4a164)) = box11105_14_gram34_run0 := by decide +kernel

private theorem box11105_14_gram34_run : box11105_14_gram32_right.bind (run row11105Orientation.signs 17 0x978393728761321097baa9b621b6b9a6b2a692a672a681b576a4b1a461a451a4a164) = box11105_14_gram34_run0 :=
  box11105_14_gram34_run0_eq

def box11105_14_gram34 : Tree 12 := .close 17 0x978393728761321097baa9b621b6b9a6b2a692a672a681b576a4b1a461a451a4a164
private theorem box11105_14_gram34_checked : box11105_14_gram34.checkToFrom row11105Orientation.signs (fun _ => false) box11105_14_gram32_right = true :=
  Tree.checkToFrom_close_eq box11105_14_gram34_run (by decide +kernel)

def box11105_14_gram32 : Tree 12 := .split 12 0x21303210b2962194b8548654725492a672a5b5a465a4a254 6 10 (-75915374084328) box11105_14_gram33 box11105_14_gram34
private theorem box11105_14_gram32_checked : box11105_14_gram32.checkToFrom row11105Orientation.signs (fun _ => false) box11105_14_gram31_left = true :=
  Tree.checkToFrom_split_eq box11105_14_gram32_run box11105_14_gram32_left_eq box11105_14_gram32_right_eq box11105_14_gram33_checked box11105_14_gram34_checked

private def box11105_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_14_gram31_right.bind (run row11105Orientation.signs 32 0x916391436143937263724372617291427132726143212130321097ba76baa6b963a972a97298a9b7a3b7b9a7b3a7a39793a64296a3762176b39563958295729593756375769465946194917492549783957363729542876121303210639892a672a693b581b572a5b37572a486949564a2549783b8532153845286718761534193b581b542a5b375b5a495a475a465a451a46574b854825443525342))).map Grid.toRows)
private def box11105_14_gram35_run0 : Option (Grid 12) := box11105_14_gram35_run0Rows.map Grid.ofRows
private theorem box11105_14_gram35_run0_eq : (box11105_14_gram31_right.bind (run row11105Orientation.signs 32 0x916391436143937263724372617291427132726143212130321097ba76baa6b963a972a97298a9b7a3b7b9a7b3a7a39793a64296a3762176b39563958295729593756375769465946194917492549783957363729542876121303210639892a672a693b581b572a5b37572a486949564a2549783b8532153845286718761534193b581b542a5b375b5a495a475a465a451a46574b854825443525342)) = box11105_14_gram35_run0 := by decide +kernel

private def box11105_14_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_14_gram35_run0.bind (run row11105Orientation.signs 32 0x916391436143937263724372617291427132726143212130321097ba76baa6b963a972a97298a9b7a3b7b9a7b3a7a39793a64296a3762176b39563958295729593756375769465946194917492549783957363729542876121303210))).map Grid.toRows)
private def box11105_14_gram35_run32 : Option (Grid 12) := box11105_14_gram35_run32Rows.map Grid.ofRows
private theorem box11105_14_gram35_run32_eq : (box11105_14_gram35_run0.bind (run row11105Orientation.signs 32 0x916391436143937263724372617291427132726143212130321097ba76baa6b963a972a97298a9b7a3b7b9a7b3a7a39793a64296a3762176b39563958295729593756375769465946194917492549783957363729542876121303210)) = box11105_14_gram35_run32 := by decide +kernel

private def box11105_14_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_14_gram35_run32.bind (run row11105Orientation.signs 14 0x916391436143937263724372617291427132726143212130321097ba))).map Grid.toRows)
private def box11105_14_gram35_run64 : Option (Grid 12) := box11105_14_gram35_run64Rows.map Grid.ofRows
private theorem box11105_14_gram35_run64_eq : (box11105_14_gram35_run32.bind (run row11105Orientation.signs 14 0x916391436143937263724372617291427132726143212130321097ba)) = box11105_14_gram35_run64 := by decide +kernel

private theorem box11105_14_gram35_run : box11105_14_gram31_right.bind (run row11105Orientation.signs 78 0x916391436143937263724372617291427132726143212130321097ba76baa6b963a972a97298a9b7a3b7b9a7b3a7a39793a64296a3762176b39563958295729593756375769465946194917492549783957363729542876121303210639892a672a693b581b572a5b37572a486949564a2549783b8532153845286718761534193b581b542a5b375b5a495a475a465a451a46574b854825443525342) = box11105_14_gram35_run64 :=
  run_from_eq row11105Orientation.signs 32 46 0x916391436143937263724372617291427132726143212130321097ba76baa6b963a972a97298a9b7a3b7b9a7b3a7a39793a64296a3762176b39563958295729593756375769465946194917492549783957363729542876121303210639892a672a693b581b572a5b37572a486949564a2549783b8532153845286718761534193b581b542a5b375b5a495a475a465a451a46574b854825443525342 box11105_14_gram35_run0_eq (run_from_eq row11105Orientation.signs 32 14 0x916391436143937263724372617291427132726143212130321097ba76baa6b963a972a97298a9b7a3b7b9a7b3a7a39793a64296a3762176b39563958295729593756375769465946194917492549783957363729542876121303210 box11105_14_gram35_run32_eq (box11105_14_gram35_run64_eq))

def box11105_14_gram35 : Tree 12 := .close 78 0x916391436143937263724372617291427132726143212130321097ba76baa6b963a972a97298a9b7a3b7b9a7b3a7a39793a64296a3762176b39563958295729593756375769465946194917492549783957363729542876121303210639892a672a693b581b572a5b37572a486949564a2549783b8532153845286718761534193b581b542a5b375b5a495a475a465a451a46574b854825443525342
private theorem box11105_14_gram35_checked : box11105_14_gram35.checkToFrom row11105Orientation.signs (fun _ => false) box11105_14_gram31_right = true :=
  Tree.checkToFrom_close_eq box11105_14_gram35_run (by decide +kernel)

def box11105_14_gram31 : Tree 12 := .split 20 0x75a997baa96476ba74bab8a9b9a6b4a691a675a4b1a4a674a17474bab4a6a67474bab4a6a964a164 4 5 (94980163128723) box11105_14_gram32 box11105_14_gram35
private theorem box11105_14_gram31_checked : box11105_14_gram31.checkToFrom row11105Orientation.signs (fun _ => false) box11105_14_gram21_right = true :=
  Tree.checkToFrom_split_eq box11105_14_gram31_run box11105_14_gram31_left_eq box11105_14_gram31_right_eq box11105_14_gram32_checked box11105_14_gram35_checked

def box11105_14_gram21 : Tree 12 := .split 2 0x82545342 6 10 (-88769210140326) box11105_14_gram22 box11105_14_gram31
private theorem box11105_14_gram21_checked : box11105_14_gram21.checkToFrom row11105Orientation.signs (fun _ => false) box11105_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box11105_14_gram21_run box11105_14_gram21_left_eq box11105_14_gram21_right_eq box11105_14_gram22_checked box11105_14_gram31_checked

def box11105_14_gram3 : Tree 12 := .split 0 0x0 4 5 (74225948362707) box11105_14_gram4 box11105_14_gram21
private theorem box11105_14_gram3_checked : box11105_14_gram3.checkToFrom row11105Orientation.signs (fun _ => false) box11105_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box11105_14_gram3_run box11105_14_gram3_left_eq box11105_14_gram3_right_eq box11105_14_gram4_checked box11105_14_gram21_checked

def box11105_14_gram1 : Tree 12 := .split 1 0x76ba 6 10 (-120337813672801) box11105_14_gram2 box11105_14_gram3
private theorem box11105_14_gram1_checked : box11105_14_gram1.checkToFrom row11105Orientation.signs (fun _ => false) box11105_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box11105_14_gram1_run box11105_14_gram1_left_eq box11105_14_gram1_right_eq box11105_14_gram2_checked box11105_14_gram3_checked

private def box11105_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_14_gram0_right.bind (run row11105Orientation.signs 32 0xba9797838753534293ba75a9a3b7b3a743a5b395534254323210a3b7b3a743a5b39553422130321093baa3b7b3a743a5b395a3b7b3a793b5b3959542a3b7b3a7549693b5b39595649264216465425342549642a565749254))).map Grid.toRows)
private def box11105_14_gram36_run0 : Option (Grid 12) := box11105_14_gram36_run0Rows.map Grid.ofRows
private theorem box11105_14_gram36_run0_eq : (box11105_14_gram0_right.bind (run row11105Orientation.signs 32 0xba9797838753534293ba75a9a3b7b3a743a5b395534254323210a3b7b3a743a5b39553422130321093baa3b7b3a743a5b395a3b7b3a793b5b3959542a3b7b3a7549693b5b39595649264216465425342549642a565749254)) = box11105_14_gram36_run0 := by decide +kernel

private def box11105_14_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_14_gram36_run0.bind (run row11105Orientation.signs 12 0xba9797838753534293ba75a9a3b7b3a743a5b39553425432))).map Grid.toRows)
private def box11105_14_gram36_run32 : Option (Grid 12) := box11105_14_gram36_run32Rows.map Grid.ofRows
private theorem box11105_14_gram36_run32_eq : (box11105_14_gram36_run0.bind (run row11105Orientation.signs 12 0xba9797838753534293ba75a9a3b7b3a743a5b39553425432)) = box11105_14_gram36_run32 := by decide +kernel

private theorem box11105_14_gram36_run : box11105_14_gram0_right.bind (run row11105Orientation.signs 44 0xba9797838753534293ba75a9a3b7b3a743a5b395534254323210a3b7b3a743a5b39553422130321093baa3b7b3a743a5b395a3b7b3a793b5b3959542a3b7b3a7549693b5b39595649264216465425342549642a565749254) = box11105_14_gram36_run32 :=
  run_from_eq row11105Orientation.signs 32 12 0xba9797838753534293ba75a9a3b7b3a743a5b395534254323210a3b7b3a743a5b39553422130321093baa3b7b3a743a5b395a3b7b3a793b5b3959542a3b7b3a7549693b5b39595649264216465425342549642a565749254 box11105_14_gram36_run0_eq (box11105_14_gram36_run32_eq)

def box11105_14_gram36 : Tree 12 := .close 44 0xba9797838753534293ba75a9a3b7b3a743a5b395534254323210a3b7b3a743a5b39553422130321093baa3b7b3a743a5b395a3b7b3a793b5b3959542a3b7b3a7549693b5b39595649264216465425342549642a565749254
private theorem box11105_14_gram36_checked : box11105_14_gram36.checkToFrom row11105Orientation.signs (fun _ => false) box11105_14_gram0_right = true :=
  Tree.checkToFrom_close_eq box11105_14_gram36_run (by decide +kernel)

def box11105_14_gram0 : Tree 12 := .split 10 0xa3b7b3a72140a3b7b3a7402197baa3b797a4a674 4 5 (115734377894740) box11105_14_gram1 box11105_14_gram36
private theorem box11105_14_gram0_checked : box11105_14_gram0.checkToFrom row11105Orientation.signs (fun _ => false) box11105_14_start = true :=
  Tree.checkToFrom_split_eq box11105_14_gram0_run box11105_14_gram0_left_eq box11105_14_gram0_right_eq box11105_14_gram1_checked box11105_14_gram36_checked

def box11105_14 : CoherenceTree 12 := .box box11105_14_gram0

theorem box11105_14_checked : box11105_14.withAngles row11105Pattern row11105Orientation.signs row11105Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11105Pattern) (s := row11105Orientation.signs) (cuts := row11105Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box11105_14_gram0)
    box11105_14_start_eq box11105_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
