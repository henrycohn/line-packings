module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11105Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11105Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11105 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11105_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11105Pattern row11105Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box11105_15_start : Option (Grid 12) := box11105_15_startRows.map Grid.ofRows
private theorem box11105_15_start_eq : (some (angleStart row11105Pattern row11105Cuts (209329421742506, 209698857649439))) = box11105_15_start := by decide +kernel

private def box11105_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_15_start.bind (run row11105Orientation.signs 10 0xa3b7b3a775a9214097baa3b7b3a797a472a4a674))).map Grid.toRows)
private def box11105_15_gram0_run0 : Option (Grid 12) := box11105_15_gram0_run0Rows.map Grid.ofRows
private theorem box11105_15_gram0_run0_eq : (box11105_15_start.bind (run row11105Orientation.signs 10 0xa3b7b3a775a9214097baa3b7b3a797a472a4a674)) = box11105_15_gram0_run0 := by decide +kernel

private theorem box11105_15_gram0_run : box11105_15_start.bind (run row11105Orientation.signs 10 0xa3b7b3a775a9214097baa3b7b3a797a472a4a674) = box11105_15_gram0_run0 :=
  box11105_15_gram0_run0_eq

private def box11105_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_15_gram0_run0 0 0 4 5 (115198658571085) false).map Grid.toRows)
private def box11105_15_gram0_left : Option (Grid 12) := box11105_15_gram0_leftRows.map Grid.ofRows
private theorem box11105_15_gram0_left_eq : splitChild? row11105Orientation.signs box11105_15_gram0_run0 0 0 4 5 (115198658571085) false = box11105_15_gram0_left := by decide +kernel

private def box11105_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_15_gram0_run0 0 0 4 5 (115198658571085) true).map Grid.toRows)
private def box11105_15_gram0_right : Option (Grid 12) := box11105_15_gram0_rightRows.map Grid.ofRows
private theorem box11105_15_gram0_right_eq : splitChild? row11105Orientation.signs box11105_15_gram0_run0 0 0 4 5 (115198658571085) true = box11105_15_gram0_right := by decide +kernel

private def box11105_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_15_gram0_left.bind (run row11105Orientation.signs 1 0x76ba))).map Grid.toRows)
private def box11105_15_gram1_run0 : Option (Grid 12) := box11105_15_gram1_run0Rows.map Grid.ofRows
private theorem box11105_15_gram1_run0_eq : (box11105_15_gram0_left.bind (run row11105Orientation.signs 1 0x76ba)) = box11105_15_gram1_run0 := by decide +kernel

private theorem box11105_15_gram1_run : box11105_15_gram0_left.bind (run row11105Orientation.signs 1 0x76ba) = box11105_15_gram1_run0 :=
  box11105_15_gram1_run0_eq

private def box11105_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_15_gram1_run0 0 0 6 10 (-121322047620607) false).map Grid.toRows)
private def box11105_15_gram1_left : Option (Grid 12) := box11105_15_gram1_leftRows.map Grid.ofRows
private theorem box11105_15_gram1_left_eq : splitChild? row11105Orientation.signs box11105_15_gram1_run0 0 0 6 10 (-121322047620607) false = box11105_15_gram1_left := by decide +kernel

private def box11105_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_15_gram1_run0 0 0 6 10 (-121322047620607) true).map Grid.toRows)
private def box11105_15_gram1_right : Option (Grid 12) := box11105_15_gram1_rightRows.map Grid.ofRows
private theorem box11105_15_gram1_right_eq : splitChild? row11105Orientation.signs box11105_15_gram1_run0 0 0 6 10 (-121322047620607) true = box11105_15_gram1_right := by decide +kernel

private def box11105_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_15_gram1_left.bind (run row11105Orientation.signs 5 0xa7b676baa6b776baa6b7))).map Grid.toRows)
private def box11105_15_gram2_run0 : Option (Grid 12) := box11105_15_gram2_run0Rows.map Grid.ofRows
private theorem box11105_15_gram2_run0_eq : (box11105_15_gram1_left.bind (run row11105Orientation.signs 5 0xa7b676baa6b776baa6b7)) = box11105_15_gram2_run0 := by decide +kernel

private theorem box11105_15_gram2_run : box11105_15_gram1_left.bind (run row11105Orientation.signs 5 0xa7b676baa6b776baa6b7) = box11105_15_gram2_run0 :=
  box11105_15_gram2_run0_eq

def box11105_15_gram2 : Tree 12 := .close 5 0xa7b676baa6b776baa6b7
private theorem box11105_15_gram2_checked : box11105_15_gram2.checkToFrom row11105Orientation.signs (fun _ => false) box11105_15_gram1_left = true :=
  Tree.checkToFrom_close_eq box11105_15_gram2_run (by decide +kernel)

private theorem box11105_15_gram3_run : box11105_15_gram1_right.bind (run row11105Orientation.signs 0 0x0) = box11105_15_gram1_right :=
  run_from_zero row11105Orientation.signs 0 box11105_15_gram1_right

private def box11105_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_15_gram1_right 0 0 4 5 (74476271073988) false).map Grid.toRows)
private def box11105_15_gram3_left : Option (Grid 12) := box11105_15_gram3_leftRows.map Grid.ofRows
private theorem box11105_15_gram3_left_eq : splitChild? row11105Orientation.signs box11105_15_gram1_right 0 0 4 5 (74476271073988) false = box11105_15_gram3_left := by decide +kernel

private def box11105_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_15_gram1_right 0 0 4 5 (74476271073988) true).map Grid.toRows)
private def box11105_15_gram3_right : Option (Grid 12) := box11105_15_gram3_rightRows.map Grid.ofRows
private theorem box11105_15_gram3_right_eq : splitChild? row11105Orientation.signs box11105_15_gram1_right 0 0 4 5 (74476271073988) true = box11105_15_gram3_right := by decide +kernel

private theorem box11105_15_gram4_run : box11105_15_gram3_left.bind (run row11105Orientation.signs 0 0x0) = box11105_15_gram3_left :=
  run_from_zero row11105Orientation.signs 0 box11105_15_gram3_left

private def box11105_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_15_gram3_left 0 0 6 10 (-89702118311492) false).map Grid.toRows)
private def box11105_15_gram4_left : Option (Grid 12) := box11105_15_gram4_leftRows.map Grid.ofRows
private theorem box11105_15_gram4_left_eq : splitChild? row11105Orientation.signs box11105_15_gram3_left 0 0 6 10 (-89702118311492) false = box11105_15_gram4_left := by decide +kernel

private def box11105_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_15_gram3_left 0 0 6 10 (-89702118311492) true).map Grid.toRows)
private def box11105_15_gram4_right : Option (Grid 12) := box11105_15_gram4_rightRows.map Grid.ofRows
private theorem box11105_15_gram4_right_eq : splitChild? row11105Orientation.signs box11105_15_gram3_left 0 0 6 10 (-89702118311492) true = box11105_15_gram4_right := by decide +kernel

private theorem box11105_15_gram5_run : box11105_15_gram4_left.bind (run row11105Orientation.signs 0 0x0) = box11105_15_gram4_left :=
  run_from_zero row11105Orientation.signs 0 box11105_15_gram4_left

private def box11105_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_15_gram4_left 0 0 4 5 (54115077325440) false).map Grid.toRows)
private def box11105_15_gram5_left : Option (Grid 12) := box11105_15_gram5_leftRows.map Grid.ofRows
private theorem box11105_15_gram5_left_eq : splitChild? row11105Orientation.signs box11105_15_gram4_left 0 0 4 5 (54115077325440) false = box11105_15_gram5_left := by decide +kernel

private def box11105_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_15_gram4_left 0 0 4 5 (54115077325440) true).map Grid.toRows)
private def box11105_15_gram5_right : Option (Grid 12) := box11105_15_gram5_rightRows.map Grid.ofRows
private theorem box11105_15_gram5_right_eq : splitChild? row11105Orientation.signs box11105_15_gram4_left 0 0 4 5 (54115077325440) true = box11105_15_gram5_right := by decide +kernel

private def box11105_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_15_gram5_left.bind (run row11105Orientation.signs 3 0x72b6b4a575a4))).map Grid.toRows)
private def box11105_15_gram6_run0 : Option (Grid 12) := box11105_15_gram6_run0Rows.map Grid.ofRows
private theorem box11105_15_gram6_run0_eq : (box11105_15_gram5_left.bind (run row11105Orientation.signs 3 0x72b6b4a575a4)) = box11105_15_gram6_run0 := by decide +kernel

private theorem box11105_15_gram6_run : box11105_15_gram5_left.bind (run row11105Orientation.signs 3 0x72b6b4a575a4) = box11105_15_gram6_run0 :=
  box11105_15_gram6_run0_eq

private def box11105_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_15_gram6_run0 0 0 6 10 (-105512082966050) false).map Grid.toRows)
private def box11105_15_gram6_left : Option (Grid 12) := box11105_15_gram6_leftRows.map Grid.ofRows
private theorem box11105_15_gram6_left_eq : splitChild? row11105Orientation.signs box11105_15_gram6_run0 0 0 6 10 (-105512082966050) false = box11105_15_gram6_left := by decide +kernel

private def box11105_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_15_gram6_run0 0 0 6 10 (-105512082966050) true).map Grid.toRows)
private def box11105_15_gram6_right : Option (Grid 12) := box11105_15_gram6_rightRows.map Grid.ofRows
private theorem box11105_15_gram6_right_eq : splitChild? row11105Orientation.signs box11105_15_gram6_run0 0 0 6 10 (-105512082966050) true = box11105_15_gram6_right := by decide +kernel

private def box11105_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_15_gram6_left.bind (run row11105Orientation.signs 20 0x9476978595a4a964875376ba95ba5398a6b7b5a753a775a49374976476ba74bab9a6b4a695a4a964))).map Grid.toRows)
private def box11105_15_gram7_run0 : Option (Grid 12) := box11105_15_gram7_run0Rows.map Grid.ofRows
private theorem box11105_15_gram7_run0_eq : (box11105_15_gram6_left.bind (run row11105Orientation.signs 20 0x9476978595a4a964875376ba95ba5398a6b7b5a753a775a49374976476ba74bab9a6b4a695a4a964)) = box11105_15_gram7_run0 := by decide +kernel

private theorem box11105_15_gram7_run : box11105_15_gram6_left.bind (run row11105Orientation.signs 20 0x9476978595a4a964875376ba95ba5398a6b7b5a753a775a49374976476ba74bab9a6b4a695a4a964) = box11105_15_gram7_run0 :=
  box11105_15_gram7_run0_eq

def box11105_15_gram7 : Tree 12 := .close 20 0x9476978595a4a964875376ba95ba5398a6b7b5a753a775a49374976476ba74bab9a6b4a695a4a964
private theorem box11105_15_gram7_checked : box11105_15_gram7.checkToFrom row11105Orientation.signs (fun _ => false) box11105_15_gram6_left = true :=
  Tree.checkToFrom_close_eq box11105_15_gram7_run (by decide +kernel)

private def box11105_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_15_gram6_right.bind (run row11105Orientation.signs 29 0x9783875393bab3a95398a3766372321093bab3a7a376217672546372a34221303210427672544276217675a4725497ba76ba74bab4a695a4a964))).map Grid.toRows)
private def box11105_15_gram8_run0 : Option (Grid 12) := box11105_15_gram8_run0Rows.map Grid.ofRows
private theorem box11105_15_gram8_run0_eq : (box11105_15_gram6_right.bind (run row11105Orientation.signs 29 0x9783875393bab3a95398a3766372321093bab3a7a376217672546372a34221303210427672544276217675a4725497ba76ba74bab4a695a4a964)) = box11105_15_gram8_run0 := by decide +kernel

private theorem box11105_15_gram8_run : box11105_15_gram6_right.bind (run row11105Orientation.signs 29 0x9783875393bab3a95398a3766372321093bab3a7a376217672546372a34221303210427672544276217675a4725497ba76ba74bab4a695a4a964) = box11105_15_gram8_run0 :=
  box11105_15_gram8_run0_eq

def box11105_15_gram8 : Tree 12 := .close 29 0x9783875393bab3a95398a3766372321093bab3a7a376217672546372a34221303210427672544276217675a4725497ba76ba74bab4a695a4a964
private theorem box11105_15_gram8_checked : box11105_15_gram8.checkToFrom row11105Orientation.signs (fun _ => false) box11105_15_gram6_right = true :=
  Tree.checkToFrom_close_eq box11105_15_gram8_run (by decide +kernel)

def box11105_15_gram6 : Tree 12 := .split 3 0x72b6b4a575a4 6 10 (-105512082966050) box11105_15_gram7 box11105_15_gram8
private theorem box11105_15_gram6_checked : box11105_15_gram6.checkToFrom row11105Orientation.signs (fun _ => false) box11105_15_gram5_left = true :=
  Tree.checkToFrom_split_eq box11105_15_gram6_run box11105_15_gram6_left_eq box11105_15_gram6_right_eq box11105_15_gram7_checked box11105_15_gram8_checked

private def box11105_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_15_gram5_right.bind (run row11105Orientation.signs 2 0x72a5a254))).map Grid.toRows)
private def box11105_15_gram9_run0 : Option (Grid 12) := box11105_15_gram9_run0Rows.map Grid.ofRows
private theorem box11105_15_gram9_run0_eq : (box11105_15_gram5_right.bind (run row11105Orientation.signs 2 0x72a5a254)) = box11105_15_gram9_run0 := by decide +kernel

private theorem box11105_15_gram9_run : box11105_15_gram5_right.bind (run row11105Orientation.signs 2 0x72a5a254) = box11105_15_gram9_run0 :=
  box11105_15_gram9_run0_eq

private def box11105_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_15_gram9_run0 0 0 6 10 (-105512082966050) false).map Grid.toRows)
private def box11105_15_gram9_left : Option (Grid 12) := box11105_15_gram9_leftRows.map Grid.ofRows
private theorem box11105_15_gram9_left_eq : splitChild? row11105Orientation.signs box11105_15_gram9_run0 0 0 6 10 (-105512082966050) false = box11105_15_gram9_left := by decide +kernel

private def box11105_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_15_gram9_run0 0 0 6 10 (-105512082966050) true).map Grid.toRows)
private def box11105_15_gram9_right : Option (Grid 12) := box11105_15_gram9_rightRows.map Grid.ofRows
private theorem box11105_15_gram9_right_eq : splitChild? row11105Orientation.signs box11105_15_gram9_run0 0 0 6 10 (-105512082966050) true = box11105_15_gram9_right := by decide +kernel

private def box11105_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_15_gram9_left.bind (run row11105Orientation.signs 26 0x9873875397ba93bab3a95398b3a7a397b9a697a6a37695a475a4a96493baa6b763b7b3a7b9a6a37676baa6b763b776baa96463a2))).map Grid.toRows)
private def box11105_15_gram10_run0 : Option (Grid 12) := box11105_15_gram10_run0Rows.map Grid.ofRows
private theorem box11105_15_gram10_run0_eq : (box11105_15_gram9_left.bind (run row11105Orientation.signs 26 0x9873875397ba93bab3a95398b3a7a397b9a697a6a37695a475a4a96493baa6b763b7b3a7b9a6a37676baa6b763b776baa96463a2)) = box11105_15_gram10_run0 := by decide +kernel

private theorem box11105_15_gram10_run : box11105_15_gram9_left.bind (run row11105Orientation.signs 26 0x9873875397ba93bab3a95398b3a7a397b9a697a6a37695a475a4a96493baa6b763b7b3a7b9a6a37676baa6b763b776baa96463a2) = box11105_15_gram10_run0 :=
  box11105_15_gram10_run0_eq

def box11105_15_gram10 : Tree 12 := .close 26 0x9873875397ba93bab3a95398b3a7a397b9a697a6a37695a475a4a96493baa6b763b7b3a7b9a6a37676baa6b763b776baa96463a2
private theorem box11105_15_gram10_checked : box11105_15_gram10.checkToFrom row11105Orientation.signs (fun _ => false) box11105_15_gram9_left = true :=
  Tree.checkToFrom_close_eq box11105_15_gram10_run (by decide +kernel)

private def box11105_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_15_gram9_right.bind (run row11105Orientation.signs 12 0x427672544276725472a675a497ba76ba74ba84a9b4a6a964))).map Grid.toRows)
private def box11105_15_gram11_run0 : Option (Grid 12) := box11105_15_gram11_run0Rows.map Grid.ofRows
private theorem box11105_15_gram11_run0_eq : (box11105_15_gram9_right.bind (run row11105Orientation.signs 12 0x427672544276725472a675a497ba76ba74ba84a9b4a6a964)) = box11105_15_gram11_run0 := by decide +kernel

private theorem box11105_15_gram11_run : box11105_15_gram9_right.bind (run row11105Orientation.signs 12 0x427672544276725472a675a497ba76ba74ba84a9b4a6a964) = box11105_15_gram11_run0 :=
  box11105_15_gram11_run0_eq

private def box11105_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_15_gram11_run0 0 0 4 5 (64295674199714) false).map Grid.toRows)
private def box11105_15_gram11_left : Option (Grid 12) := box11105_15_gram11_leftRows.map Grid.ofRows
private theorem box11105_15_gram11_left_eq : splitChild? row11105Orientation.signs box11105_15_gram11_run0 0 0 4 5 (64295674199714) false = box11105_15_gram11_left := by decide +kernel

private def box11105_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_15_gram11_run0 0 0 4 5 (64295674199714) true).map Grid.toRows)
private def box11105_15_gram11_right : Option (Grid 12) := box11105_15_gram11_rightRows.map Grid.ofRows
private theorem box11105_15_gram11_right_eq : splitChild? row11105Orientation.signs box11105_15_gram11_run0 0 0 4 5 (64295674199714) true = box11105_15_gram11_right := by decide +kernel

private def box11105_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_15_gram11_left.bind (run row11105Orientation.signs 32 0x947676949783875393bab3a95398b3a7a3979783875393ba5398b3a7a372321093bab3a772a62176a254a3722130321072a642762176a254725472a64276a25472542130321042762176725421303210427621767254213032104276217695a475a47254))).map Grid.toRows)
private def box11105_15_gram12_run0 : Option (Grid 12) := box11105_15_gram12_run0Rows.map Grid.ofRows
private theorem box11105_15_gram12_run0_eq : (box11105_15_gram11_left.bind (run row11105Orientation.signs 32 0x947676949783875393bab3a95398b3a7a3979783875393ba5398b3a7a372321093bab3a772a62176a254a3722130321072a642762176a254725472a64276a25472542130321042762176725421303210427621767254213032104276217695a475a47254)) = box11105_15_gram12_run0 := by decide +kernel

private def box11105_15_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_15_gram12_run0.bind (run row11105Orientation.signs 18 0x947676949783875393bab3a95398b3a7a3979783875393ba5398b3a7a372321093bab3a7))).map Grid.toRows)
private def box11105_15_gram12_run32 : Option (Grid 12) := box11105_15_gram12_run32Rows.map Grid.ofRows
private theorem box11105_15_gram12_run32_eq : (box11105_15_gram12_run0.bind (run row11105Orientation.signs 18 0x947676949783875393bab3a95398b3a7a3979783875393ba5398b3a7a372321093bab3a7)) = box11105_15_gram12_run32 := by decide +kernel

private theorem box11105_15_gram12_run : box11105_15_gram11_left.bind (run row11105Orientation.signs 50 0x947676949783875393bab3a95398b3a7a3979783875393ba5398b3a7a372321093bab3a772a62176a254a3722130321072a642762176a254725472a64276a25472542130321042762176725421303210427621767254213032104276217695a475a47254) = box11105_15_gram12_run32 :=
  run_from_eq row11105Orientation.signs 32 18 0x947676949783875393bab3a95398b3a7a3979783875393ba5398b3a7a372321093bab3a772a62176a254a3722130321072a642762176a254725472a64276a25472542130321042762176725421303210427621767254213032104276217695a475a47254 box11105_15_gram12_run0_eq (box11105_15_gram12_run32_eq)

def box11105_15_gram12 : Tree 12 := .close 50 0x947676949783875393bab3a95398b3a7a3979783875393ba5398b3a7a372321093bab3a772a62176a254a3722130321072a642762176a254725472a64276a25472542130321042762176725421303210427621767254213032104276217695a475a47254
private theorem box11105_15_gram12_checked : box11105_15_gram12.checkToFrom row11105Orientation.signs (fun _ => false) box11105_15_gram11_left = true :=
  Tree.checkToFrom_close_eq box11105_15_gram12_run (by decide +kernel)

private def box11105_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_15_gram11_right.bind (run row11105Orientation.signs 32 0x98738790874093ba7098b3a7a376978390738753637290427042703272619041403143212130321093bab3a963a95398b3a7a37642762176639493a290a2a37263724372a042a03243212130321092a672a642762176a2542130321072a642762176a25443a29052504292a672a6427695a4a2547254))).map Grid.toRows)
private def box11105_15_gram13_run0 : Option (Grid 12) := box11105_15_gram13_run0Rows.map Grid.ofRows
private theorem box11105_15_gram13_run0_eq : (box11105_15_gram11_right.bind (run row11105Orientation.signs 32 0x98738790874093ba7098b3a7a376978390738753637290427042703272619041403143212130321093bab3a963a95398b3a7a37642762176639493a290a2a37263724372a042a03243212130321092a672a642762176a2542130321072a642762176a25443a29052504292a672a6427695a4a2547254)) = box11105_15_gram13_run0 := by decide +kernel

private def box11105_15_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_15_gram13_run0.bind (run row11105Orientation.signs 27 0x98738790874093ba7098b3a7a376978390738753637290427042703272619041403143212130321093bab3a963a95398b3a7a3764276))).map Grid.toRows)
private def box11105_15_gram13_run32 : Option (Grid 12) := box11105_15_gram13_run32Rows.map Grid.ofRows
private theorem box11105_15_gram13_run32_eq : (box11105_15_gram13_run0.bind (run row11105Orientation.signs 27 0x98738790874093ba7098b3a7a376978390738753637290427042703272619041403143212130321093bab3a963a95398b3a7a3764276)) = box11105_15_gram13_run32 := by decide +kernel

private theorem box11105_15_gram13_run : box11105_15_gram11_right.bind (run row11105Orientation.signs 59 0x98738790874093ba7098b3a7a376978390738753637290427042703272619041403143212130321093bab3a963a95398b3a7a37642762176639493a290a2a37263724372a042a03243212130321092a672a642762176a2542130321072a642762176a25443a29052504292a672a6427695a4a2547254) = box11105_15_gram13_run32 :=
  run_from_eq row11105Orientation.signs 32 27 0x98738790874093ba7098b3a7a376978390738753637290427042703272619041403143212130321093bab3a963a95398b3a7a37642762176639493a290a2a37263724372a042a03243212130321092a672a642762176a2542130321072a642762176a25443a29052504292a672a6427695a4a2547254 box11105_15_gram13_run0_eq (box11105_15_gram13_run32_eq)

def box11105_15_gram13 : Tree 12 := .close 59 0x98738790874093ba7098b3a7a376978390738753637290427042703272619041403143212130321093bab3a963a95398b3a7a37642762176639493a290a2a37263724372a042a03243212130321092a672a642762176a2542130321072a642762176a25443a29052504292a672a6427695a4a2547254
private theorem box11105_15_gram13_checked : box11105_15_gram13.checkToFrom row11105Orientation.signs (fun _ => false) box11105_15_gram11_right = true :=
  Tree.checkToFrom_close_eq box11105_15_gram13_run (by decide +kernel)

def box11105_15_gram11 : Tree 12 := .split 12 0x427672544276725472a675a497ba76ba74ba84a9b4a6a964 4 5 (64295674199714) box11105_15_gram12 box11105_15_gram13
private theorem box11105_15_gram11_checked : box11105_15_gram11.checkToFrom row11105Orientation.signs (fun _ => false) box11105_15_gram9_right = true :=
  Tree.checkToFrom_split_eq box11105_15_gram11_run box11105_15_gram11_left_eq box11105_15_gram11_right_eq box11105_15_gram12_checked box11105_15_gram13_checked

def box11105_15_gram9 : Tree 12 := .split 2 0x72a5a254 6 10 (-105512082966050) box11105_15_gram10 box11105_15_gram11
private theorem box11105_15_gram9_checked : box11105_15_gram9.checkToFrom row11105Orientation.signs (fun _ => false) box11105_15_gram5_right = true :=
  Tree.checkToFrom_split_eq box11105_15_gram9_run box11105_15_gram9_left_eq box11105_15_gram9_right_eq box11105_15_gram10_checked box11105_15_gram11_checked

def box11105_15_gram5 : Tree 12 := .split 0 0x0 4 5 (54115077325440) box11105_15_gram6 box11105_15_gram9
private theorem box11105_15_gram5_checked : box11105_15_gram5.checkToFrom row11105Orientation.signs (fun _ => false) box11105_15_gram4_left = true :=
  Tree.checkToFrom_split_eq box11105_15_gram5_run box11105_15_gram5_left_eq box11105_15_gram5_right_eq box11105_15_gram6_checked box11105_15_gram9_checked

private def box11105_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_15_gram4_right.bind (run row11105Orientation.signs 11 0x76ba72b6a674b25474bab4a6a67474bab4a663a4a164))).map Grid.toRows)
private def box11105_15_gram14_run0 : Option (Grid 12) := box11105_15_gram14_run0Rows.map Grid.ofRows
private theorem box11105_15_gram14_run0_eq : (box11105_15_gram4_right.bind (run row11105Orientation.signs 11 0x76ba72b6a674b25474bab4a6a67474bab4a663a4a164)) = box11105_15_gram14_run0 := by decide +kernel

private theorem box11105_15_gram14_run : box11105_15_gram4_right.bind (run row11105Orientation.signs 11 0x76ba72b6a674b25474bab4a6a67474bab4a663a4a164) = box11105_15_gram14_run0 :=
  box11105_15_gram14_run0_eq

private def box11105_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_15_gram14_run0 0 0 4 5 (54115077325440) false).map Grid.toRows)
private def box11105_15_gram14_left : Option (Grid 12) := box11105_15_gram14_leftRows.map Grid.ofRows
private theorem box11105_15_gram14_left_eq : splitChild? row11105Orientation.signs box11105_15_gram14_run0 0 0 4 5 (54115077325440) false = box11105_15_gram14_left := by decide +kernel

private def box11105_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_15_gram14_run0 0 0 4 5 (54115077325440) true).map Grid.toRows)
private def box11105_15_gram14_right : Option (Grid 12) := box11105_15_gram14_rightRows.map Grid.ofRows
private theorem box11105_15_gram14_right_eq : splitChild? row11105Orientation.signs box11105_15_gram14_run0 0 0 4 5 (54115077325440) true = box11105_15_gram14_right := by decide +kernel

private def box11105_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_15_gram14_left.bind (run row11105Orientation.signs 7 0x40214276217672544276725475a4))).map Grid.toRows)
private def box11105_15_gram15_run0 : Option (Grid 12) := box11105_15_gram15_run0Rows.map Grid.ofRows
private theorem box11105_15_gram15_run0_eq : (box11105_15_gram14_left.bind (run row11105Orientation.signs 7 0x40214276217672544276725475a4)) = box11105_15_gram15_run0 := by decide +kernel

private theorem box11105_15_gram15_run : box11105_15_gram14_left.bind (run row11105Orientation.signs 7 0x40214276217672544276725475a4) = box11105_15_gram15_run0 :=
  box11105_15_gram15_run0_eq

private def box11105_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_15_gram15_run0 0 0 6 10 (-76868389647373) false).map Grid.toRows)
private def box11105_15_gram15_left : Option (Grid 12) := box11105_15_gram15_leftRows.map Grid.ofRows
private theorem box11105_15_gram15_left_eq : splitChild? row11105Orientation.signs box11105_15_gram15_run0 0 0 6 10 (-76868389647373) false = box11105_15_gram15_left := by decide +kernel

private def box11105_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_15_gram15_run0 0 0 6 10 (-76868389647373) true).map Grid.toRows)
private def box11105_15_gram15_right : Option (Grid 12) := box11105_15_gram15_rightRows.map Grid.ofRows
private theorem box11105_15_gram15_right_eq : splitChild? row11105Orientation.signs box11105_15_gram15_run0 0 0 6 10 (-76868389647373) true = box11105_15_gram15_right := by decide +kernel

private def box11105_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_15_gram15_left.bind (run row11105Orientation.signs 32 0x9783875393ba5398a397a376978387536372321093ba5398b3a7a3762176725463722130321093bab3a7a3764276217672546372a361213032104276217675a47254214097ba76ba74bab4a6427695a4a964725440212140))).map Grid.toRows)
private def box11105_15_gram16_run0 : Option (Grid 12) := box11105_15_gram16_run0Rows.map Grid.ofRows
private theorem box11105_15_gram16_run0_eq : (box11105_15_gram15_left.bind (run row11105Orientation.signs 32 0x9783875393ba5398a397a376978387536372321093ba5398b3a7a3762176725463722130321093bab3a7a3764276217672546372a361213032104276217675a47254214097ba76ba74bab4a6427695a4a964725440212140)) = box11105_15_gram16_run0 := by decide +kernel

private def box11105_15_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_15_gram16_run0.bind (run row11105Orientation.signs 12 0x9783875393ba5398a397a376978387536372321093ba5398))).map Grid.toRows)
private def box11105_15_gram16_run32 : Option (Grid 12) := box11105_15_gram16_run32Rows.map Grid.ofRows
private theorem box11105_15_gram16_run32_eq : (box11105_15_gram16_run0.bind (run row11105Orientation.signs 12 0x9783875393ba5398a397a376978387536372321093ba5398)) = box11105_15_gram16_run32 := by decide +kernel

private theorem box11105_15_gram16_run : box11105_15_gram15_left.bind (run row11105Orientation.signs 44 0x9783875393ba5398a397a376978387536372321093ba5398b3a7a3762176725463722130321093bab3a7a3764276217672546372a361213032104276217675a47254214097ba76ba74bab4a6427695a4a964725440212140) = box11105_15_gram16_run32 :=
  run_from_eq row11105Orientation.signs 32 12 0x9783875393ba5398a397a376978387536372321093ba5398b3a7a3762176725463722130321093bab3a7a3764276217672546372a361213032104276217675a47254214097ba76ba74bab4a6427695a4a964725440212140 box11105_15_gram16_run0_eq (box11105_15_gram16_run32_eq)

def box11105_15_gram16 : Tree 12 := .close 44 0x9783875393ba5398a397a376978387536372321093ba5398b3a7a3762176725463722130321093bab3a7a3764276217672546372a361213032104276217675a47254214097ba76ba74bab4a6427695a4a964725440212140
private theorem box11105_15_gram16_checked : box11105_15_gram16.checkToFrom row11105Orientation.signs (fun _ => false) box11105_15_gram15_left = true :=
  Tree.checkToFrom_close_eq box11105_15_gram16_run (by decide +kernel)

private def box11105_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_15_gram15_right.bind (run row11105Orientation.signs 17 0x9783875393ba5398a39795a49764a36174ba93ba63b7b3a7a9b6b4a6a37676a46372))).map Grid.toRows)
private def box11105_15_gram17_run0 : Option (Grid 12) := box11105_15_gram17_run0Rows.map Grid.ofRows
private theorem box11105_15_gram17_run0_eq : (box11105_15_gram15_right.bind (run row11105Orientation.signs 17 0x9783875393ba5398a39795a49764a36174ba93ba63b7b3a7a9b6b4a6a37676a46372)) = box11105_15_gram17_run0 := by decide +kernel

private theorem box11105_15_gram17_run : box11105_15_gram15_right.bind (run row11105Orientation.signs 17 0x9783875393ba5398a39795a49764a36174ba93ba63b7b3a7a9b6b4a6a37676a46372) = box11105_15_gram17_run0 :=
  box11105_15_gram17_run0_eq

def box11105_15_gram17 : Tree 12 := .close 17 0x9783875393ba5398a39795a49764a36174ba93ba63b7b3a7a9b6b4a6a37676a46372
private theorem box11105_15_gram17_checked : box11105_15_gram17.checkToFrom row11105Orientation.signs (fun _ => false) box11105_15_gram15_right = true :=
  Tree.checkToFrom_close_eq box11105_15_gram17_run (by decide +kernel)

def box11105_15_gram15 : Tree 12 := .split 7 0x40214276217672544276725475a4 6 10 (-76868389647373) box11105_15_gram16 box11105_15_gram17
private theorem box11105_15_gram15_checked : box11105_15_gram15.checkToFrom row11105Orientation.signs (fun _ => false) box11105_15_gram14_left = true :=
  Tree.checkToFrom_split_eq box11105_15_gram15_run box11105_15_gram15_left_eq box11105_15_gram15_right_eq box11105_15_gram16_checked box11105_15_gram17_checked

private def box11105_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_15_gram14_right.bind (run row11105Orientation.signs 4 0x725475a4a2545342))).map Grid.toRows)
private def box11105_15_gram18_run0 : Option (Grid 12) := box11105_15_gram18_run0Rows.map Grid.ofRows
private theorem box11105_15_gram18_run0_eq : (box11105_15_gram14_right.bind (run row11105Orientation.signs 4 0x725475a4a2545342)) = box11105_15_gram18_run0 := by decide +kernel

private theorem box11105_15_gram18_run : box11105_15_gram14_right.bind (run row11105Orientation.signs 4 0x725475a4a2545342) = box11105_15_gram18_run0 :=
  box11105_15_gram18_run0_eq

private def box11105_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_15_gram18_run0 0 0 6 10 (-76868389647373) false).map Grid.toRows)
private def box11105_15_gram18_left : Option (Grid 12) := box11105_15_gram18_leftRows.map Grid.ofRows
private theorem box11105_15_gram18_left_eq : splitChild? row11105Orientation.signs box11105_15_gram18_run0 0 0 6 10 (-76868389647373) false = box11105_15_gram18_left := by decide +kernel

private def box11105_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_15_gram18_run0 0 0 6 10 (-76868389647373) true).map Grid.toRows)
private def box11105_15_gram18_right : Option (Grid 12) := box11105_15_gram18_rightRows.map Grid.ofRows
private theorem box11105_15_gram18_right_eq : splitChild? row11105Orientation.signs box11105_15_gram18_run0 0 0 6 10 (-76868389647373) true = box11105_15_gram18_right := by decide +kernel

private def box11105_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_15_gram18_left.bind (run row11105Orientation.signs 32 0x9783875393ba5398b3a793a6a376637272612130321063a972a6a37621766394a254637243729542934243212130321092a672a642762176a25443722130321072a642762176a2542130321072a64276a25472a642762176725472a675a4617497ba76ba74bab4a695a4a964))).map Grid.toRows)
private def box11105_15_gram19_run0 : Option (Grid 12) := box11105_15_gram19_run0Rows.map Grid.ofRows
private theorem box11105_15_gram19_run0_eq : (box11105_15_gram18_left.bind (run row11105Orientation.signs 32 0x9783875393ba5398b3a793a6a376637272612130321063a972a6a37621766394a254637243729542934243212130321092a672a642762176a25443722130321072a642762176a2542130321072a64276a25472a642762176725472a675a4617497ba76ba74bab4a695a4a964)) = box11105_15_gram19_run0 := by decide +kernel

private def box11105_15_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_15_gram19_run0.bind (run row11105Orientation.signs 22 0x9783875393ba5398b3a793a6a376637272612130321063a972a6a37621766394a25463724372954293424321))).map Grid.toRows)
private def box11105_15_gram19_run32 : Option (Grid 12) := box11105_15_gram19_run32Rows.map Grid.ofRows
private theorem box11105_15_gram19_run32_eq : (box11105_15_gram19_run0.bind (run row11105Orientation.signs 22 0x9783875393ba5398b3a793a6a376637272612130321063a972a6a37621766394a25463724372954293424321)) = box11105_15_gram19_run32 := by decide +kernel

private theorem box11105_15_gram19_run : box11105_15_gram18_left.bind (run row11105Orientation.signs 54 0x9783875393ba5398b3a793a6a376637272612130321063a972a6a37621766394a254637243729542934243212130321092a672a642762176a25443722130321072a642762176a2542130321072a64276a25472a642762176725472a675a4617497ba76ba74bab4a695a4a964) = box11105_15_gram19_run32 :=
  run_from_eq row11105Orientation.signs 32 22 0x9783875393ba5398b3a793a6a376637272612130321063a972a6a37621766394a254637243729542934243212130321092a672a642762176a25443722130321072a642762176a2542130321072a64276a25472a642762176725472a675a4617497ba76ba74bab4a695a4a964 box11105_15_gram19_run0_eq (box11105_15_gram19_run32_eq)

def box11105_15_gram19 : Tree 12 := .close 54 0x9783875393ba5398b3a793a6a376637272612130321063a972a6a37621766394a254637243729542934243212130321092a672a642762176a25443722130321072a642762176a2542130321072a64276a25472a642762176725472a675a4617497ba76ba74bab4a695a4a964
private theorem box11105_15_gram19_checked : box11105_15_gram19.checkToFrom row11105Orientation.signs (fun _ => false) box11105_15_gram18_left = true :=
  Tree.checkToFrom_close_eq box11105_15_gram19_run (by decide +kernel)

private def box11105_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_15_gram18_right.bind (run row11105Orientation.signs 26 0x978387539372726121303210539792a672a6217695b4b5a495a475a461a4976474ba93baa6b9a9b6b9a6b4a672a6a17676a4a361))).map Grid.toRows)
private def box11105_15_gram20_run0 : Option (Grid 12) := box11105_15_gram20_run0Rows.map Grid.ofRows
private theorem box11105_15_gram20_run0_eq : (box11105_15_gram18_right.bind (run row11105Orientation.signs 26 0x978387539372726121303210539792a672a6217695b4b5a495a475a461a4976474ba93baa6b9a9b6b9a6b4a672a6a17676a4a361)) = box11105_15_gram20_run0 := by decide +kernel

private theorem box11105_15_gram20_run : box11105_15_gram18_right.bind (run row11105Orientation.signs 26 0x978387539372726121303210539792a672a6217695b4b5a495a475a461a4976474ba93baa6b9a9b6b9a6b4a672a6a17676a4a361) = box11105_15_gram20_run0 :=
  box11105_15_gram20_run0_eq

def box11105_15_gram20 : Tree 12 := .close 26 0x978387539372726121303210539792a672a6217695b4b5a495a475a461a4976474ba93baa6b9a9b6b9a6b4a672a6a17676a4a361
private theorem box11105_15_gram20_checked : box11105_15_gram20.checkToFrom row11105Orientation.signs (fun _ => false) box11105_15_gram18_right = true :=
  Tree.checkToFrom_close_eq box11105_15_gram20_run (by decide +kernel)

def box11105_15_gram18 : Tree 12 := .split 4 0x725475a4a2545342 6 10 (-76868389647373) box11105_15_gram19 box11105_15_gram20
private theorem box11105_15_gram18_checked : box11105_15_gram18.checkToFrom row11105Orientation.signs (fun _ => false) box11105_15_gram14_right = true :=
  Tree.checkToFrom_split_eq box11105_15_gram18_run box11105_15_gram18_left_eq box11105_15_gram18_right_eq box11105_15_gram19_checked box11105_15_gram20_checked

def box11105_15_gram14 : Tree 12 := .split 11 0x76ba72b6a674b25474bab4a6a67474bab4a663a4a164 4 5 (54115077325440) box11105_15_gram15 box11105_15_gram18
private theorem box11105_15_gram14_checked : box11105_15_gram14.checkToFrom row11105Orientation.signs (fun _ => false) box11105_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box11105_15_gram14_run box11105_15_gram14_left_eq box11105_15_gram14_right_eq box11105_15_gram15_checked box11105_15_gram18_checked

def box11105_15_gram4 : Tree 12 := .split 0 0x0 6 10 (-89702118311492) box11105_15_gram5 box11105_15_gram14
private theorem box11105_15_gram4_checked : box11105_15_gram4.checkToFrom row11105Orientation.signs (fun _ => false) box11105_15_gram3_left = true :=
  Tree.checkToFrom_split_eq box11105_15_gram4_run box11105_15_gram4_left_eq box11105_15_gram4_right_eq box11105_15_gram5_checked box11105_15_gram14_checked

private def box11105_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_15_gram3_right.bind (run row11105Orientation.signs 2 0x82545342))).map Grid.toRows)
private def box11105_15_gram21_run0 : Option (Grid 12) := box11105_15_gram21_run0Rows.map Grid.ofRows
private theorem box11105_15_gram21_run0_eq : (box11105_15_gram3_right.bind (run row11105Orientation.signs 2 0x82545342)) = box11105_15_gram21_run0 := by decide +kernel

private theorem box11105_15_gram21_run : box11105_15_gram3_right.bind (run row11105Orientation.signs 2 0x82545342) = box11105_15_gram21_run0 :=
  box11105_15_gram21_run0_eq

private def box11105_15_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_15_gram21_run0 0 0 6 10 (-89702118311492) false).map Grid.toRows)
private def box11105_15_gram21_left : Option (Grid 12) := box11105_15_gram21_leftRows.map Grid.ofRows
private theorem box11105_15_gram21_left_eq : splitChild? row11105Orientation.signs box11105_15_gram21_run0 0 0 6 10 (-89702118311492) false = box11105_15_gram21_left := by decide +kernel

private def box11105_15_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_15_gram21_run0 0 0 6 10 (-89702118311492) true).map Grid.toRows)
private def box11105_15_gram21_right : Option (Grid 12) := box11105_15_gram21_rightRows.map Grid.ofRows
private theorem box11105_15_gram21_right_eq : splitChild? row11105Orientation.signs box11105_15_gram21_run0 0 0 6 10 (-89702118311492) true = box11105_15_gram21_right := by decide +kernel

private theorem box11105_15_gram22_run : box11105_15_gram21_left.bind (run row11105Orientation.signs 0 0x0) = box11105_15_gram21_left :=
  run_from_zero row11105Orientation.signs 0 box11105_15_gram21_left

private def box11105_15_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_15_gram21_left 0 0 4 5 (94837464822536) false).map Grid.toRows)
private def box11105_15_gram22_left : Option (Grid 12) := box11105_15_gram22_leftRows.map Grid.ofRows
private theorem box11105_15_gram22_left_eq : splitChild? row11105Orientation.signs box11105_15_gram21_left 0 0 4 5 (94837464822536) false = box11105_15_gram22_left := by decide +kernel

private def box11105_15_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_15_gram21_left 0 0 4 5 (94837464822536) true).map Grid.toRows)
private def box11105_15_gram22_right : Option (Grid 12) := box11105_15_gram22_rightRows.map Grid.ofRows
private theorem box11105_15_gram22_right_eq : splitChild? row11105Orientation.signs box11105_15_gram21_left 0 0 4 5 (94837464822536) true = box11105_15_gram22_right := by decide +kernel

private def box11105_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_15_gram22_left.bind (run row11105Orientation.signs 1 0xa254))).map Grid.toRows)
private def box11105_15_gram23_run0 : Option (Grid 12) := box11105_15_gram23_run0Rows.map Grid.ofRows
private theorem box11105_15_gram23_run0_eq : (box11105_15_gram22_left.bind (run row11105Orientation.signs 1 0xa254)) = box11105_15_gram23_run0 := by decide +kernel

private theorem box11105_15_gram23_run : box11105_15_gram22_left.bind (run row11105Orientation.signs 1 0xa254) = box11105_15_gram23_run0 :=
  box11105_15_gram23_run0_eq

private def box11105_15_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_15_gram23_run0 0 0 6 10 (-105512082966050) false).map Grid.toRows)
private def box11105_15_gram23_left : Option (Grid 12) := box11105_15_gram23_leftRows.map Grid.ofRows
private theorem box11105_15_gram23_left_eq : splitChild? row11105Orientation.signs box11105_15_gram23_run0 0 0 6 10 (-105512082966050) false = box11105_15_gram23_left := by decide +kernel

private def box11105_15_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_15_gram23_run0 0 0 6 10 (-105512082966050) true).map Grid.toRows)
private def box11105_15_gram23_right : Option (Grid 12) := box11105_15_gram23_rightRows.map Grid.ofRows
private theorem box11105_15_gram23_right_eq : splitChild? row11105Orientation.signs box11105_15_gram23_run0 0 0 6 10 (-105512082966050) true = box11105_15_gram23_right := by decide +kernel

private def box11105_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_15_gram23_left.bind (run row11105Orientation.signs 23 0x9873875397ba93bab3a9b3a75397b9a697a6a37695a475a4a96476ba74baa6b763b7b3a7b4a676baa6b776ba63a2))).map Grid.toRows)
private def box11105_15_gram24_run0 : Option (Grid 12) := box11105_15_gram24_run0Rows.map Grid.ofRows
private theorem box11105_15_gram24_run0_eq : (box11105_15_gram23_left.bind (run row11105Orientation.signs 23 0x9873875397ba93bab3a9b3a75397b9a697a6a37695a475a4a96476ba74baa6b763b7b3a7b4a676baa6b776ba63a2)) = box11105_15_gram24_run0 := by decide +kernel

private theorem box11105_15_gram24_run : box11105_15_gram23_left.bind (run row11105Orientation.signs 23 0x9873875397ba93bab3a9b3a75397b9a697a6a37695a475a4a96476ba74baa6b763b7b3a7b4a676baa6b776ba63a2) = box11105_15_gram24_run0 :=
  box11105_15_gram24_run0_eq

def box11105_15_gram24 : Tree 12 := .close 23 0x9873875397ba93bab3a9b3a75397b9a697a6a37695a475a4a96476ba74baa6b763b7b3a7b4a676baa6b776ba63a2
private theorem box11105_15_gram24_checked : box11105_15_gram24.checkToFrom row11105Orientation.signs (fun _ => false) box11105_15_gram23_left = true :=
  Tree.checkToFrom_close_eq box11105_15_gram24_run (by decide +kernel)

private def box11105_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_15_gram23_right.bind (run row11105Orientation.signs 9 0x72a672a575a497ba76ba74bab4a6a964a164))).map Grid.toRows)
private def box11105_15_gram25_run0 : Option (Grid 12) := box11105_15_gram25_run0Rows.map Grid.ofRows
private theorem box11105_15_gram25_run0_eq : (box11105_15_gram23_right.bind (run row11105Orientation.signs 9 0x72a672a575a497ba76ba74bab4a6a964a164)) = box11105_15_gram25_run0 := by decide +kernel

private theorem box11105_15_gram25_run : box11105_15_gram23_right.bind (run row11105Orientation.signs 9 0x72a672a575a497ba76ba74bab4a6a964a164) = box11105_15_gram25_run0 :=
  box11105_15_gram25_run0_eq

private def box11105_15_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_15_gram25_run0 0 0 4 5 (84656867948262) false).map Grid.toRows)
private def box11105_15_gram25_left : Option (Grid 12) := box11105_15_gram25_leftRows.map Grid.ofRows
private theorem box11105_15_gram25_left_eq : splitChild? row11105Orientation.signs box11105_15_gram25_run0 0 0 4 5 (84656867948262) false = box11105_15_gram25_left := by decide +kernel

private def box11105_15_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_15_gram25_run0 0 0 4 5 (84656867948262) true).map Grid.toRows)
private def box11105_15_gram25_right : Option (Grid 12) := box11105_15_gram25_rightRows.map Grid.ofRows
private theorem box11105_15_gram25_right_eq : splitChild? row11105Orientation.signs box11105_15_gram25_run0 0 0 4 5 (84656867948262) true = box11105_15_gram25_right := by decide +kernel

private def box11105_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_15_gram25_left.bind (run row11105Orientation.signs 32 0x987393a2a372726187908740213032107098217697839073875393a2a372534290427042703272619041403143212130321092a672a642762176a25490a24372a04240212130321084a972a642762176a2549052504292a672a6427695a475a4a2547254))).map Grid.toRows)
private def box11105_15_gram26_run0 : Option (Grid 12) := box11105_15_gram26_run0Rows.map Grid.ofRows
private theorem box11105_15_gram26_run0_eq : (box11105_15_gram25_left.bind (run row11105Orientation.signs 32 0x987393a2a372726187908740213032107098217697839073875393a2a372534290427042703272619041403143212130321092a672a642762176a25490a24372a04240212130321084a972a642762176a2549052504292a672a6427695a475a4a2547254)) = box11105_15_gram26_run0 := by decide +kernel

private def box11105_15_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_15_gram26_run0.bind (run row11105Orientation.signs 18 0x987393a2a372726187908740213032107098217697839073875393a2a372534290427042))).map Grid.toRows)
private def box11105_15_gram26_run32 : Option (Grid 12) := box11105_15_gram26_run32Rows.map Grid.ofRows
private theorem box11105_15_gram26_run32_eq : (box11105_15_gram26_run0.bind (run row11105Orientation.signs 18 0x987393a2a372726187908740213032107098217697839073875393a2a372534290427042)) = box11105_15_gram26_run32 := by decide +kernel

private theorem box11105_15_gram26_run : box11105_15_gram25_left.bind (run row11105Orientation.signs 50 0x987393a2a372726187908740213032107098217697839073875393a2a372534290427042703272619041403143212130321092a672a642762176a25490a24372a04240212130321084a972a642762176a2549052504292a672a6427695a475a4a2547254) = box11105_15_gram26_run32 :=
  run_from_eq row11105Orientation.signs 32 18 0x987393a2a372726187908740213032107098217697839073875393a2a372534290427042703272619041403143212130321092a672a642762176a25490a24372a04240212130321084a972a642762176a2549052504292a672a6427695a475a4a2547254 box11105_15_gram26_run0_eq (box11105_15_gram26_run32_eq)

def box11105_15_gram26 : Tree 12 := .close 50 0x987393a2a372726187908740213032107098217697839073875393a2a372534290427042703272619041403143212130321092a672a642762176a25490a24372a04240212130321084a972a642762176a2549052504292a672a6427695a475a4a2547254
private theorem box11105_15_gram26_checked : box11105_15_gram26.checkToFrom row11105Orientation.signs (fun _ => false) box11105_15_gram25_left = true :=
  Tree.checkToFrom_close_eq box11105_15_gram26_run (by decide +kernel)

private def box11105_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_15_gram25_right.bind (run row11105Orientation.signs 30 0x978393a2a372876172612130321092a672a661a48694a254a15481525142213032108496427621768694865484a972a672a575a465a451a4a2548254))).map Grid.toRows)
private def box11105_15_gram27_run0 : Option (Grid 12) := box11105_15_gram27_run0Rows.map Grid.ofRows
private theorem box11105_15_gram27_run0_eq : (box11105_15_gram25_right.bind (run row11105Orientation.signs 30 0x978393a2a372876172612130321092a672a661a48694a254a15481525142213032108496427621768694865484a972a672a575a465a451a4a2548254)) = box11105_15_gram27_run0 := by decide +kernel

private theorem box11105_15_gram27_run : box11105_15_gram25_right.bind (run row11105Orientation.signs 30 0x978393a2a372876172612130321092a672a661a48694a254a15481525142213032108496427621768694865484a972a672a575a465a451a4a2548254) = box11105_15_gram27_run0 :=
  box11105_15_gram27_run0_eq

def box11105_15_gram27 : Tree 12 := .close 30 0x978393a2a372876172612130321092a672a661a48694a254a15481525142213032108496427621768694865484a972a672a575a465a451a4a2548254
private theorem box11105_15_gram27_checked : box11105_15_gram27.checkToFrom row11105Orientation.signs (fun _ => false) box11105_15_gram25_right = true :=
  Tree.checkToFrom_close_eq box11105_15_gram27_run (by decide +kernel)

def box11105_15_gram25 : Tree 12 := .split 9 0x72a672a575a497ba76ba74bab4a6a964a164 4 5 (84656867948262) box11105_15_gram26 box11105_15_gram27
private theorem box11105_15_gram25_checked : box11105_15_gram25.checkToFrom row11105Orientation.signs (fun _ => false) box11105_15_gram23_right = true :=
  Tree.checkToFrom_split_eq box11105_15_gram25_run box11105_15_gram25_left_eq box11105_15_gram25_right_eq box11105_15_gram26_checked box11105_15_gram27_checked

def box11105_15_gram23 : Tree 12 := .split 1 0xa254 6 10 (-105512082966050) box11105_15_gram24 box11105_15_gram25
private theorem box11105_15_gram23_checked : box11105_15_gram23.checkToFrom row11105Orientation.signs (fun _ => false) box11105_15_gram22_left = true :=
  Tree.checkToFrom_split_eq box11105_15_gram23_run box11105_15_gram23_left_eq box11105_15_gram23_right_eq box11105_15_gram24_checked box11105_15_gram25_checked

private def box11105_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_15_gram22_right.bind (run row11105Orientation.signs 4 0x86948452534242a5))).map Grid.toRows)
private def box11105_15_gram28_run0 : Option (Grid 12) := box11105_15_gram28_run0Rows.map Grid.ofRows
private theorem box11105_15_gram28_run0_eq : (box11105_15_gram22_right.bind (run row11105Orientation.signs 4 0x86948452534242a5)) = box11105_15_gram28_run0 := by decide +kernel

private theorem box11105_15_gram28_run : box11105_15_gram22_right.bind (run row11105Orientation.signs 4 0x86948452534242a5) = box11105_15_gram28_run0 :=
  box11105_15_gram28_run0_eq

private def box11105_15_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_15_gram28_run0 0 0 6 10 (-105512082966050) false).map Grid.toRows)
private def box11105_15_gram28_left : Option (Grid 12) := box11105_15_gram28_leftRows.map Grid.ofRows
private theorem box11105_15_gram28_left_eq : splitChild? row11105Orientation.signs box11105_15_gram28_run0 0 0 6 10 (-105512082966050) false = box11105_15_gram28_left := by decide +kernel

private def box11105_15_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_15_gram28_run0 0 0 6 10 (-105512082966050) true).map Grid.toRows)
private def box11105_15_gram28_right : Option (Grid 12) := box11105_15_gram28_rightRows.map Grid.ofRows
private theorem box11105_15_gram28_right_eq : splitChild? row11105Orientation.signs box11105_15_gram28_run0 0 0 6 10 (-105512082966050) true = box11105_15_gram28_right := by decide +kernel

private def box11105_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_15_gram28_left.bind (run row11105Orientation.signs 25 0x9873875397ba93ba53a9a3b7b3a7b9a695a4a96493bab3a9a6b7a3b7b3a793b5b39575a476ba74bab9a6b4a693b595a4a964))).map Grid.toRows)
private def box11105_15_gram29_run0 : Option (Grid 12) := box11105_15_gram29_run0Rows.map Grid.ofRows
private theorem box11105_15_gram29_run0_eq : (box11105_15_gram28_left.bind (run row11105Orientation.signs 25 0x9873875397ba93ba53a9a3b7b3a7b9a695a4a96493bab3a9a6b7a3b7b3a793b5b39575a476ba74bab9a6b4a693b595a4a964)) = box11105_15_gram29_run0 := by decide +kernel

private theorem box11105_15_gram29_run : box11105_15_gram28_left.bind (run row11105Orientation.signs 25 0x9873875397ba93ba53a9a3b7b3a7b9a695a4a96493bab3a9a6b7a3b7b3a793b5b39575a476ba74bab9a6b4a693b595a4a964) = box11105_15_gram29_run0 :=
  box11105_15_gram29_run0_eq

def box11105_15_gram29 : Tree 12 := .close 25 0x9873875397ba93ba53a9a3b7b3a7b9a695a4a96493bab3a9a6b7a3b7b3a793b5b39575a476ba74bab9a6b4a693b595a4a964
private theorem box11105_15_gram29_checked : box11105_15_gram29.checkToFrom row11105Orientation.signs (fun _ => false) box11105_15_gram28_left = true :=
  Tree.checkToFrom_close_eq box11105_15_gram29_run (by decide +kernel)

private def box11105_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_15_gram28_right.bind (run row11105Orientation.signs 32 0x978393baa3b7b3a7a39797838761b3a9a3b7b3959375869453979783876175a9849693b581b5b5a475a4b1a4a174b854865497ba76ba74bab8a9b4a695a465a451a4a964a164))).map Grid.toRows)
private def box11105_15_gram30_run0 : Option (Grid 12) := box11105_15_gram30_run0Rows.map Grid.ofRows
private theorem box11105_15_gram30_run0_eq : (box11105_15_gram28_right.bind (run row11105Orientation.signs 32 0x978393baa3b7b3a7a39797838761b3a9a3b7b3959375869453979783876175a9849693b581b5b5a475a4b1a4a174b854865497ba76ba74bab8a9b4a695a465a451a4a964a164)) = box11105_15_gram30_run0 := by decide +kernel

private def box11105_15_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_15_gram30_run0.bind (run row11105Orientation.signs 3 0x978393baa3b7))).map Grid.toRows)
private def box11105_15_gram30_run32 : Option (Grid 12) := box11105_15_gram30_run32Rows.map Grid.ofRows
private theorem box11105_15_gram30_run32_eq : (box11105_15_gram30_run0.bind (run row11105Orientation.signs 3 0x978393baa3b7)) = box11105_15_gram30_run32 := by decide +kernel

private theorem box11105_15_gram30_run : box11105_15_gram28_right.bind (run row11105Orientation.signs 35 0x978393baa3b7b3a7a39797838761b3a9a3b7b3959375869453979783876175a9849693b581b5b5a475a4b1a4a174b854865497ba76ba74bab8a9b4a695a465a451a4a964a164) = box11105_15_gram30_run32 :=
  run_from_eq row11105Orientation.signs 32 3 0x978393baa3b7b3a7a39797838761b3a9a3b7b3959375869453979783876175a9849693b581b5b5a475a4b1a4a174b854865497ba76ba74bab8a9b4a695a465a451a4a964a164 box11105_15_gram30_run0_eq (box11105_15_gram30_run32_eq)

def box11105_15_gram30 : Tree 12 := .close 35 0x978393baa3b7b3a7a39797838761b3a9a3b7b3959375869453979783876175a9849693b581b5b5a475a4b1a4a174b854865497ba76ba74bab8a9b4a695a465a451a4a964a164
private theorem box11105_15_gram30_checked : box11105_15_gram30.checkToFrom row11105Orientation.signs (fun _ => false) box11105_15_gram28_right = true :=
  Tree.checkToFrom_close_eq box11105_15_gram30_run (by decide +kernel)

def box11105_15_gram28 : Tree 12 := .split 4 0x86948452534242a5 6 10 (-105512082966050) box11105_15_gram29 box11105_15_gram30
private theorem box11105_15_gram28_checked : box11105_15_gram28.checkToFrom row11105Orientation.signs (fun _ => false) box11105_15_gram22_right = true :=
  Tree.checkToFrom_split_eq box11105_15_gram28_run box11105_15_gram28_left_eq box11105_15_gram28_right_eq box11105_15_gram29_checked box11105_15_gram30_checked

def box11105_15_gram22 : Tree 12 := .split 0 0x0 4 5 (94837464822536) box11105_15_gram23 box11105_15_gram28
private theorem box11105_15_gram22_checked : box11105_15_gram22.checkToFrom row11105Orientation.signs (fun _ => false) box11105_15_gram21_left = true :=
  Tree.checkToFrom_split_eq box11105_15_gram22_run box11105_15_gram22_left_eq box11105_15_gram22_right_eq box11105_15_gram23_checked box11105_15_gram28_checked

private def box11105_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_15_gram21_right.bind (run row11105Orientation.signs 12 0x976497ba76baa96474bab4a651a4a674a17474bab4a6a164))).map Grid.toRows)
private def box11105_15_gram31_run0 : Option (Grid 12) := box11105_15_gram31_run0Rows.map Grid.ofRows
private theorem box11105_15_gram31_run0_eq : (box11105_15_gram21_right.bind (run row11105Orientation.signs 12 0x976497ba76baa96474bab4a651a4a674a17474bab4a6a164)) = box11105_15_gram31_run0 := by decide +kernel

private theorem box11105_15_gram31_run : box11105_15_gram21_right.bind (run row11105Orientation.signs 12 0x976497ba76baa96474bab4a651a4a674a17474bab4a6a164) = box11105_15_gram31_run0 :=
  box11105_15_gram31_run0_eq

private def box11105_15_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_15_gram31_run0 0 0 4 5 (94837464822536) false).map Grid.toRows)
private def box11105_15_gram31_left : Option (Grid 12) := box11105_15_gram31_leftRows.map Grid.ofRows
private theorem box11105_15_gram31_left_eq : splitChild? row11105Orientation.signs box11105_15_gram31_run0 0 0 4 5 (94837464822536) false = box11105_15_gram31_left := by decide +kernel

private def box11105_15_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_15_gram31_run0 0 0 4 5 (94837464822536) true).map Grid.toRows)
private def box11105_15_gram31_right : Option (Grid 12) := box11105_15_gram31_rightRows.map Grid.ofRows
private theorem box11105_15_gram31_right_eq : splitChild? row11105Orientation.signs box11105_15_gram31_run0 0 0 4 5 (94837464822536) true = box11105_15_gram31_right := by decide +kernel

private def box11105_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_15_gram31_left.bind (run row11105Orientation.signs 5 0x725443a272a575a4a254))).map Grid.toRows)
private def box11105_15_gram32_run0 : Option (Grid 12) := box11105_15_gram32_run0Rows.map Grid.ofRows
private theorem box11105_15_gram32_run0_eq : (box11105_15_gram31_left.bind (run row11105Orientation.signs 5 0x725443a272a575a4a254)) = box11105_15_gram32_run0 := by decide +kernel

private theorem box11105_15_gram32_run : box11105_15_gram31_left.bind (run row11105Orientation.signs 5 0x725443a272a575a4a254) = box11105_15_gram32_run0 :=
  box11105_15_gram32_run0_eq

private def box11105_15_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_15_gram32_run0 0 0 6 10 (-76868389647373) false).map Grid.toRows)
private def box11105_15_gram32_left : Option (Grid 12) := box11105_15_gram32_leftRows.map Grid.ofRows
private theorem box11105_15_gram32_left_eq : splitChild? row11105Orientation.signs box11105_15_gram32_run0 0 0 6 10 (-76868389647373) false = box11105_15_gram32_left := by decide +kernel

private def box11105_15_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_15_gram32_run0 0 0 6 10 (-76868389647373) true).map Grid.toRows)
private def box11105_15_gram32_right : Option (Grid 12) := box11105_15_gram32_rightRows.map Grid.ofRows
private theorem box11105_15_gram32_right_eq : splitChild? row11105Orientation.signs box11105_15_gram32_run0 0 0 6 10 (-76868389647373) true = box11105_15_gram32_right := by decide +kernel

private def box11105_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_15_gram32_left.bind (run row11105Orientation.signs 29 0x97839372876172612130321092a672a68694a25481522130321084a997a6a8964276217686946174865497ba76ba74ba84a9b4a672a665a4a964))).map Grid.toRows)
private def box11105_15_gram33_run0 : Option (Grid 12) := box11105_15_gram33_run0Rows.map Grid.ofRows
private theorem box11105_15_gram33_run0_eq : (box11105_15_gram32_left.bind (run row11105Orientation.signs 29 0x97839372876172612130321092a672a68694a25481522130321084a997a6a8964276217686946174865497ba76ba74ba84a9b4a672a665a4a964)) = box11105_15_gram33_run0 := by decide +kernel

private theorem box11105_15_gram33_run : box11105_15_gram32_left.bind (run row11105Orientation.signs 29 0x97839372876172612130321092a672a68694a25481522130321084a997a6a8964276217686946174865497ba76ba74ba84a9b4a672a665a4a964) = box11105_15_gram33_run0 :=
  box11105_15_gram33_run0_eq

def box11105_15_gram33 : Tree 12 := .close 29 0x97839372876172612130321092a672a68694a25481522130321084a997a6a8964276217686946174865497ba76ba74ba84a9b4a672a665a4a964
private theorem box11105_15_gram33_checked : box11105_15_gram33.checkToFrom row11105Orientation.signs (fun _ => false) box11105_15_gram32_left = true :=
  Tree.checkToFrom_close_eq box11105_15_gram33_run (by decide +kernel)

private def box11105_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_15_gram32_right.bind (run row11105Orientation.signs 32 0x312032a9a3b7b3a7a39792a6a376217693b5b395b37595b4b5a475a4b9649764a254957393726372a3615341321097ba74baa9b697a6b4a692a672a64276217676a451a4a164))).map Grid.toRows)
private def box11105_15_gram34_run0 : Option (Grid 12) := box11105_15_gram34_run0Rows.map Grid.ofRows
private theorem box11105_15_gram34_run0_eq : (box11105_15_gram32_right.bind (run row11105Orientation.signs 32 0x312032a9a3b7b3a7a39792a6a376217693b5b395b37595b4b5a475a4b9649764a254957393726372a3615341321097ba74baa9b697a6b4a692a672a64276217676a451a4a164)) = box11105_15_gram34_run0 := by decide +kernel

private def box11105_15_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_15_gram34_run0.bind (run row11105Orientation.signs 3 0x312032a9a3b7))).map Grid.toRows)
private def box11105_15_gram34_run32 : Option (Grid 12) := box11105_15_gram34_run32Rows.map Grid.ofRows
private theorem box11105_15_gram34_run32_eq : (box11105_15_gram34_run0.bind (run row11105Orientation.signs 3 0x312032a9a3b7)) = box11105_15_gram34_run32 := by decide +kernel

private theorem box11105_15_gram34_run : box11105_15_gram32_right.bind (run row11105Orientation.signs 35 0x312032a9a3b7b3a7a39792a6a376217693b5b395b37595b4b5a475a4b9649764a254957393726372a3615341321097ba74baa9b697a6b4a692a672a64276217676a451a4a164) = box11105_15_gram34_run32 :=
  run_from_eq row11105Orientation.signs 32 3 0x312032a9a3b7b3a7a39792a6a376217693b5b395b37595b4b5a475a4b9649764a254957393726372a3615341321097ba74baa9b697a6b4a692a672a64276217676a451a4a164 box11105_15_gram34_run0_eq (box11105_15_gram34_run32_eq)

def box11105_15_gram34 : Tree 12 := .close 35 0x312032a9a3b7b3a7a39792a6a376217693b5b395b37595b4b5a475a4b9649764a254957393726372a3615341321097ba74baa9b697a6b4a692a672a64276217676a451a4a164
private theorem box11105_15_gram34_checked : box11105_15_gram34.checkToFrom row11105Orientation.signs (fun _ => false) box11105_15_gram32_right = true :=
  Tree.checkToFrom_close_eq box11105_15_gram34_run (by decide +kernel)

def box11105_15_gram32 : Tree 12 := .split 5 0x725443a272a575a4a254 6 10 (-76868389647373) box11105_15_gram33 box11105_15_gram34
private theorem box11105_15_gram32_checked : box11105_15_gram32.checkToFrom row11105Orientation.signs (fun _ => false) box11105_15_gram31_left = true :=
  Tree.checkToFrom_split_eq box11105_15_gram32_run box11105_15_gram32_left_eq box11105_15_gram32_right_eq box11105_15_gram33_checked box11105_15_gram34_checked

private def box11105_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_15_gram31_right.bind (run row11105Orientation.signs 12 0x42a5a2969254957393b5b3755341b5a495a475a451a44352))).map Grid.toRows)
private def box11105_15_gram35_run0 : Option (Grid 12) := box11105_15_gram35_run0Rows.map Grid.ofRows
private theorem box11105_15_gram35_run0_eq : (box11105_15_gram31_right.bind (run row11105Orientation.signs 12 0x42a5a2969254957393b5b3755341b5a495a475a451a44352)) = box11105_15_gram35_run0 := by decide +kernel

private theorem box11105_15_gram35_run : box11105_15_gram31_right.bind (run row11105Orientation.signs 12 0x42a5a2969254957393b5b3755341b5a495a475a451a44352) = box11105_15_gram35_run0 :=
  box11105_15_gram35_run0_eq

def box11105_15_gram35 : Tree 12 := .close 12 0x42a5a2969254957393b5b3755341b5a495a475a451a44352
private theorem box11105_15_gram35_checked : box11105_15_gram35.checkToFrom row11105Orientation.signs (fun _ => false) box11105_15_gram31_right = true :=
  Tree.checkToFrom_close_eq box11105_15_gram35_run (by decide +kernel)

def box11105_15_gram31 : Tree 12 := .split 12 0x976497ba76baa96474bab4a651a4a674a17474bab4a6a164 4 5 (94837464822536) box11105_15_gram32 box11105_15_gram35
private theorem box11105_15_gram31_checked : box11105_15_gram31.checkToFrom row11105Orientation.signs (fun _ => false) box11105_15_gram21_right = true :=
  Tree.checkToFrom_split_eq box11105_15_gram31_run box11105_15_gram31_left_eq box11105_15_gram31_right_eq box11105_15_gram32_checked box11105_15_gram35_checked

def box11105_15_gram21 : Tree 12 := .split 2 0x82545342 6 10 (-89702118311492) box11105_15_gram22 box11105_15_gram31
private theorem box11105_15_gram21_checked : box11105_15_gram21.checkToFrom row11105Orientation.signs (fun _ => false) box11105_15_gram3_right = true :=
  Tree.checkToFrom_split_eq box11105_15_gram21_run box11105_15_gram21_left_eq box11105_15_gram21_right_eq box11105_15_gram22_checked box11105_15_gram31_checked

def box11105_15_gram3 : Tree 12 := .split 0 0x0 4 5 (74476271073988) box11105_15_gram4 box11105_15_gram21
private theorem box11105_15_gram3_checked : box11105_15_gram3.checkToFrom row11105Orientation.signs (fun _ => false) box11105_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box11105_15_gram3_run box11105_15_gram3_left_eq box11105_15_gram3_right_eq box11105_15_gram4_checked box11105_15_gram21_checked

def box11105_15_gram1 : Tree 12 := .split 1 0x76ba 6 10 (-121322047620607) box11105_15_gram2 box11105_15_gram3
private theorem box11105_15_gram1_checked : box11105_15_gram1.checkToFrom row11105Orientation.signs (fun _ => false) box11105_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box11105_15_gram1_run box11105_15_gram1_left_eq box11105_15_gram1_right_eq box11105_15_gram2_checked box11105_15_gram3_checked

private def box11105_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_15_gram0_right.bind (run row11105Orientation.signs 32 0xba979783875393ba75b9a3b7b3a797838753534293baa3b7b3a743a5b395534293baa3b7b3a743a5b395a3b7b3a793b5b3959542a3b7b3a7549693b5b395956492646542a34253425432328042a58254))).map Grid.toRows)
private def box11105_15_gram36_run0 : Option (Grid 12) := box11105_15_gram36_run0Rows.map Grid.ofRows
private theorem box11105_15_gram36_run0_eq : (box11105_15_gram0_right.bind (run row11105Orientation.signs 32 0xba979783875393ba75b9a3b7b3a797838753534293baa3b7b3a743a5b395534293baa3b7b3a743a5b395a3b7b3a793b5b3959542a3b7b3a7549693b5b395956492646542a34253425432328042a58254)) = box11105_15_gram36_run0 := by decide +kernel

private def box11105_15_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_15_gram36_run0.bind (run row11105Orientation.signs 8 0xba979783875393ba75b9a3b7b3a79783))).map Grid.toRows)
private def box11105_15_gram36_run32 : Option (Grid 12) := box11105_15_gram36_run32Rows.map Grid.ofRows
private theorem box11105_15_gram36_run32_eq : (box11105_15_gram36_run0.bind (run row11105Orientation.signs 8 0xba979783875393ba75b9a3b7b3a79783)) = box11105_15_gram36_run32 := by decide +kernel

private theorem box11105_15_gram36_run : box11105_15_gram0_right.bind (run row11105Orientation.signs 40 0xba979783875393ba75b9a3b7b3a797838753534293baa3b7b3a743a5b395534293baa3b7b3a743a5b395a3b7b3a793b5b3959542a3b7b3a7549693b5b395956492646542a34253425432328042a58254) = box11105_15_gram36_run32 :=
  run_from_eq row11105Orientation.signs 32 8 0xba979783875393ba75b9a3b7b3a797838753534293baa3b7b3a743a5b395534293baa3b7b3a743a5b395a3b7b3a793b5b3959542a3b7b3a7549693b5b395956492646542a34253425432328042a58254 box11105_15_gram36_run0_eq (box11105_15_gram36_run32_eq)

def box11105_15_gram36 : Tree 12 := .close 40 0xba979783875393ba75b9a3b7b3a797838753534293baa3b7b3a743a5b395534293baa3b7b3a743a5b395a3b7b3a793b5b3959542a3b7b3a7549693b5b395956492646542a34253425432328042a58254
private theorem box11105_15_gram36_checked : box11105_15_gram36.checkToFrom row11105Orientation.signs (fun _ => false) box11105_15_gram0_right = true :=
  Tree.checkToFrom_close_eq box11105_15_gram36_run (by decide +kernel)

def box11105_15_gram0 : Tree 12 := .split 10 0xa3b7b3a775a9214097baa3b7b3a797a472a4a674 4 5 (115198658571085) box11105_15_gram1 box11105_15_gram36
private theorem box11105_15_gram0_checked : box11105_15_gram0.checkToFrom row11105Orientation.signs (fun _ => false) box11105_15_start = true :=
  Tree.checkToFrom_split_eq box11105_15_gram0_run box11105_15_gram0_left_eq box11105_15_gram0_right_eq box11105_15_gram1_checked box11105_15_gram36_checked

def box11105_15 : CoherenceTree 12 := .box box11105_15_gram0

theorem box11105_15_checked : box11105_15.withAngles row11105Pattern row11105Orientation.signs row11105Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11105Pattern) (s := row11105Orientation.signs) (cuts := row11105Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box11105_15_gram0)
    box11105_15_start_eq box11105_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
