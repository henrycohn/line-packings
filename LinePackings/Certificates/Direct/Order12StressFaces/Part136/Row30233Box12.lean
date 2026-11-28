module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30233Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30233Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30233 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30233_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30233Pattern row30233Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box30233_12_start : Option (Grid 12) := box30233_12_startRows.map Grid.ofRows
private theorem box30233_12_start_eq : (some (angleStart row30233Pattern row30233Cuts (208221114021707, 208590549928640))) = box30233_12_start := by decide +kernel

private def box30233_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_12_start.bind (run row30233Orientation.signs 4 0x3140a38660724031))).map Grid.toRows)
private def box30233_12_gram0_run0 : Option (Grid 12) := box30233_12_gram0_run0Rows.map Grid.ofRows
private theorem box30233_12_gram0_run0_eq : (box30233_12_start.bind (run row30233Orientation.signs 4 0x3140a38660724031)) = box30233_12_gram0_run0 := by decide +kernel

private theorem box30233_12_gram0_run : box30233_12_start.bind (run row30233Orientation.signs 4 0x3140a38660724031) = box30233_12_gram0_run0 :=
  box30233_12_gram0_run0_eq

private def box30233_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_12_gram0_run0 0 0 0 6 (131919912123289) false).map Grid.toRows)
private def box30233_12_gram0_left : Option (Grid 12) := box30233_12_gram0_leftRows.map Grid.ofRows
private theorem box30233_12_gram0_left_eq : splitChild? row30233Orientation.signs box30233_12_gram0_run0 0 0 0 6 (131919912123289) false = box30233_12_gram0_left := by decide +kernel

private def box30233_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_12_gram0_run0 0 0 0 6 (131919912123289) true).map Grid.toRows)
private def box30233_12_gram0_right : Option (Grid 12) := box30233_12_gram0_rightRows.map Grid.ofRows
private theorem box30233_12_gram0_right_eq : splitChild? row30233Orientation.signs box30233_12_gram0_run0 0 0 0 6 (131919912123289) true = box30233_12_gram0_right := by decide +kernel

private def box30233_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_12_gram0_left.bind (run row30233Orientation.signs 4 0xa0638063a3623260))).map Grid.toRows)
private def box30233_12_gram1_run0 : Option (Grid 12) := box30233_12_gram1_run0Rows.map Grid.ofRows
private theorem box30233_12_gram1_run0_eq : (box30233_12_gram0_left.bind (run row30233Orientation.signs 4 0xa0638063a3623260)) = box30233_12_gram1_run0 := by decide +kernel

private theorem box30233_12_gram1_run : box30233_12_gram0_left.bind (run row30233Orientation.signs 4 0xa0638063a3623260) = box30233_12_gram1_run0 :=
  box30233_12_gram1_run0_eq

private def box30233_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_12_gram1_run0 0 0 1 3 (81729521715704) false).map Grid.toRows)
private def box30233_12_gram1_left : Option (Grid 12) := box30233_12_gram1_leftRows.map Grid.ofRows
private theorem box30233_12_gram1_left_eq : splitChild? row30233Orientation.signs box30233_12_gram1_run0 0 0 1 3 (81729521715704) false = box30233_12_gram1_left := by decide +kernel

private def box30233_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_12_gram1_run0 0 0 1 3 (81729521715704) true).map Grid.toRows)
private def box30233_12_gram1_right : Option (Grid 12) := box30233_12_gram1_rightRows.map Grid.ofRows
private theorem box30233_12_gram1_right_eq : splitChild? row30233Orientation.signs box30233_12_gram1_run0 0 0 1 3 (81729521715704) true = box30233_12_gram1_right := by decide +kernel

private theorem box30233_12_gram2_run : box30233_12_gram1_left.bind (run row30233Orientation.signs 0 0x0) = box30233_12_gram1_left :=
  run_from_zero row30233Orientation.signs 0 box30233_12_gram1_left

private def box30233_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_12_gram1_left 0 0 0 6 (93584593220613) false).map Grid.toRows)
private def box30233_12_gram2_left : Option (Grid 12) := box30233_12_gram2_leftRows.map Grid.ofRows
private theorem box30233_12_gram2_left_eq : splitChild? row30233Orientation.signs box30233_12_gram1_left 0 0 0 6 (93584593220613) false = box30233_12_gram2_left := by decide +kernel

private def box30233_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_12_gram1_left 0 0 0 6 (93584593220613) true).map Grid.toRows)
private def box30233_12_gram2_right : Option (Grid 12) := box30233_12_gram2_rightRows.map Grid.ofRows
private theorem box30233_12_gram2_right_eq : splitChild? row30233Orientation.signs box30233_12_gram1_left 0 0 0 6 (93584593220613) true = box30233_12_gram2_right := by decide +kernel

private def box30233_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_12_gram2_left.bind (run row30233Orientation.signs 32 0xb18381b08130b31080a6a086b083867387a2a6708760823080a6a086867387a2a072823082a680a6a67087608230a086a67080a6a0867063a0726072a0627263a063806370633260))).map Grid.toRows)
private def box30233_12_gram3_run0 : Option (Grid 12) := box30233_12_gram3_run0Rows.map Grid.ofRows
private theorem box30233_12_gram3_run0_eq : (box30233_12_gram2_left.bind (run row30233Orientation.signs 32 0xb18381b08130b31080a6a086b083867387a2a6708760823080a6a086867387a2a072823082a680a6a67087608230a086a67080a6a0867063a0726072a0627263a063806370633260)) = box30233_12_gram3_run0 := by decide +kernel

private def box30233_12_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_12_gram3_run0.bind (run row30233Orientation.signs 4 0xb18381b08130b310))).map Grid.toRows)
private def box30233_12_gram3_run32 : Option (Grid 12) := box30233_12_gram3_run32Rows.map Grid.ofRows
private theorem box30233_12_gram3_run32_eq : (box30233_12_gram3_run0.bind (run row30233Orientation.signs 4 0xb18381b08130b310)) = box30233_12_gram3_run32 := by decide +kernel

private theorem box30233_12_gram3_run : box30233_12_gram2_left.bind (run row30233Orientation.signs 36 0xb18381b08130b31080a6a086b083867387a2a6708760823080a6a086867387a2a072823082a680a6a67087608230a086a67080a6a0867063a0726072a0627263a063806370633260) = box30233_12_gram3_run32 :=
  run_from_eq row30233Orientation.signs 32 4 0xb18381b08130b31080a6a086b083867387a2a6708760823080a6a086867387a2a072823082a680a6a67087608230a086a67080a6a0867063a0726072a0627263a063806370633260 box30233_12_gram3_run0_eq (box30233_12_gram3_run32_eq)

def box30233_12_gram3 : Tree 12 := .close 36 0xb18381b08130b31080a6a086b083867387a2a6708760823080a6a086867387a2a072823082a680a6a67087608230a086a67080a6a0867063a0726072a0627263a063806370633260
private theorem box30233_12_gram3_checked : box30233_12_gram3.checkToFrom row30233Orientation.signs (fun _ => false) box30233_12_gram2_left = true :=
  Tree.checkToFrom_close_eq box30233_12_gram3_run (by decide +kernel)

private def box30233_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_12_gram2_right.bind (run row30233Orientation.signs 8 0xb083813080a6a086a07280a67063a062))).map Grid.toRows)
private def box30233_12_gram4_run0 : Option (Grid 12) := box30233_12_gram4_run0Rows.map Grid.ofRows
private theorem box30233_12_gram4_run0_eq : (box30233_12_gram2_right.bind (run row30233Orientation.signs 8 0xb083813080a6a086a07280a67063a062)) = box30233_12_gram4_run0 := by decide +kernel

private theorem box30233_12_gram4_run : box30233_12_gram2_right.bind (run row30233Orientation.signs 8 0xb083813080a6a086a07280a67063a062) = box30233_12_gram4_run0 :=
  box30233_12_gram4_run0_eq

private def box30233_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_12_gram4_run0 0 0 1 3 (54158841600081) false).map Grid.toRows)
private def box30233_12_gram4_left : Option (Grid 12) := box30233_12_gram4_leftRows.map Grid.ofRows
private theorem box30233_12_gram4_left_eq : splitChild? row30233Orientation.signs box30233_12_gram4_run0 0 0 1 3 (54158841600081) false = box30233_12_gram4_left := by decide +kernel

private def box30233_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_12_gram4_run0 0 0 1 3 (54158841600081) true).map Grid.toRows)
private def box30233_12_gram4_right : Option (Grid 12) := box30233_12_gram4_rightRows.map Grid.ofRows
private theorem box30233_12_gram4_right_eq : splitChild? row30233Orientation.signs box30233_12_gram4_run0 0 0 1 3 (54158841600081) true = box30233_12_gram4_right := by decide +kernel

private def box30233_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_12_gram4_left.bind (run row30233Orientation.signs 9 0xb183b310b083b391b183b39181b09143b041))).map Grid.toRows)
private def box30233_12_gram5_run0 : Option (Grid 12) := box30233_12_gram5_run0Rows.map Grid.ofRows
private theorem box30233_12_gram5_run0_eq : (box30233_12_gram4_left.bind (run row30233Orientation.signs 9 0xb183b310b083b391b183b39181b09143b041)) = box30233_12_gram5_run0 := by decide +kernel

private theorem box30233_12_gram5_run : box30233_12_gram4_left.bind (run row30233Orientation.signs 9 0xb183b310b083b391b183b39181b09143b041) = box30233_12_gram5_run0 :=
  box30233_12_gram5_run0_eq

def box30233_12_gram5 : Tree 12 := .close 9 0xb183b310b083b391b183b39181b09143b041
private theorem box30233_12_gram5_checked : box30233_12_gram5.checkToFrom row30233Orientation.signs (fun _ => false) box30233_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box30233_12_gram5_run (by decide +kernel)

private def box30233_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_12_gram4_right.bind (run row30233Orientation.signs 2 0xb1838130))).map Grid.toRows)
private def box30233_12_gram6_run0 : Option (Grid 12) := box30233_12_gram6_run0Rows.map Grid.ofRows
private theorem box30233_12_gram6_run0_eq : (box30233_12_gram4_right.bind (run row30233Orientation.signs 2 0xb1838130)) = box30233_12_gram6_run0 := by decide +kernel

private theorem box30233_12_gram6_run : box30233_12_gram4_right.bind (run row30233Orientation.signs 2 0xb1838130) = box30233_12_gram6_run0 :=
  box30233_12_gram6_run0_eq

def box30233_12_gram6 : Tree 12 := .close 2 0xb1838130
private theorem box30233_12_gram6_checked : box30233_12_gram6.checkToFrom row30233Orientation.signs (fun _ => false) box30233_12_gram4_right = true :=
  Tree.checkToFrom_close_eq box30233_12_gram6_run (by decide +kernel)

def box30233_12_gram4 : Tree 12 := .split 8 0xb083813080a6a086a07280a67063a062 1 3 (54158841600081) box30233_12_gram5 box30233_12_gram6
private theorem box30233_12_gram4_checked : box30233_12_gram4.checkToFrom row30233Orientation.signs (fun _ => false) box30233_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box30233_12_gram4_run box30233_12_gram4_left_eq box30233_12_gram4_right_eq box30233_12_gram5_checked box30233_12_gram6_checked

def box30233_12_gram2 : Tree 12 := .split 0 0x0 0 6 (93584593220613) box30233_12_gram3 box30233_12_gram4
private theorem box30233_12_gram2_checked : box30233_12_gram2.checkToFrom row30233Orientation.signs (fun _ => false) box30233_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box30233_12_gram2_run box30233_12_gram2_left_eq box30233_12_gram2_right_eq box30233_12_gram3_checked box30233_12_gram4_checked

private def box30233_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_12_gram1_right.bind (run row30233Orientation.signs 23 0x21a771a5a163716361a2a172a362a162321021a6a18671a571636153532175205310a15250218130613021303210))).map Grid.toRows)
private def box30233_12_gram7_run0 : Option (Grid 12) := box30233_12_gram7_run0Rows.map Grid.ofRows
private theorem box30233_12_gram7_run0_eq : (box30233_12_gram1_right.bind (run row30233Orientation.signs 23 0x21a771a5a163716361a2a172a362a162321021a6a18671a571636153532175205310a15250218130613021303210)) = box30233_12_gram7_run0 := by decide +kernel

private theorem box30233_12_gram7_run : box30233_12_gram1_right.bind (run row30233Orientation.signs 23 0x21a771a5a163716361a2a172a362a162321021a6a18671a571636153532175205310a15250218130613021303210) = box30233_12_gram7_run0 :=
  box30233_12_gram7_run0_eq

def box30233_12_gram7 : Tree 12 := .close 23 0x21a771a5a163716361a2a172a362a162321021a6a18671a571636153532175205310a15250218130613021303210
private theorem box30233_12_gram7_checked : box30233_12_gram7.checkToFrom row30233Orientation.signs (fun _ => false) box30233_12_gram1_right = true :=
  Tree.checkToFrom_close_eq box30233_12_gram7_run (by decide +kernel)

def box30233_12_gram1 : Tree 12 := .split 4 0xa0638063a3623260 1 3 (81729521715704) box30233_12_gram2 box30233_12_gram7
private theorem box30233_12_gram1_checked : box30233_12_gram1.checkToFrom row30233Orientation.signs (fun _ => false) box30233_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box30233_12_gram1_run box30233_12_gram1_left_eq box30233_12_gram1_right_eq box30233_12_gram2_checked box30233_12_gram7_checked

private def box30233_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_12_gram0_right.bind (run row30233Orientation.signs 2 0x32707063))).map Grid.toRows)
private def box30233_12_gram8_run0 : Option (Grid 12) := box30233_12_gram8_run0Rows.map Grid.ofRows
private theorem box30233_12_gram8_run0_eq : (box30233_12_gram0_right.bind (run row30233Orientation.signs 2 0x32707063)) = box30233_12_gram8_run0 := by decide +kernel

private theorem box30233_12_gram8_run : box30233_12_gram0_right.bind (run row30233Orientation.signs 2 0x32707063) = box30233_12_gram8_run0 :=
  box30233_12_gram8_run0_eq

private def box30233_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_12_gram8_run0 0 0 1 3 (81729521715704) false).map Grid.toRows)
private def box30233_12_gram8_left : Option (Grid 12) := box30233_12_gram8_leftRows.map Grid.ofRows
private theorem box30233_12_gram8_left_eq : splitChild? row30233Orientation.signs box30233_12_gram8_run0 0 0 1 3 (81729521715704) false = box30233_12_gram8_left := by decide +kernel

private def box30233_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_12_gram8_run0 0 0 1 3 (81729521715704) true).map Grid.toRows)
private def box30233_12_gram8_right : Option (Grid 12) := box30233_12_gram8_rightRows.map Grid.ofRows
private theorem box30233_12_gram8_right_eq : splitChild? row30233Orientation.signs box30233_12_gram8_run0 0 0 1 3 (81729521715704) true = box30233_12_gram8_right := by decide +kernel

private theorem box30233_12_gram9_run : box30233_12_gram8_left.bind (run row30233Orientation.signs 0 0x0) = box30233_12_gram8_left :=
  run_from_zero row30233Orientation.signs 0 box30233_12_gram8_left

private def box30233_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_12_gram8_left 0 0 0 6 (170255231025964) false).map Grid.toRows)
private def box30233_12_gram9_left : Option (Grid 12) := box30233_12_gram9_leftRows.map Grid.ofRows
private theorem box30233_12_gram9_left_eq : splitChild? row30233Orientation.signs box30233_12_gram8_left 0 0 0 6 (170255231025964) false = box30233_12_gram9_left := by decide +kernel

private def box30233_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_12_gram8_left 0 0 0 6 (170255231025964) true).map Grid.toRows)
private def box30233_12_gram9_right : Option (Grid 12) := box30233_12_gram9_rightRows.map Grid.ofRows
private theorem box30233_12_gram9_right_eq : splitChild? row30233Orientation.signs box30233_12_gram8_left 0 0 0 6 (170255231025964) true = box30233_12_gram9_right := by decide +kernel

private def box30233_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_12_gram9_left.bind (run row30233Orientation.signs 10 0x8130b08380a6a062a063a3623270a07670633260))).map Grid.toRows)
private def box30233_12_gram10_run0 : Option (Grid 12) := box30233_12_gram10_run0Rows.map Grid.ofRows
private theorem box30233_12_gram10_run0_eq : (box30233_12_gram9_left.bind (run row30233Orientation.signs 10 0x8130b08380a6a062a063a3623270a07670633260)) = box30233_12_gram10_run0 := by decide +kernel

private theorem box30233_12_gram10_run : box30233_12_gram9_left.bind (run row30233Orientation.signs 10 0x8130b08380a6a062a063a3623270a07670633260) = box30233_12_gram10_run0 :=
  box30233_12_gram10_run0_eq

private def box30233_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_12_gram10_run0 0 0 1 3 (54158841600081) false).map Grid.toRows)
private def box30233_12_gram10_left : Option (Grid 12) := box30233_12_gram10_leftRows.map Grid.ofRows
private theorem box30233_12_gram10_left_eq : splitChild? row30233Orientation.signs box30233_12_gram10_run0 0 0 1 3 (54158841600081) false = box30233_12_gram10_left := by decide +kernel

private def box30233_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_12_gram10_run0 0 0 1 3 (54158841600081) true).map Grid.toRows)
private def box30233_12_gram10_right : Option (Grid 12) := box30233_12_gram10_rightRows.map Grid.ofRows
private theorem box30233_12_gram10_right_eq : splitChild? row30233Orientation.signs box30233_12_gram10_run0 0 0 1 3 (54158841600081) true = box30233_12_gram10_right := by decide +kernel

private def box30233_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_12_gram10_left.bind (run row30233Orientation.signs 5 0xb183b39181b0b1839143))).map Grid.toRows)
private def box30233_12_gram11_run0 : Option (Grid 12) := box30233_12_gram11_run0Rows.map Grid.ofRows
private theorem box30233_12_gram11_run0_eq : (box30233_12_gram10_left.bind (run row30233Orientation.signs 5 0xb183b39181b0b1839143)) = box30233_12_gram11_run0 := by decide +kernel

private theorem box30233_12_gram11_run : box30233_12_gram10_left.bind (run row30233Orientation.signs 5 0xb183b39181b0b1839143) = box30233_12_gram11_run0 :=
  box30233_12_gram11_run0_eq

def box30233_12_gram11 : Tree 12 := .close 5 0xb183b39181b0b1839143
private theorem box30233_12_gram11_checked : box30233_12_gram11.checkToFrom row30233Orientation.signs (fun _ => false) box30233_12_gram10_left = true :=
  Tree.checkToFrom_close_eq box30233_12_gram11_run (by decide +kernel)

private def box30233_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_12_gram10_right.bind (run row30233Orientation.signs 2 0xb1838130))).map Grid.toRows)
private def box30233_12_gram12_run0 : Option (Grid 12) := box30233_12_gram12_run0Rows.map Grid.ofRows
private theorem box30233_12_gram12_run0_eq : (box30233_12_gram10_right.bind (run row30233Orientation.signs 2 0xb1838130)) = box30233_12_gram12_run0 := by decide +kernel

private theorem box30233_12_gram12_run : box30233_12_gram10_right.bind (run row30233Orientation.signs 2 0xb1838130) = box30233_12_gram12_run0 :=
  box30233_12_gram12_run0_eq

def box30233_12_gram12 : Tree 12 := .close 2 0xb1838130
private theorem box30233_12_gram12_checked : box30233_12_gram12.checkToFrom row30233Orientation.signs (fun _ => false) box30233_12_gram10_right = true :=
  Tree.checkToFrom_close_eq box30233_12_gram12_run (by decide +kernel)

def box30233_12_gram10 : Tree 12 := .split 10 0x8130b08380a6a062a063a3623270a07670633260 1 3 (54158841600081) box30233_12_gram11 box30233_12_gram12
private theorem box30233_12_gram10_checked : box30233_12_gram10.checkToFrom row30233Orientation.signs (fun _ => false) box30233_12_gram9_left = true :=
  Tree.checkToFrom_split_eq box30233_12_gram10_run box30233_12_gram10_left_eq box30233_12_gram10_right_eq box30233_12_gram11_checked box30233_12_gram12_checked

private def box30233_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_12_gram9_right.bind (run row30233Orientation.signs 1 0x5062))).map Grid.toRows)
private def box30233_12_gram13_run0 : Option (Grid 12) := box30233_12_gram13_run0Rows.map Grid.ofRows
private theorem box30233_12_gram13_run0_eq : (box30233_12_gram9_right.bind (run row30233Orientation.signs 1 0x5062)) = box30233_12_gram13_run0 := by decide +kernel

private theorem box30233_12_gram13_run : box30233_12_gram9_right.bind (run row30233Orientation.signs 1 0x5062) = box30233_12_gram13_run0 :=
  box30233_12_gram13_run0_eq

private def box30233_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_12_gram13_run0 0 0 1 3 (54158841600081) false).map Grid.toRows)
private def box30233_12_gram13_left : Option (Grid 12) := box30233_12_gram13_leftRows.map Grid.ofRows
private theorem box30233_12_gram13_left_eq : splitChild? row30233Orientation.signs box30233_12_gram13_run0 0 0 1 3 (54158841600081) false = box30233_12_gram13_left := by decide +kernel

private def box30233_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_12_gram13_run0 0 0 1 3 (54158841600081) true).map Grid.toRows)
private def box30233_12_gram13_right : Option (Grid 12) := box30233_12_gram13_rightRows.map Grid.ofRows
private theorem box30233_12_gram13_right_eq : splitChild? row30233Orientation.signs box30233_12_gram13_run0 0 0 1 3 (54158841600081) true = box30233_12_gram13_right := by decide +kernel

private theorem box30233_12_gram14_run : box30233_12_gram13_left.bind (run row30233Orientation.signs 0 0x0) = box30233_12_gram13_left :=
  run_from_zero row30233Orientation.signs 0 box30233_12_gram13_left

private def box30233_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_12_gram13_left 0 0 0 6 (189422890477302) false).map Grid.toRows)
private def box30233_12_gram14_left : Option (Grid 12) := box30233_12_gram14_leftRows.map Grid.ofRows
private theorem box30233_12_gram14_left_eq : splitChild? row30233Orientation.signs box30233_12_gram13_left 0 0 0 6 (189422890477302) false = box30233_12_gram14_left := by decide +kernel

private def box30233_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_12_gram13_left 0 0 0 6 (189422890477302) true).map Grid.toRows)
private def box30233_12_gram14_right : Option (Grid 12) := box30233_12_gram14_rightRows.map Grid.ofRows
private theorem box30233_12_gram14_right_eq : splitChild? row30233Orientation.signs box30233_12_gram13_left 0 0 0 6 (189422890477302) true = box30233_12_gram14_right := by decide +kernel

private def box30233_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_12_gram14_left.bind (run row30233Orientation.signs 8 0xa062a073a372a3623270a07670633260))).map Grid.toRows)
private def box30233_12_gram15_run0 : Option (Grid 12) := box30233_12_gram15_run0Rows.map Grid.ofRows
private theorem box30233_12_gram15_run0_eq : (box30233_12_gram14_left.bind (run row30233Orientation.signs 8 0xa062a073a372a3623270a07670633260)) = box30233_12_gram15_run0 := by decide +kernel

private theorem box30233_12_gram15_run : box30233_12_gram14_left.bind (run row30233Orientation.signs 8 0xa062a073a372a3623270a07670633260) = box30233_12_gram15_run0 :=
  box30233_12_gram15_run0_eq

def box30233_12_gram15 : Tree 12 := .close 8 0xa062a073a372a3623270a07670633260
private theorem box30233_12_gram15_checked : box30233_12_gram15.checkToFrom row30233Orientation.signs (fun _ => false) box30233_12_gram14_left = true :=
  Tree.checkToFrom_close_eq box30233_12_gram15_run (by decide +kernel)

private def box30233_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_12_gram14_right.bind (run row30233Orientation.signs 8 0xa051a12050a2a0622130a086a0763260))).map Grid.toRows)
private def box30233_12_gram16_run0 : Option (Grid 12) := box30233_12_gram16_run0Rows.map Grid.ofRows
private theorem box30233_12_gram16_run0_eq : (box30233_12_gram14_right.bind (run row30233Orientation.signs 8 0xa051a12050a2a0622130a086a0763260)) = box30233_12_gram16_run0 := by decide +kernel

private theorem box30233_12_gram16_run : box30233_12_gram14_right.bind (run row30233Orientation.signs 8 0xa051a12050a2a0622130a086a0763260) = box30233_12_gram16_run0 :=
  box30233_12_gram16_run0_eq

def box30233_12_gram16 : Tree 12 := .close 8 0xa051a12050a2a0622130a086a0763260
private theorem box30233_12_gram16_checked : box30233_12_gram16.checkToFrom row30233Orientation.signs (fun _ => false) box30233_12_gram14_right = true :=
  Tree.checkToFrom_close_eq box30233_12_gram16_run (by decide +kernel)

def box30233_12_gram14 : Tree 12 := .split 0 0x0 0 6 (189422890477302) box30233_12_gram15 box30233_12_gram16
private theorem box30233_12_gram14_checked : box30233_12_gram14.checkToFrom row30233Orientation.signs (fun _ => false) box30233_12_gram13_left = true :=
  Tree.checkToFrom_split_eq box30233_12_gram14_run box30233_12_gram14_left_eq box30233_12_gram14_right_eq box30233_12_gram15_checked box30233_12_gram16_checked

private def box30233_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_12_gram13_right.bind (run row30233Orientation.signs 7 0x5062653153105062652050616130))).map Grid.toRows)
private def box30233_12_gram17_run0 : Option (Grid 12) := box30233_12_gram17_run0Rows.map Grid.ofRows
private theorem box30233_12_gram17_run0_eq : (box30233_12_gram13_right.bind (run row30233Orientation.signs 7 0x5062653153105062652050616130)) = box30233_12_gram17_run0 := by decide +kernel

private theorem box30233_12_gram17_run : box30233_12_gram13_right.bind (run row30233Orientation.signs 7 0x5062653153105062652050616130) = box30233_12_gram17_run0 :=
  box30233_12_gram17_run0_eq

private def box30233_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_12_gram17_run0 0 0 0 6 (189422890477302) false).map Grid.toRows)
private def box30233_12_gram17_left : Option (Grid 12) := box30233_12_gram17_leftRows.map Grid.ofRows
private theorem box30233_12_gram17_left_eq : splitChild? row30233Orientation.signs box30233_12_gram17_run0 0 0 0 6 (189422890477302) false = box30233_12_gram17_left := by decide +kernel

private def box30233_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_12_gram17_run0 0 0 0 6 (189422890477302) true).map Grid.toRows)
private def box30233_12_gram17_right : Option (Grid 12) := box30233_12_gram17_rightRows.map Grid.ofRows
private theorem box30233_12_gram17_right_eq : splitChild? row30233Orientation.signs box30233_12_gram17_run0 0 0 0 6 (189422890477302) true = box30233_12_gram17_right := by decide +kernel

private def box30233_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_12_gram17_left.bind (run row30233Orientation.signs 8 0xa062a073a372a3623270a07670633260))).map Grid.toRows)
private def box30233_12_gram18_run0 : Option (Grid 12) := box30233_12_gram18_run0Rows.map Grid.ofRows
private theorem box30233_12_gram18_run0_eq : (box30233_12_gram17_left.bind (run row30233Orientation.signs 8 0xa062a073a372a3623270a07670633260)) = box30233_12_gram18_run0 := by decide +kernel

private theorem box30233_12_gram18_run : box30233_12_gram17_left.bind (run row30233Orientation.signs 8 0xa062a073a372a3623270a07670633260) = box30233_12_gram18_run0 :=
  box30233_12_gram18_run0_eq

def box30233_12_gram18 : Tree 12 := .close 8 0xa062a073a372a3623270a07670633260
private theorem box30233_12_gram18_checked : box30233_12_gram18.checkToFrom row30233Orientation.signs (fun _ => false) box30233_12_gram17_left = true :=
  Tree.checkToFrom_close_eq box30233_12_gram18_run (by decide +kernel)

private def box30233_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_12_gram17_right.bind (run row30233Orientation.signs 11 0xa051a120a062a0512130a07650625061326061306520))).map Grid.toRows)
private def box30233_12_gram19_run0 : Option (Grid 12) := box30233_12_gram19_run0Rows.map Grid.ofRows
private theorem box30233_12_gram19_run0_eq : (box30233_12_gram17_right.bind (run row30233Orientation.signs 11 0xa051a120a062a0512130a07650625061326061306520)) = box30233_12_gram19_run0 := by decide +kernel

private theorem box30233_12_gram19_run : box30233_12_gram17_right.bind (run row30233Orientation.signs 11 0xa051a120a062a0512130a07650625061326061306520) = box30233_12_gram19_run0 :=
  box30233_12_gram19_run0_eq

def box30233_12_gram19 : Tree 12 := .close 11 0xa051a120a062a0512130a07650625061326061306520
private theorem box30233_12_gram19_checked : box30233_12_gram19.checkToFrom row30233Orientation.signs (fun _ => false) box30233_12_gram17_right = true :=
  Tree.checkToFrom_close_eq box30233_12_gram19_run (by decide +kernel)

def box30233_12_gram17 : Tree 12 := .split 7 0x5062653153105062652050616130 0 6 (189422890477302) box30233_12_gram18 box30233_12_gram19
private theorem box30233_12_gram17_checked : box30233_12_gram17.checkToFrom row30233Orientation.signs (fun _ => false) box30233_12_gram13_right = true :=
  Tree.checkToFrom_split_eq box30233_12_gram17_run box30233_12_gram17_left_eq box30233_12_gram17_right_eq box30233_12_gram18_checked box30233_12_gram19_checked

def box30233_12_gram13 : Tree 12 := .split 1 0x5062 1 3 (54158841600081) box30233_12_gram14 box30233_12_gram17
private theorem box30233_12_gram13_checked : box30233_12_gram13.checkToFrom row30233Orientation.signs (fun _ => false) box30233_12_gram9_right = true :=
  Tree.checkToFrom_split_eq box30233_12_gram13_run box30233_12_gram13_left_eq box30233_12_gram13_right_eq box30233_12_gram14_checked box30233_12_gram17_checked

def box30233_12_gram9 : Tree 12 := .split 0 0x0 0 6 (170255231025964) box30233_12_gram10 box30233_12_gram13
private theorem box30233_12_gram9_checked : box30233_12_gram9.checkToFrom row30233Orientation.signs (fun _ => false) box30233_12_gram8_left = true :=
  Tree.checkToFrom_split_eq box30233_12_gram9_run box30233_12_gram9_left_eq box30233_12_gram9_right_eq box30233_12_gram10_checked box30233_12_gram13_checked

private def box30233_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_12_gram8_right.bind (run row30233Orientation.signs 2 0x50212130))).map Grid.toRows)
private def box30233_12_gram20_run0 : Option (Grid 12) := box30233_12_gram20_run0Rows.map Grid.ofRows
private theorem box30233_12_gram20_run0_eq : (box30233_12_gram8_right.bind (run row30233Orientation.signs 2 0x50212130)) = box30233_12_gram20_run0 := by decide +kernel

private theorem box30233_12_gram20_run : box30233_12_gram8_right.bind (run row30233Orientation.signs 2 0x50212130) = box30233_12_gram20_run0 :=
  box30233_12_gram20_run0_eq

private def box30233_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_12_gram20_run0 0 0 0 6 (170255231025964) false).map Grid.toRows)
private def box30233_12_gram20_left : Option (Grid 12) := box30233_12_gram20_leftRows.map Grid.ofRows
private theorem box30233_12_gram20_left_eq : splitChild? row30233Orientation.signs box30233_12_gram20_run0 0 0 0 6 (170255231025964) false = box30233_12_gram20_left := by decide +kernel

private def box30233_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_12_gram20_run0 0 0 0 6 (170255231025964) true).map Grid.toRows)
private def box30233_12_gram20_right : Option (Grid 12) := box30233_12_gram20_rightRows.map Grid.ofRows
private theorem box30233_12_gram20_right_eq : splitChild? row30233Orientation.signs box30233_12_gram20_run0 0 0 0 6 (170255231025964) true = box30233_12_gram20_right := by decide +kernel

private def box30233_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_12_gram20_left.bind (run row30233Orientation.signs 10 0x10a5a0626052502121306520a063a36232707063))).map Grid.toRows)
private def box30233_12_gram21_run0 : Option (Grid 12) := box30233_12_gram21_run0Rows.map Grid.ofRows
private theorem box30233_12_gram21_run0_eq : (box30233_12_gram20_left.bind (run row30233Orientation.signs 10 0x10a5a0626052502121306520a063a36232707063)) = box30233_12_gram21_run0 := by decide +kernel

private theorem box30233_12_gram21_run : box30233_12_gram20_left.bind (run row30233Orientation.signs 10 0x10a5a0626052502121306520a063a36232707063) = box30233_12_gram21_run0 :=
  box30233_12_gram21_run0_eq

def box30233_12_gram21 : Tree 12 := .close 10 0x10a5a0626052502121306520a063a36232707063
private theorem box30233_12_gram21_checked : box30233_12_gram21.checkToFrom row30233Orientation.signs (fun _ => false) box30233_12_gram20_left = true :=
  Tree.checkToFrom_close_eq box30233_12_gram21_run (by decide +kernel)

private def box30233_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_12_gram20_right.bind (run row30233Orientation.signs 32 0xa162a1526132a261327021506130213031203210a165706361535062a152605250213270215065205320612032107063506260525361502121506520506260525021215021306520506250213270215065207063506261306520))).map Grid.toRows)
private def box30233_12_gram22_run0 : Option (Grid 12) := box30233_12_gram22_run0Rows.map Grid.ofRows
private theorem box30233_12_gram22_run0_eq : (box30233_12_gram20_right.bind (run row30233Orientation.signs 32 0xa162a1526132a261327021506130213031203210a165706361535062a152605250213270215065205320612032107063506260525361502121506520506260525021215021306520506250213270215065207063506261306520)) = box30233_12_gram22_run0 := by decide +kernel

private def box30233_12_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_12_gram22_run0.bind (run row30233Orientation.signs 13 0xa162a1526132a261327021506130213031203210a16570636153))).map Grid.toRows)
private def box30233_12_gram22_run32 : Option (Grid 12) := box30233_12_gram22_run32Rows.map Grid.ofRows
private theorem box30233_12_gram22_run32_eq : (box30233_12_gram22_run0.bind (run row30233Orientation.signs 13 0xa162a1526132a261327021506130213031203210a16570636153)) = box30233_12_gram22_run32 := by decide +kernel

private theorem box30233_12_gram22_run : box30233_12_gram20_right.bind (run row30233Orientation.signs 45 0xa162a1526132a261327021506130213031203210a165706361535062a152605250213270215065205320612032107063506260525361502121506520506260525021215021306520506250213270215065207063506261306520) = box30233_12_gram22_run32 :=
  run_from_eq row30233Orientation.signs 32 13 0xa162a1526132a261327021506130213031203210a165706361535062a152605250213270215065205320612032107063506260525361502121506520506260525021215021306520506250213270215065207063506261306520 box30233_12_gram22_run0_eq (box30233_12_gram22_run32_eq)

def box30233_12_gram22 : Tree 12 := .close 45 0xa162a1526132a261327021506130213031203210a165706361535062a152605250213270215065205320612032107063506260525361502121506520506260525021215021306520506250213270215065207063506261306520
private theorem box30233_12_gram22_checked : box30233_12_gram22.checkToFrom row30233Orientation.signs (fun _ => false) box30233_12_gram20_right = true :=
  Tree.checkToFrom_close_eq box30233_12_gram22_run (by decide +kernel)

def box30233_12_gram20 : Tree 12 := .split 2 0x50212130 0 6 (170255231025964) box30233_12_gram21 box30233_12_gram22
private theorem box30233_12_gram20_checked : box30233_12_gram20.checkToFrom row30233Orientation.signs (fun _ => false) box30233_12_gram8_right = true :=
  Tree.checkToFrom_split_eq box30233_12_gram20_run box30233_12_gram20_left_eq box30233_12_gram20_right_eq box30233_12_gram21_checked box30233_12_gram22_checked

def box30233_12_gram8 : Tree 12 := .split 2 0x32707063 1 3 (81729521715704) box30233_12_gram9 box30233_12_gram20
private theorem box30233_12_gram8_checked : box30233_12_gram8.checkToFrom row30233Orientation.signs (fun _ => false) box30233_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box30233_12_gram8_run box30233_12_gram8_left_eq box30233_12_gram8_right_eq box30233_12_gram9_checked box30233_12_gram20_checked

def box30233_12_gram0 : Tree 12 := .split 4 0x3140a38660724031 0 6 (131919912123289) box30233_12_gram1 box30233_12_gram8
private theorem box30233_12_gram0_checked : box30233_12_gram0.checkToFrom row30233Orientation.signs (fun _ => false) box30233_12_start = true :=
  Tree.checkToFrom_split_eq box30233_12_gram0_run box30233_12_gram0_left_eq box30233_12_gram0_right_eq box30233_12_gram1_checked box30233_12_gram8_checked

def box30233_12 : CoherenceTree 12 := .box box30233_12_gram0

theorem box30233_12_checked : box30233_12.withAngles row30233Pattern row30233Orientation.signs row30233Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30233Pattern) (s := row30233Orientation.signs) (cuts := row30233Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box30233_12_gram0)
    box30233_12_start_eq box30233_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
