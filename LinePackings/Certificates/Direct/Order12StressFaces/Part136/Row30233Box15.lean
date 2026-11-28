module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30233Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30233Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30233 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30233_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30233Pattern row30233Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box30233_15_start : Option (Grid 12) := box30233_15_startRows.map Grid.ofRows
private theorem box30233_15_start_eq : (some (angleStart row30233Pattern row30233Cuts (209329421742506, 209698857649439))) = box30233_15_start := by decide +kernel

private def box30233_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_15_start.bind (run row30233Orientation.signs 5 0x3140a386974360724031))).map Grid.toRows)
private def box30233_15_gram0_run0 : Option (Grid 12) := box30233_15_gram0_run0Rows.map Grid.ofRows
private theorem box30233_15_gram0_run0_eq : (box30233_15_start.bind (run row30233Orientation.signs 5 0x3140a386974360724031)) = box30233_15_gram0_run0 := by decide +kernel

private theorem box30233_15_gram0_run : box30233_15_start.bind (run row30233Orientation.signs 5 0x3140a386974360724031) = box30233_15_gram0_run0 :=
  box30233_15_gram0_run0_eq

private def box30233_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_15_gram0_run0 0 0 0 6 (133844419259796) false).map Grid.toRows)
private def box30233_15_gram0_left : Option (Grid 12) := box30233_15_gram0_leftRows.map Grid.ofRows
private theorem box30233_15_gram0_left_eq : splitChild? row30233Orientation.signs box30233_15_gram0_run0 0 0 0 6 (133844419259796) false = box30233_15_gram0_left := by decide +kernel

private def box30233_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_15_gram0_run0 0 0 0 6 (133844419259796) true).map Grid.toRows)
private def box30233_15_gram0_right : Option (Grid 12) := box30233_15_gram0_rightRows.map Grid.ofRows
private theorem box30233_15_gram0_right_eq : splitChild? row30233Orientation.signs box30233_15_gram0_run0 0 0 0 6 (133844419259796) true = box30233_15_gram0_right := by decide +kernel

private def box30233_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_15_gram0_left.bind (run row30233Orientation.signs 2 0x80633260))).map Grid.toRows)
private def box30233_15_gram1_run0 : Option (Grid 12) := box30233_15_gram1_run0Rows.map Grid.ofRows
private theorem box30233_15_gram1_run0_eq : (box30233_15_gram0_left.bind (run row30233Orientation.signs 2 0x80633260)) = box30233_15_gram1_run0 := by decide +kernel

private theorem box30233_15_gram1_run : box30233_15_gram0_left.bind (run row30233Orientation.signs 2 0x80633260) = box30233_15_gram1_run0 :=
  box30233_15_gram1_run0_eq

private def box30233_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_15_gram1_run0 0 0 1 3 (82942610052858) false).map Grid.toRows)
private def box30233_15_gram1_left : Option (Grid 12) := box30233_15_gram1_leftRows.map Grid.ofRows
private theorem box30233_15_gram1_left_eq : splitChild? row30233Orientation.signs box30233_15_gram1_run0 0 0 1 3 (82942610052858) false = box30233_15_gram1_left := by decide +kernel

private def box30233_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_15_gram1_run0 0 0 1 3 (82942610052858) true).map Grid.toRows)
private def box30233_15_gram1_right : Option (Grid 12) := box30233_15_gram1_rightRows.map Grid.ofRows
private theorem box30233_15_gram1_right_eq : splitChild? row30233Orientation.signs box30233_15_gram1_run0 0 0 1 3 (82942610052858) true = box30233_15_gram1_right := by decide +kernel

private def box30233_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_15_gram1_left.bind (run row30233Orientation.signs 2 0x91439043))).map Grid.toRows)
private def box30233_15_gram2_run0 : Option (Grid 12) := box30233_15_gram2_run0Rows.map Grid.ofRows
private theorem box30233_15_gram2_run0_eq : (box30233_15_gram1_left.bind (run row30233Orientation.signs 2 0x91439043)) = box30233_15_gram2_run0 := by decide +kernel

private theorem box30233_15_gram2_run : box30233_15_gram1_left.bind (run row30233Orientation.signs 2 0x91439043) = box30233_15_gram2_run0 :=
  box30233_15_gram2_run0_eq

private def box30233_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_15_gram2_run0 0 0 0 6 (95917200064975) false).map Grid.toRows)
private def box30233_15_gram2_left : Option (Grid 12) := box30233_15_gram2_leftRows.map Grid.ofRows
private theorem box30233_15_gram2_left_eq : splitChild? row30233Orientation.signs box30233_15_gram2_run0 0 0 0 6 (95917200064975) false = box30233_15_gram2_left := by decide +kernel

private def box30233_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_15_gram2_run0 0 0 0 6 (95917200064975) true).map Grid.toRows)
private def box30233_15_gram2_right : Option (Grid 12) := box30233_15_gram2_rightRows.map Grid.ofRows
private theorem box30233_15_gram2_right_eq : splitChild? row30233Orientation.signs box30233_15_gram2_run0 0 0 0 6 (95917200064975) true = box30233_15_gram2_right := by decide +kernel

private def box30233_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_15_gram2_left.bind (run row30233Orientation.signs 6 0x3260a0869076906380637063))).map Grid.toRows)
private def box30233_15_gram3_run0 : Option (Grid 12) := box30233_15_gram3_run0Rows.map Grid.ofRows
private theorem box30233_15_gram3_run0_eq : (box30233_15_gram2_left.bind (run row30233Orientation.signs 6 0x3260a0869076906380637063)) = box30233_15_gram3_run0 := by decide +kernel

private theorem box30233_15_gram3_run : box30233_15_gram2_left.bind (run row30233Orientation.signs 6 0x3260a0869076906380637063) = box30233_15_gram3_run0 :=
  box30233_15_gram3_run0_eq

private def box30233_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_15_gram3_run0 0 0 1 3 (56409491003230) false).map Grid.toRows)
private def box30233_15_gram3_left : Option (Grid 12) := box30233_15_gram3_leftRows.map Grid.ofRows
private theorem box30233_15_gram3_left_eq : splitChild? row30233Orientation.signs box30233_15_gram3_run0 0 0 1 3 (56409491003230) false = box30233_15_gram3_left := by decide +kernel

private def box30233_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_15_gram3_run0 0 0 1 3 (56409491003230) true).map Grid.toRows)
private def box30233_15_gram3_right : Option (Grid 12) := box30233_15_gram3_rightRows.map Grid.ofRows
private theorem box30233_15_gram3_right_eq : splitChild? row30233Orientation.signs box30233_15_gram3_run0 0 0 1 3 (56409491003230) true = box30233_15_gram3_right := by decide +kernel

private def box30233_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_15_gram3_left.bind (run row30233Orientation.signs 6 0xb69161949143b63161302130))).map Grid.toRows)
private def box30233_15_gram4_run0 : Option (Grid 12) := box30233_15_gram4_run0Rows.map Grid.ofRows
private theorem box30233_15_gram4_run0_eq : (box30233_15_gram3_left.bind (run row30233Orientation.signs 6 0xb69161949143b63161302130)) = box30233_15_gram4_run0 := by decide +kernel

private theorem box30233_15_gram4_run : box30233_15_gram3_left.bind (run row30233Orientation.signs 6 0xb69161949143b63161302130) = box30233_15_gram4_run0 :=
  box30233_15_gram4_run0_eq

private def box30233_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_15_gram4_run0 0 0 0 6 (77602605101975) false).map Grid.toRows)
private def box30233_15_gram4_left : Option (Grid 12) := box30233_15_gram4_leftRows.map Grid.ofRows
private theorem box30233_15_gram4_left_eq : splitChild? row30233Orientation.signs box30233_15_gram4_run0 0 0 0 6 (77602605101975) false = box30233_15_gram4_left := by decide +kernel

private def box30233_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_15_gram4_run0 0 0 0 6 (77602605101975) true).map Grid.toRows)
private def box30233_15_gram4_right : Option (Grid 12) := box30233_15_gram4_rightRows.map Grid.ofRows
private theorem box30233_15_gram4_right_eq : splitChild? row30233Orientation.signs box30233_15_gram4_run0 0 0 0 6 (77602605101975) true = box30233_15_gram4_right := by decide +kernel

private def box30233_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_15_gram4_left.bind (run row30233Orientation.signs 23 0x31b9b3a8b1839143a372a370ba608130931080a6a0869076b08372638063a0726072a0627062b061726032606130))).map Grid.toRows)
private def box30233_15_gram5_run0 : Option (Grid 12) := box30233_15_gram5_run0Rows.map Grid.ofRows
private theorem box30233_15_gram5_run0_eq : (box30233_15_gram4_left.bind (run row30233Orientation.signs 23 0x31b9b3a8b1839143a372a370ba608130931080a6a0869076b08372638063a0726072a0627062b061726032606130)) = box30233_15_gram5_run0 := by decide +kernel

private theorem box30233_15_gram5_run : box30233_15_gram4_left.bind (run row30233Orientation.signs 23 0x31b9b3a8b1839143a372a370ba608130931080a6a0869076b08372638063a0726072a0627062b061726032606130) = box30233_15_gram5_run0 :=
  box30233_15_gram5_run0_eq

def box30233_15_gram5 : Tree 12 := .close 23 0x31b9b3a8b1839143a372a370ba608130931080a6a0869076b08372638063a0726072a0627062b061726032606130
private theorem box30233_15_gram5_checked : box30233_15_gram5.checkToFrom row30233Orientation.signs (fun _ => false) box30233_15_gram4_left = true :=
  Tree.checkToFrom_close_eq box30233_15_gram5_run (by decide +kernel)

private def box30233_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_15_gram4_right.bind (run row30233Orientation.signs 26 0xb196b1839143b691b391936181b0813061b9b6a880a6a086b183b083a072ba61a67072608130a12080a6a0867063a072a0627260))).map Grid.toRows)
private def box30233_15_gram6_run0 : Option (Grid 12) := box30233_15_gram6_run0Rows.map Grid.ofRows
private theorem box30233_15_gram6_run0_eq : (box30233_15_gram4_right.bind (run row30233Orientation.signs 26 0xb196b1839143b691b391936181b0813061b9b6a880a6a086b183b083a072ba61a67072608130a12080a6a0867063a072a0627260)) = box30233_15_gram6_run0 := by decide +kernel

private theorem box30233_15_gram6_run : box30233_15_gram4_right.bind (run row30233Orientation.signs 26 0xb196b1839143b691b391936181b0813061b9b6a880a6a086b183b083a072ba61a67072608130a12080a6a0867063a072a0627260) = box30233_15_gram6_run0 :=
  box30233_15_gram6_run0_eq

def box30233_15_gram6 : Tree 12 := .close 26 0xb196b1839143b691b391936181b0813061b9b6a880a6a086b183b083a072ba61a67072608130a12080a6a0867063a072a0627260
private theorem box30233_15_gram6_checked : box30233_15_gram6.checkToFrom row30233Orientation.signs (fun _ => false) box30233_15_gram4_right = true :=
  Tree.checkToFrom_close_eq box30233_15_gram6_run (by decide +kernel)

def box30233_15_gram4 : Tree 12 := .split 6 0xb69161949143b63161302130 0 6 (77602605101975) box30233_15_gram5 box30233_15_gram6
private theorem box30233_15_gram4_checked : box30233_15_gram4.checkToFrom row30233Orientation.signs (fun _ => false) box30233_15_gram3_left = true :=
  Tree.checkToFrom_split_eq box30233_15_gram4_run box30233_15_gram4_left_eq box30233_15_gram4_right_eq box30233_15_gram5_checked box30233_15_gram6_checked

private def box30233_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_15_gram3_right.bind (run row30233Orientation.signs 1 0x9310))).map Grid.toRows)
private def box30233_15_gram7_run0 : Option (Grid 12) := box30233_15_gram7_run0Rows.map Grid.ofRows
private theorem box30233_15_gram7_run0_eq : (box30233_15_gram3_right.bind (run row30233Orientation.signs 1 0x9310)) = box30233_15_gram7_run0 := by decide +kernel

private theorem box30233_15_gram7_run : box30233_15_gram3_right.bind (run row30233Orientation.signs 1 0x9310) = box30233_15_gram7_run0 :=
  box30233_15_gram7_run0_eq

def box30233_15_gram7 : Tree 12 := .close 1 0x9310
private theorem box30233_15_gram7_checked : box30233_15_gram7.checkToFrom row30233Orientation.signs (fun _ => false) box30233_15_gram3_right = true :=
  Tree.checkToFrom_close_eq box30233_15_gram7_run (by decide +kernel)

def box30233_15_gram3 : Tree 12 := .split 6 0x3260a0869076906380637063 1 3 (56409491003230) box30233_15_gram4 box30233_15_gram7
private theorem box30233_15_gram3_checked : box30233_15_gram3.checkToFrom row30233Orientation.signs (fun _ => false) box30233_15_gram2_left = true :=
  Tree.checkToFrom_split_eq box30233_15_gram3_run box30233_15_gram3_left_eq box30233_15_gram3_right_eq box30233_15_gram4_checked box30233_15_gram7_checked

private def box30233_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_15_gram2_right.bind (run row30233Orientation.signs 6 0x80a6a072a062a0637063a362))).map Grid.toRows)
private def box30233_15_gram8_run0 : Option (Grid 12) := box30233_15_gram8_run0Rows.map Grid.ofRows
private theorem box30233_15_gram8_run0_eq : (box30233_15_gram2_right.bind (run row30233Orientation.signs 6 0x80a6a072a062a0637063a362)) = box30233_15_gram8_run0 := by decide +kernel

private theorem box30233_15_gram8_run : box30233_15_gram2_right.bind (run row30233Orientation.signs 6 0x80a6a072a062a0637063a362) = box30233_15_gram8_run0 :=
  box30233_15_gram8_run0_eq

private def box30233_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_15_gram8_run0 0 0 1 3 (56409491003230) false).map Grid.toRows)
private def box30233_15_gram8_left : Option (Grid 12) := box30233_15_gram8_leftRows.map Grid.ofRows
private theorem box30233_15_gram8_left_eq : splitChild? row30233Orientation.signs box30233_15_gram8_run0 0 0 1 3 (56409491003230) false = box30233_15_gram8_left := by decide +kernel

private def box30233_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_15_gram8_run0 0 0 1 3 (56409491003230) true).map Grid.toRows)
private def box30233_15_gram8_right : Option (Grid 12) := box30233_15_gram8_rightRows.map Grid.ofRows
private theorem box30233_15_gram8_right_eq : splitChild? row30233Orientation.signs box30233_15_gram8_run0 0 0 1 3 (56409491003230) true = box30233_15_gram8_right := by decide +kernel

private def box30233_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_15_gram8_left.bind (run row30233Orientation.signs 1 0x9143))).map Grid.toRows)
private def box30233_15_gram9_run0 : Option (Grid 12) := box30233_15_gram9_run0Rows.map Grid.ofRows
private theorem box30233_15_gram9_run0_eq : (box30233_15_gram8_left.bind (run row30233Orientation.signs 1 0x9143)) = box30233_15_gram9_run0 := by decide +kernel

private theorem box30233_15_gram9_run : box30233_15_gram8_left.bind (run row30233Orientation.signs 1 0x9143) = box30233_15_gram9_run0 :=
  box30233_15_gram9_run0_eq

private def box30233_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_15_gram9_run0 0 0 0 6 (114880809662385) false).map Grid.toRows)
private def box30233_15_gram9_left : Option (Grid 12) := box30233_15_gram9_leftRows.map Grid.ofRows
private theorem box30233_15_gram9_left_eq : splitChild? row30233Orientation.signs box30233_15_gram9_run0 0 0 0 6 (114880809662385) false = box30233_15_gram9_left := by decide +kernel

private def box30233_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_15_gram9_run0 0 0 0 6 (114880809662385) true).map Grid.toRows)
private def box30233_15_gram9_right : Option (Grid 12) := box30233_15_gram9_rightRows.map Grid.ofRows
private theorem box30233_15_gram9_right_eq : splitChild? row30233Orientation.signs box30233_15_gram9_run0 0 0 0 6 (114880809662385) true = box30233_15_gram9_right := by decide +kernel

private def box30233_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_15_gram9_left.bind (run row30233Orientation.signs 4 0xb083813080a6a086))).map Grid.toRows)
private def box30233_15_gram10_run0 : Option (Grid 12) := box30233_15_gram10_run0Rows.map Grid.ofRows
private theorem box30233_15_gram10_run0_eq : (box30233_15_gram9_left.bind (run row30233Orientation.signs 4 0xb083813080a6a086)) = box30233_15_gram10_run0 := by decide +kernel

private theorem box30233_15_gram10_run : box30233_15_gram9_left.bind (run row30233Orientation.signs 4 0xb083813080a6a086) = box30233_15_gram10_run0 :=
  box30233_15_gram10_run0_eq

private def box30233_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_15_gram10_run0 0 0 1 3 (43142931478416) false).map Grid.toRows)
private def box30233_15_gram10_left : Option (Grid 12) := box30233_15_gram10_leftRows.map Grid.ofRows
private theorem box30233_15_gram10_left_eq : splitChild? row30233Orientation.signs box30233_15_gram10_run0 0 0 1 3 (43142931478416) false = box30233_15_gram10_left := by decide +kernel

private def box30233_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_15_gram10_run0 0 0 1 3 (43142931478416) true).map Grid.toRows)
private def box30233_15_gram10_right : Option (Grid 12) := box30233_15_gram10_rightRows.map Grid.ofRows
private theorem box30233_15_gram10_right_eq : splitChild? row30233Orientation.signs box30233_15_gram10_run0 0 0 1 3 (43142931478416) true = box30233_15_gram10_right := by decide +kernel

private def box30233_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_15_gram10_left.bind (run row30233Orientation.signs 5 0xb183b39181b0b1839143))).map Grid.toRows)
private def box30233_15_gram11_run0 : Option (Grid 12) := box30233_15_gram11_run0Rows.map Grid.ofRows
private theorem box30233_15_gram11_run0_eq : (box30233_15_gram10_left.bind (run row30233Orientation.signs 5 0xb183b39181b0b1839143)) = box30233_15_gram11_run0 := by decide +kernel

private theorem box30233_15_gram11_run : box30233_15_gram10_left.bind (run row30233Orientation.signs 5 0xb183b39181b0b1839143) = box30233_15_gram11_run0 :=
  box30233_15_gram11_run0_eq

def box30233_15_gram11 : Tree 12 := .close 5 0xb183b39181b0b1839143
private theorem box30233_15_gram11_checked : box30233_15_gram11.checkToFrom row30233Orientation.signs (fun _ => false) box30233_15_gram10_left = true :=
  Tree.checkToFrom_close_eq box30233_15_gram11_run (by decide +kernel)

private def box30233_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_15_gram10_right.bind (run row30233Orientation.signs 2 0xb1838130))).map Grid.toRows)
private def box30233_15_gram12_run0 : Option (Grid 12) := box30233_15_gram12_run0Rows.map Grid.ofRows
private theorem box30233_15_gram12_run0_eq : (box30233_15_gram10_right.bind (run row30233Orientation.signs 2 0xb1838130)) = box30233_15_gram12_run0 := by decide +kernel

private theorem box30233_15_gram12_run : box30233_15_gram10_right.bind (run row30233Orientation.signs 2 0xb1838130) = box30233_15_gram12_run0 :=
  box30233_15_gram12_run0_eq

def box30233_15_gram12 : Tree 12 := .close 2 0xb1838130
private theorem box30233_15_gram12_checked : box30233_15_gram12.checkToFrom row30233Orientation.signs (fun _ => false) box30233_15_gram10_right = true :=
  Tree.checkToFrom_close_eq box30233_15_gram12_run (by decide +kernel)

def box30233_15_gram10 : Tree 12 := .split 4 0xb083813080a6a086 1 3 (43142931478416) box30233_15_gram11 box30233_15_gram12
private theorem box30233_15_gram10_checked : box30233_15_gram10.checkToFrom row30233Orientation.signs (fun _ => false) box30233_15_gram9_left = true :=
  Tree.checkToFrom_split_eq box30233_15_gram10_run box30233_15_gram10_left_eq box30233_15_gram10_right_eq box30233_15_gram11_checked box30233_15_gram12_checked

private def box30233_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_15_gram9_right.bind (run row30233Orientation.signs 21 0xb691b18381308072b631b18387a282308130807287a282a6823080a6a08672637063a362a06232606130))).map Grid.toRows)
private def box30233_15_gram13_run0 : Option (Grid 12) := box30233_15_gram13_run0Rows.map Grid.ofRows
private theorem box30233_15_gram13_run0_eq : (box30233_15_gram9_right.bind (run row30233Orientation.signs 21 0xb691b18381308072b631b18387a282308130807287a282a6823080a6a08672637063a362a06232606130)) = box30233_15_gram13_run0 := by decide +kernel

private theorem box30233_15_gram13_run : box30233_15_gram9_right.bind (run row30233Orientation.signs 21 0xb691b18381308072b631b18387a282308130807287a282a6823080a6a08672637063a362a06232606130) = box30233_15_gram13_run0 :=
  box30233_15_gram13_run0_eq

private def box30233_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_15_gram13_run0 0 0 1 3 (43142931478416) false).map Grid.toRows)
private def box30233_15_gram13_left : Option (Grid 12) := box30233_15_gram13_leftRows.map Grid.ofRows
private theorem box30233_15_gram13_left_eq : splitChild? row30233Orientation.signs box30233_15_gram13_run0 0 0 1 3 (43142931478416) false = box30233_15_gram13_left := by decide +kernel

private def box30233_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_15_gram13_run0 0 0 1 3 (43142931478416) true).map Grid.toRows)
private def box30233_15_gram13_right : Option (Grid 12) := box30233_15_gram13_rightRows.map Grid.ofRows
private theorem box30233_15_gram13_right_eq : splitChild? row30233Orientation.signs box30233_15_gram13_run0 0 0 1 3 (43142931478416) true = box30233_15_gram13_right := by decide +kernel

private def box30233_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_15_gram13_left.bind (run row30233Orientation.signs 11 0xb083b063b691b391b031b6a8b3a8b1839143ba616130))).map Grid.toRows)
private def box30233_15_gram14_run0 : Option (Grid 12) := box30233_15_gram14_run0Rows.map Grid.ofRows
private theorem box30233_15_gram14_run0_eq : (box30233_15_gram13_left.bind (run row30233Orientation.signs 11 0xb083b063b691b391b031b6a8b3a8b1839143ba616130)) = box30233_15_gram14_run0 := by decide +kernel

private theorem box30233_15_gram14_run : box30233_15_gram13_left.bind (run row30233Orientation.signs 11 0xb083b063b691b391b031b6a8b3a8b1839143ba616130) = box30233_15_gram14_run0 :=
  box30233_15_gram14_run0_eq

def box30233_15_gram14 : Tree 12 := .close 11 0xb083b063b691b391b031b6a8b3a8b1839143ba616130
private theorem box30233_15_gram14_checked : box30233_15_gram14.checkToFrom row30233Orientation.signs (fun _ => false) box30233_15_gram13_left = true :=
  Tree.checkToFrom_close_eq box30233_15_gram14_run (by decide +kernel)

private def box30233_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_15_gram13_right.bind (run row30233Orientation.signs 2 0xb1838130))).map Grid.toRows)
private def box30233_15_gram15_run0 : Option (Grid 12) := box30233_15_gram15_run0Rows.map Grid.ofRows
private theorem box30233_15_gram15_run0_eq : (box30233_15_gram13_right.bind (run row30233Orientation.signs 2 0xb1838130)) = box30233_15_gram15_run0 := by decide +kernel

private theorem box30233_15_gram15_run : box30233_15_gram13_right.bind (run row30233Orientation.signs 2 0xb1838130) = box30233_15_gram15_run0 :=
  box30233_15_gram15_run0_eq

def box30233_15_gram15 : Tree 12 := .close 2 0xb1838130
private theorem box30233_15_gram15_checked : box30233_15_gram15.checkToFrom row30233Orientation.signs (fun _ => false) box30233_15_gram13_right = true :=
  Tree.checkToFrom_close_eq box30233_15_gram15_run (by decide +kernel)

def box30233_15_gram13 : Tree 12 := .split 21 0xb691b18381308072b631b18387a282308130807287a282a6823080a6a08672637063a362a06232606130 1 3 (43142931478416) box30233_15_gram14 box30233_15_gram15
private theorem box30233_15_gram13_checked : box30233_15_gram13.checkToFrom row30233Orientation.signs (fun _ => false) box30233_15_gram9_right = true :=
  Tree.checkToFrom_split_eq box30233_15_gram13_run box30233_15_gram13_left_eq box30233_15_gram13_right_eq box30233_15_gram14_checked box30233_15_gram15_checked

def box30233_15_gram9 : Tree 12 := .split 1 0x9143 0 6 (114880809662385) box30233_15_gram10 box30233_15_gram13
private theorem box30233_15_gram9_checked : box30233_15_gram9.checkToFrom row30233Orientation.signs (fun _ => false) box30233_15_gram8_left = true :=
  Tree.checkToFrom_split_eq box30233_15_gram9_run box30233_15_gram9_left_eq box30233_15_gram9_right_eq box30233_15_gram10_checked box30233_15_gram13_checked

private def box30233_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_15_gram8_right.bind (run row30233Orientation.signs 2 0xb1838130))).map Grid.toRows)
private def box30233_15_gram16_run0 : Option (Grid 12) := box30233_15_gram16_run0Rows.map Grid.ofRows
private theorem box30233_15_gram16_run0_eq : (box30233_15_gram8_right.bind (run row30233Orientation.signs 2 0xb1838130)) = box30233_15_gram16_run0 := by decide +kernel

private theorem box30233_15_gram16_run : box30233_15_gram8_right.bind (run row30233Orientation.signs 2 0xb1838130) = box30233_15_gram16_run0 :=
  box30233_15_gram16_run0_eq

def box30233_15_gram16 : Tree 12 := .close 2 0xb1838130
private theorem box30233_15_gram16_checked : box30233_15_gram16.checkToFrom row30233Orientation.signs (fun _ => false) box30233_15_gram8_right = true :=
  Tree.checkToFrom_close_eq box30233_15_gram16_run (by decide +kernel)

def box30233_15_gram8 : Tree 12 := .split 6 0x80a6a072a062a0637063a362 1 3 (56409491003230) box30233_15_gram9 box30233_15_gram16
private theorem box30233_15_gram8_checked : box30233_15_gram8.checkToFrom row30233Orientation.signs (fun _ => false) box30233_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box30233_15_gram8_run box30233_15_gram8_left_eq box30233_15_gram8_right_eq box30233_15_gram9_checked box30233_15_gram16_checked

def box30233_15_gram2 : Tree 12 := .split 2 0x91439043 0 6 (95917200064975) box30233_15_gram3 box30233_15_gram8
private theorem box30233_15_gram2_checked : box30233_15_gram2.checkToFrom row30233Orientation.signs (fun _ => false) box30233_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box30233_15_gram2_run box30233_15_gram2_left_eq box30233_15_gram2_right_eq box30233_15_gram3_checked box30233_15_gram8_checked

private def box30233_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_15_gram1_right.bind (run row30233Orientation.signs 27 0x6320321021a771a5716361a2a162612021a6a1866153a162a15231406130213053106153325140313140752053104031502181302130))).map Grid.toRows)
private def box30233_15_gram17_run0 : Option (Grid 12) := box30233_15_gram17_run0Rows.map Grid.ofRows
private theorem box30233_15_gram17_run0_eq : (box30233_15_gram1_right.bind (run row30233Orientation.signs 27 0x6320321021a771a5716361a2a162612021a6a1866153a162a15231406130213053106153325140313140752053104031502181302130)) = box30233_15_gram17_run0 := by decide +kernel

private theorem box30233_15_gram17_run : box30233_15_gram1_right.bind (run row30233Orientation.signs 27 0x6320321021a771a5716361a2a162612021a6a1866153a162a15231406130213053106153325140313140752053104031502181302130) = box30233_15_gram17_run0 :=
  box30233_15_gram17_run0_eq

def box30233_15_gram17 : Tree 12 := .close 27 0x6320321021a771a5716361a2a162612021a6a1866153a162a15231406130213053106153325140313140752053104031502181302130
private theorem box30233_15_gram17_checked : box30233_15_gram17.checkToFrom row30233Orientation.signs (fun _ => false) box30233_15_gram1_right = true :=
  Tree.checkToFrom_close_eq box30233_15_gram17_run (by decide +kernel)

def box30233_15_gram1 : Tree 12 := .split 2 0x80633260 1 3 (82942610052858) box30233_15_gram2 box30233_15_gram17
private theorem box30233_15_gram1_checked : box30233_15_gram1.checkToFrom row30233Orientation.signs (fun _ => false) box30233_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box30233_15_gram1_run box30233_15_gram1_left_eq box30233_15_gram1_right_eq box30233_15_gram2_checked box30233_15_gram17_checked

private def box30233_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_15_gram0_right.bind (run row30233Orientation.signs 2 0x32705062))).map Grid.toRows)
private def box30233_15_gram18_run0 : Option (Grid 12) := box30233_15_gram18_run0Rows.map Grid.ofRows
private theorem box30233_15_gram18_run0_eq : (box30233_15_gram0_right.bind (run row30233Orientation.signs 2 0x32705062)) = box30233_15_gram18_run0 := by decide +kernel

private theorem box30233_15_gram18_run : box30233_15_gram0_right.bind (run row30233Orientation.signs 2 0x32705062) = box30233_15_gram18_run0 :=
  box30233_15_gram18_run0_eq

private def box30233_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_15_gram18_run0 0 0 1 3 (82942610052858) false).map Grid.toRows)
private def box30233_15_gram18_left : Option (Grid 12) := box30233_15_gram18_leftRows.map Grid.ofRows
private theorem box30233_15_gram18_left_eq : splitChild? row30233Orientation.signs box30233_15_gram18_run0 0 0 1 3 (82942610052858) false = box30233_15_gram18_left := by decide +kernel

private def box30233_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_15_gram18_run0 0 0 1 3 (82942610052858) true).map Grid.toRows)
private def box30233_15_gram18_right : Option (Grid 12) := box30233_15_gram18_rightRows.map Grid.ofRows
private theorem box30233_15_gram18_right_eq : splitChild? row30233Orientation.signs box30233_15_gram18_run0 0 0 1 3 (82942610052858) true = box30233_15_gram18_right := by decide +kernel

private theorem box30233_15_gram19_run : box30233_15_gram18_left.bind (run row30233Orientation.signs 0 0x0) = box30233_15_gram18_left :=
  run_from_zero row30233Orientation.signs 0 box30233_15_gram18_left

private def box30233_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_15_gram18_left 0 0 0 6 (171771638454617) false).map Grid.toRows)
private def box30233_15_gram19_left : Option (Grid 12) := box30233_15_gram19_leftRows.map Grid.ofRows
private theorem box30233_15_gram19_left_eq : splitChild? row30233Orientation.signs box30233_15_gram18_left 0 0 0 6 (171771638454617) false = box30233_15_gram19_left := by decide +kernel

private def box30233_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_15_gram18_left 0 0 0 6 (171771638454617) true).map Grid.toRows)
private def box30233_15_gram19_right : Option (Grid 12) := box30233_15_gram19_rightRows.map Grid.ofRows
private theorem box30233_15_gram19_right_eq : splitChild? row30233Orientation.signs box30233_15_gram18_left 0 0 0 6 (171771638454617) true = box30233_15_gram19_right := by decide +kernel

private def box30233_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_15_gram19_left.bind (run row30233Orientation.signs 8 0x80a6a062a063a3623270a07670633260))).map Grid.toRows)
private def box30233_15_gram20_run0 : Option (Grid 12) := box30233_15_gram20_run0Rows.map Grid.ofRows
private theorem box30233_15_gram20_run0_eq : (box30233_15_gram19_left.bind (run row30233Orientation.signs 8 0x80a6a062a063a3623270a07670633260)) = box30233_15_gram20_run0 := by decide +kernel

private theorem box30233_15_gram20_run : box30233_15_gram19_left.bind (run row30233Orientation.signs 8 0x80a6a062a063a3623270a07670633260) = box30233_15_gram20_run0 :=
  box30233_15_gram20_run0_eq

private def box30233_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_15_gram20_run0 0 0 1 3 (56409491003230) false).map Grid.toRows)
private def box30233_15_gram20_left : Option (Grid 12) := box30233_15_gram20_leftRows.map Grid.ofRows
private theorem box30233_15_gram20_left_eq : splitChild? row30233Orientation.signs box30233_15_gram20_run0 0 0 1 3 (56409491003230) false = box30233_15_gram20_left := by decide +kernel

private def box30233_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_15_gram20_run0 0 0 1 3 (56409491003230) true).map Grid.toRows)
private def box30233_15_gram20_right : Option (Grid 12) := box30233_15_gram20_rightRows.map Grid.ofRows
private theorem box30233_15_gram20_right_eq : splitChild? row30233Orientation.signs box30233_15_gram20_run0 0 0 1 3 (56409491003230) true = box30233_15_gram20_right := by decide +kernel

private def box30233_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_15_gram20_left.bind (run row30233Orientation.signs 1 0x9143))).map Grid.toRows)
private def box30233_15_gram21_run0 : Option (Grid 12) := box30233_15_gram21_run0Rows.map Grid.ofRows
private theorem box30233_15_gram21_run0_eq : (box30233_15_gram20_left.bind (run row30233Orientation.signs 1 0x9143)) = box30233_15_gram21_run0 := by decide +kernel

private theorem box30233_15_gram21_run : box30233_15_gram20_left.bind (run row30233Orientation.signs 1 0x9143) = box30233_15_gram21_run0 :=
  box30233_15_gram21_run0_eq

private def box30233_15_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_15_gram21_run0 0 0 0 6 (152808028857206) false).map Grid.toRows)
private def box30233_15_gram21_left : Option (Grid 12) := box30233_15_gram21_leftRows.map Grid.ofRows
private theorem box30233_15_gram21_left_eq : splitChild? row30233Orientation.signs box30233_15_gram21_run0 0 0 0 6 (152808028857206) false = box30233_15_gram21_left := by decide +kernel

private def box30233_15_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_15_gram21_run0 0 0 0 6 (152808028857206) true).map Grid.toRows)
private def box30233_15_gram21_right : Option (Grid 12) := box30233_15_gram21_rightRows.map Grid.ofRows
private theorem box30233_15_gram21_right_eq : splitChild? row30233Orientation.signs box30233_15_gram21_run0 0 0 0 6 (152808028857206) true = box30233_15_gram21_right := by decide +kernel

private def box30233_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_15_gram21_left.bind (run row30233Orientation.signs 12 0xb183b39181b0813080a6b183b083a670813080a6a0767063))).map Grid.toRows)
private def box30233_15_gram22_run0 : Option (Grid 12) := box30233_15_gram22_run0Rows.map Grid.ofRows
private theorem box30233_15_gram22_run0_eq : (box30233_15_gram21_left.bind (run row30233Orientation.signs 12 0xb183b39181b0813080a6b183b083a670813080a6a0767063)) = box30233_15_gram22_run0 := by decide +kernel

private theorem box30233_15_gram22_run : box30233_15_gram21_left.bind (run row30233Orientation.signs 12 0xb183b39181b0813080a6b183b083a670813080a6a0767063) = box30233_15_gram22_run0 :=
  box30233_15_gram22_run0_eq

def box30233_15_gram22 : Tree 12 := .close 12 0xb183b39181b0813080a6b183b083a670813080a6a0767063
private theorem box30233_15_gram22_checked : box30233_15_gram22.checkToFrom row30233Orientation.signs (fun _ => false) box30233_15_gram21_left = true :=
  Tree.checkToFrom_close_eq box30233_15_gram22_run (by decide +kernel)

private def box30233_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_15_gram21_right.bind (run row30233Orientation.signs 28 0xb0838062b391b061b63161a06130b3a860a782a6a1b5b183a0737063a372ba81a6707260326082308130a12060a780a6a0767063a062a670))).map Grid.toRows)
private def box30233_15_gram23_run0 : Option (Grid 12) := box30233_15_gram23_run0Rows.map Grid.ofRows
private theorem box30233_15_gram23_run0_eq : (box30233_15_gram21_right.bind (run row30233Orientation.signs 28 0xb0838062b391b061b63161a06130b3a860a782a6a1b5b183a0737063a372ba81a6707260326082308130a12060a780a6a0767063a062a670)) = box30233_15_gram23_run0 := by decide +kernel

private theorem box30233_15_gram23_run : box30233_15_gram21_right.bind (run row30233Orientation.signs 28 0xb0838062b391b061b63161a06130b3a860a782a6a1b5b183a0737063a372ba81a6707260326082308130a12060a780a6a0767063a062a670) = box30233_15_gram23_run0 :=
  box30233_15_gram23_run0_eq

def box30233_15_gram23 : Tree 12 := .close 28 0xb0838062b391b061b63161a06130b3a860a782a6a1b5b183a0737063a372ba81a6707260326082308130a12060a780a6a0767063a062a670
private theorem box30233_15_gram23_checked : box30233_15_gram23.checkToFrom row30233Orientation.signs (fun _ => false) box30233_15_gram21_right = true :=
  Tree.checkToFrom_close_eq box30233_15_gram23_run (by decide +kernel)

def box30233_15_gram21 : Tree 12 := .split 1 0x9143 0 6 (152808028857206) box30233_15_gram22 box30233_15_gram23
private theorem box30233_15_gram21_checked : box30233_15_gram21.checkToFrom row30233Orientation.signs (fun _ => false) box30233_15_gram20_left = true :=
  Tree.checkToFrom_split_eq box30233_15_gram21_run box30233_15_gram21_left_eq box30233_15_gram21_right_eq box30233_15_gram22_checked box30233_15_gram23_checked

private def box30233_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_15_gram20_right.bind (run row30233Orientation.signs 2 0xb1838130))).map Grid.toRows)
private def box30233_15_gram24_run0 : Option (Grid 12) := box30233_15_gram24_run0Rows.map Grid.ofRows
private theorem box30233_15_gram24_run0_eq : (box30233_15_gram20_right.bind (run row30233Orientation.signs 2 0xb1838130)) = box30233_15_gram24_run0 := by decide +kernel

private theorem box30233_15_gram24_run : box30233_15_gram20_right.bind (run row30233Orientation.signs 2 0xb1838130) = box30233_15_gram24_run0 :=
  box30233_15_gram24_run0_eq

def box30233_15_gram24 : Tree 12 := .close 2 0xb1838130
private theorem box30233_15_gram24_checked : box30233_15_gram24.checkToFrom row30233Orientation.signs (fun _ => false) box30233_15_gram20_right = true :=
  Tree.checkToFrom_close_eq box30233_15_gram24_run (by decide +kernel)

def box30233_15_gram20 : Tree 12 := .split 8 0x80a6a062a063a3623270a07670633260 1 3 (56409491003230) box30233_15_gram21 box30233_15_gram24
private theorem box30233_15_gram20_checked : box30233_15_gram20.checkToFrom row30233Orientation.signs (fun _ => false) box30233_15_gram19_left = true :=
  Tree.checkToFrom_split_eq box30233_15_gram20_run box30233_15_gram20_left_eq box30233_15_gram20_right_eq box30233_15_gram21_checked box30233_15_gram24_checked

private theorem box30233_15_gram25_run : box30233_15_gram19_right.bind (run row30233Orientation.signs 0 0x0) = box30233_15_gram19_right :=
  run_from_zero row30233Orientation.signs 0 box30233_15_gram19_right

private def box30233_15_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_15_gram19_right 0 0 1 3 (56409491003230) false).map Grid.toRows)
private def box30233_15_gram25_left : Option (Grid 12) := box30233_15_gram25_leftRows.map Grid.ofRows
private theorem box30233_15_gram25_left_eq : splitChild? row30233Orientation.signs box30233_15_gram19_right 0 0 1 3 (56409491003230) false = box30233_15_gram25_left := by decide +kernel

private def box30233_15_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_15_gram19_right 0 0 1 3 (56409491003230) true).map Grid.toRows)
private def box30233_15_gram25_right : Option (Grid 12) := box30233_15_gram25_rightRows.map Grid.ofRows
private theorem box30233_15_gram25_right_eq : splitChild? row30233Orientation.signs box30233_15_gram19_right 0 0 1 3 (56409491003230) true = box30233_15_gram25_right := by decide +kernel

private theorem box30233_15_gram26_run : box30233_15_gram25_left.bind (run row30233Orientation.signs 0 0x0) = box30233_15_gram25_left :=
  run_from_zero row30233Orientation.signs 0 box30233_15_gram25_left

private def box30233_15_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_15_gram25_left 0 0 0 6 (190735248052028) false).map Grid.toRows)
private def box30233_15_gram26_left : Option (Grid 12) := box30233_15_gram26_leftRows.map Grid.ofRows
private theorem box30233_15_gram26_left_eq : splitChild? row30233Orientation.signs box30233_15_gram25_left 0 0 0 6 (190735248052028) false = box30233_15_gram26_left := by decide +kernel

private def box30233_15_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_15_gram25_left 0 0 0 6 (190735248052028) true).map Grid.toRows)
private def box30233_15_gram26_right : Option (Grid 12) := box30233_15_gram26_rightRows.map Grid.ofRows
private theorem box30233_15_gram26_right_eq : splitChild? row30233Orientation.signs box30233_15_gram25_left 0 0 0 6 (190735248052028) true = box30233_15_gram26_right := by decide +kernel

private def box30233_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_15_gram26_left.bind (run row30233Orientation.signs 8 0xa062a073a372a3623270a07670633260))).map Grid.toRows)
private def box30233_15_gram27_run0 : Option (Grid 12) := box30233_15_gram27_run0Rows.map Grid.ofRows
private theorem box30233_15_gram27_run0_eq : (box30233_15_gram26_left.bind (run row30233Orientation.signs 8 0xa062a073a372a3623270a07670633260)) = box30233_15_gram27_run0 := by decide +kernel

private theorem box30233_15_gram27_run : box30233_15_gram26_left.bind (run row30233Orientation.signs 8 0xa062a073a372a3623270a07670633260) = box30233_15_gram27_run0 :=
  box30233_15_gram27_run0_eq

def box30233_15_gram27 : Tree 12 := .close 8 0xa062a073a372a3623270a07670633260
private theorem box30233_15_gram27_checked : box30233_15_gram27.checkToFrom row30233Orientation.signs (fun _ => false) box30233_15_gram26_left = true :=
  Tree.checkToFrom_close_eq box30233_15_gram27_run (by decide +kernel)

private def box30233_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_15_gram26_right.bind (run row30233Orientation.signs 1 0x3260))).map Grid.toRows)
private def box30233_15_gram28_run0 : Option (Grid 12) := box30233_15_gram28_run0Rows.map Grid.ofRows
private theorem box30233_15_gram28_run0_eq : (box30233_15_gram26_right.bind (run row30233Orientation.signs 1 0x3260)) = box30233_15_gram28_run0 := by decide +kernel

private theorem box30233_15_gram28_run : box30233_15_gram26_right.bind (run row30233Orientation.signs 1 0x3260) = box30233_15_gram28_run0 :=
  box30233_15_gram28_run0_eq

private def box30233_15_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_15_gram28_run0 0 0 1 3 (43142931478416) false).map Grid.toRows)
private def box30233_15_gram28_left : Option (Grid 12) := box30233_15_gram28_leftRows.map Grid.ofRows
private theorem box30233_15_gram28_left_eq : splitChild? row30233Orientation.signs box30233_15_gram28_run0 0 0 1 3 (43142931478416) false = box30233_15_gram28_left := by decide +kernel

private def box30233_15_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_15_gram28_run0 0 0 1 3 (43142931478416) true).map Grid.toRows)
private def box30233_15_gram28_right : Option (Grid 12) := box30233_15_gram28_rightRows.map Grid.ofRows
private theorem box30233_15_gram28_right_eq : splitChild? row30233Orientation.signs box30233_15_gram28_run0 0 0 1 3 (43142931478416) true = box30233_15_gram28_right := by decide +kernel

private def box30233_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_15_gram28_left.bind (run row30233Orientation.signs 1 0x9143))).map Grid.toRows)
private def box30233_15_gram29_run0 : Option (Grid 12) := box30233_15_gram29_run0Rows.map Grid.ofRows
private theorem box30233_15_gram29_run0_eq : (box30233_15_gram28_left.bind (run row30233Orientation.signs 1 0x9143)) = box30233_15_gram29_run0 := by decide +kernel

private theorem box30233_15_gram29_run : box30233_15_gram28_left.bind (run row30233Orientation.signs 1 0x9143) = box30233_15_gram29_run0 :=
  box30233_15_gram29_run0_eq

private def box30233_15_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_15_gram29_run0 0 0 0 6 (200217052850733) false).map Grid.toRows)
private def box30233_15_gram29_left : Option (Grid 12) := box30233_15_gram29_leftRows.map Grid.ofRows
private theorem box30233_15_gram29_left_eq : splitChild? row30233Orientation.signs box30233_15_gram29_run0 0 0 0 6 (200217052850733) false = box30233_15_gram29_left := by decide +kernel

private def box30233_15_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_15_gram29_run0 0 0 0 6 (200217052850733) true).map Grid.toRows)
private def box30233_15_gram29_right : Option (Grid 12) := box30233_15_gram29_rightRows.map Grid.ofRows
private theorem box30233_15_gram29_right_eq : splitChild? row30233Orientation.signs box30233_15_gram29_run0 0 0 0 6 (200217052850733) true = box30233_15_gram29_right := by decide +kernel

private def box30233_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_15_gram29_left.bind (run row30233Orientation.signs 12 0x30a2a372a362a062a34242312130a0764293706392313260))).map Grid.toRows)
private def box30233_15_gram30_run0 : Option (Grid 12) := box30233_15_gram30_run0Rows.map Grid.ofRows
private theorem box30233_15_gram30_run0_eq : (box30233_15_gram29_left.bind (run row30233Orientation.signs 12 0x30a2a372a362a062a34242312130a0764293706392313260)) = box30233_15_gram30_run0 := by decide +kernel

private theorem box30233_15_gram30_run : box30233_15_gram29_left.bind (run row30233Orientation.signs 12 0x30a2a372a362a062a34242312130a0764293706392313260) = box30233_15_gram30_run0 :=
  box30233_15_gram30_run0_eq

def box30233_15_gram30 : Tree 12 := .close 12 0x30a2a372a362a062a34242312130a0764293706392313260
private theorem box30233_15_gram30_checked : box30233_15_gram30.checkToFrom row30233Orientation.signs (fun _ => false) box30233_15_gram29_left = true :=
  Tree.checkToFrom_close_eq box30233_15_gram30_run (by decide +kernel)

private def box30233_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_15_gram29_right.bind (run row30233Orientation.signs 11 0x30a2a372a062a34242312130a0764293726392313260))).map Grid.toRows)
private def box30233_15_gram31_run0 : Option (Grid 12) := box30233_15_gram31_run0Rows.map Grid.ofRows
private theorem box30233_15_gram31_run0_eq : (box30233_15_gram29_right.bind (run row30233Orientation.signs 11 0x30a2a372a062a34242312130a0764293726392313260)) = box30233_15_gram31_run0 := by decide +kernel

private theorem box30233_15_gram31_run : box30233_15_gram29_right.bind (run row30233Orientation.signs 11 0x30a2a372a062a34242312130a0764293726392313260) = box30233_15_gram31_run0 :=
  box30233_15_gram31_run0_eq

def box30233_15_gram31 : Tree 12 := .close 11 0x30a2a372a062a34242312130a0764293726392313260
private theorem box30233_15_gram31_checked : box30233_15_gram31.checkToFrom row30233Orientation.signs (fun _ => false) box30233_15_gram29_right = true :=
  Tree.checkToFrom_close_eq box30233_15_gram31_run (by decide +kernel)

def box30233_15_gram29 : Tree 12 := .split 1 0x9143 0 6 (200217052850733) box30233_15_gram30 box30233_15_gram31
private theorem box30233_15_gram29_checked : box30233_15_gram29.checkToFrom row30233Orientation.signs (fun _ => false) box30233_15_gram28_left = true :=
  Tree.checkToFrom_split_eq box30233_15_gram29_run box30233_15_gram29_left_eq box30233_15_gram29_right_eq box30233_15_gram30_checked box30233_15_gram31_checked

private def box30233_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_15_gram28_right.bind (run row30233Orientation.signs 6 0x423142305061403161302130))).map Grid.toRows)
private def box30233_15_gram32_run0 : Option (Grid 12) := box30233_15_gram32_run0Rows.map Grid.ofRows
private theorem box30233_15_gram32_run0_eq : (box30233_15_gram28_right.bind (run row30233Orientation.signs 6 0x423142305061403161302130)) = box30233_15_gram32_run0 := by decide +kernel

private theorem box30233_15_gram32_run : box30233_15_gram28_right.bind (run row30233Orientation.signs 6 0x423142305061403161302130) = box30233_15_gram32_run0 :=
  box30233_15_gram32_run0_eq

private def box30233_15_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_15_gram32_run0 0 0 0 6 (200217052850733) false).map Grid.toRows)
private def box30233_15_gram32_left : Option (Grid 12) := box30233_15_gram32_leftRows.map Grid.ofRows
private theorem box30233_15_gram32_left_eq : splitChild? row30233Orientation.signs box30233_15_gram32_run0 0 0 0 6 (200217052850733) false = box30233_15_gram32_left := by decide +kernel

private def box30233_15_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_15_gram32_run0 0 0 0 6 (200217052850733) true).map Grid.toRows)
private def box30233_15_gram32_right : Option (Grid 12) := box30233_15_gram32_rightRows.map Grid.ofRows
private theorem box30233_15_gram32_right_eq : splitChild? row30233Orientation.signs box30233_15_gram32_run0 0 0 0 6 (200217052850733) true = box30233_15_gram32_right := by decide +kernel

private def box30233_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_15_gram32_left.bind (run row30233Orientation.signs 9 0x30a2a372a362a062a3613270a07670636130))).map Grid.toRows)
private def box30233_15_gram33_run0 : Option (Grid 12) := box30233_15_gram33_run0Rows.map Grid.ofRows
private theorem box30233_15_gram33_run0_eq : (box30233_15_gram32_left.bind (run row30233Orientation.signs 9 0x30a2a372a362a062a3613270a07670636130)) = box30233_15_gram33_run0 := by decide +kernel

private theorem box30233_15_gram33_run : box30233_15_gram32_left.bind (run row30233Orientation.signs 9 0x30a2a372a362a062a3613270a07670636130) = box30233_15_gram33_run0 :=
  box30233_15_gram33_run0_eq

def box30233_15_gram33 : Tree 12 := .close 9 0x30a2a372a362a062a3613270a07670636130
private theorem box30233_15_gram33_checked : box30233_15_gram33.checkToFrom row30233Orientation.signs (fun _ => false) box30233_15_gram32_left = true :=
  Tree.checkToFrom_close_eq box30233_15_gram33_run (by decide +kernel)

private def box30233_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_15_gram32_right.bind (run row30233Orientation.signs 23 0x402142a021a02130a420a210a273a062a342a051427032707260a0764293706392435062a1325061326061306520))).map Grid.toRows)
private def box30233_15_gram34_run0 : Option (Grid 12) := box30233_15_gram34_run0Rows.map Grid.ofRows
private theorem box30233_15_gram34_run0_eq : (box30233_15_gram32_right.bind (run row30233Orientation.signs 23 0x402142a021a02130a420a210a273a062a342a051427032707260a0764293706392435062a1325061326061306520)) = box30233_15_gram34_run0 := by decide +kernel

private theorem box30233_15_gram34_run : box30233_15_gram32_right.bind (run row30233Orientation.signs 23 0x402142a021a02130a420a210a273a062a342a051427032707260a0764293706392435062a1325061326061306520) = box30233_15_gram34_run0 :=
  box30233_15_gram34_run0_eq

def box30233_15_gram34 : Tree 12 := .close 23 0x402142a021a02130a420a210a273a062a342a051427032707260a0764293706392435062a1325061326061306520
private theorem box30233_15_gram34_checked : box30233_15_gram34.checkToFrom row30233Orientation.signs (fun _ => false) box30233_15_gram32_right = true :=
  Tree.checkToFrom_close_eq box30233_15_gram34_run (by decide +kernel)

def box30233_15_gram32 : Tree 12 := .split 6 0x423142305061403161302130 0 6 (200217052850733) box30233_15_gram33 box30233_15_gram34
private theorem box30233_15_gram32_checked : box30233_15_gram32.checkToFrom row30233Orientation.signs (fun _ => false) box30233_15_gram28_right = true :=
  Tree.checkToFrom_split_eq box30233_15_gram32_run box30233_15_gram32_left_eq box30233_15_gram32_right_eq box30233_15_gram33_checked box30233_15_gram34_checked

def box30233_15_gram28 : Tree 12 := .split 1 0x3260 1 3 (43142931478416) box30233_15_gram29 box30233_15_gram32
private theorem box30233_15_gram28_checked : box30233_15_gram28.checkToFrom row30233Orientation.signs (fun _ => false) box30233_15_gram26_right = true :=
  Tree.checkToFrom_split_eq box30233_15_gram28_run box30233_15_gram28_left_eq box30233_15_gram28_right_eq box30233_15_gram29_checked box30233_15_gram32_checked

def box30233_15_gram26 : Tree 12 := .split 0 0x0 0 6 (190735248052028) box30233_15_gram27 box30233_15_gram28
private theorem box30233_15_gram26_checked : box30233_15_gram26.checkToFrom row30233Orientation.signs (fun _ => false) box30233_15_gram25_left = true :=
  Tree.checkToFrom_split_eq box30233_15_gram26_run box30233_15_gram26_left_eq box30233_15_gram26_right_eq box30233_15_gram27_checked box30233_15_gram28_checked

private def box30233_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_15_gram25_right.bind (run row30233Orientation.signs 1 0x4031))).map Grid.toRows)
private def box30233_15_gram35_run0 : Option (Grid 12) := box30233_15_gram35_run0Rows.map Grid.ofRows
private theorem box30233_15_gram35_run0_eq : (box30233_15_gram25_right.bind (run row30233Orientation.signs 1 0x4031)) = box30233_15_gram35_run0 := by decide +kernel

private theorem box30233_15_gram35_run : box30233_15_gram25_right.bind (run row30233Orientation.signs 1 0x4031) = box30233_15_gram35_run0 :=
  box30233_15_gram35_run0_eq

private def box30233_15_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_15_gram35_run0 0 0 0 6 (190735248052028) false).map Grid.toRows)
private def box30233_15_gram35_left : Option (Grid 12) := box30233_15_gram35_leftRows.map Grid.ofRows
private theorem box30233_15_gram35_left_eq : splitChild? row30233Orientation.signs box30233_15_gram35_run0 0 0 0 6 (190735248052028) false = box30233_15_gram35_left := by decide +kernel

private def box30233_15_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_15_gram35_run0 0 0 0 6 (190735248052028) true).map Grid.toRows)
private def box30233_15_gram35_right : Option (Grid 12) := box30233_15_gram35_rightRows.map Grid.ofRows
private theorem box30233_15_gram35_right_eq : splitChild? row30233Orientation.signs box30233_15_gram35_run0 0 0 0 6 (190735248052028) true = box30233_15_gram35_right := by decide +kernel

private def box30233_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_15_gram35_left.bind (run row30233Orientation.signs 8 0xa062a073a372a3623270a07670633260))).map Grid.toRows)
private def box30233_15_gram36_run0 : Option (Grid 12) := box30233_15_gram36_run0Rows.map Grid.ofRows
private theorem box30233_15_gram36_run0_eq : (box30233_15_gram35_left.bind (run row30233Orientation.signs 8 0xa062a073a372a3623270a07670633260)) = box30233_15_gram36_run0 := by decide +kernel

private theorem box30233_15_gram36_run : box30233_15_gram35_left.bind (run row30233Orientation.signs 8 0xa062a073a372a3623270a07670633260) = box30233_15_gram36_run0 :=
  box30233_15_gram36_run0_eq

def box30233_15_gram36 : Tree 12 := .close 8 0xa062a073a372a3623270a07670633260
private theorem box30233_15_gram36_checked : box30233_15_gram36.checkToFrom row30233Orientation.signs (fun _ => false) box30233_15_gram35_left = true :=
  Tree.checkToFrom_close_eq box30233_15_gram36_run (by decide +kernel)

private def box30233_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_15_gram35_right.bind (run row30233Orientation.signs 8 0x50623270423065207063506132606130))).map Grid.toRows)
private def box30233_15_gram37_run0 : Option (Grid 12) := box30233_15_gram37_run0Rows.map Grid.ofRows
private theorem box30233_15_gram37_run0_eq : (box30233_15_gram35_right.bind (run row30233Orientation.signs 8 0x50623270423065207063506132606130)) = box30233_15_gram37_run0 := by decide +kernel

private theorem box30233_15_gram37_run : box30233_15_gram35_right.bind (run row30233Orientation.signs 8 0x50623270423065207063506132606130) = box30233_15_gram37_run0 :=
  box30233_15_gram37_run0_eq

private def box30233_15_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_15_gram37_run0 0 0 1 3 (69676050528044) false).map Grid.toRows)
private def box30233_15_gram37_left : Option (Grid 12) := box30233_15_gram37_leftRows.map Grid.ofRows
private theorem box30233_15_gram37_left_eq : splitChild? row30233Orientation.signs box30233_15_gram37_run0 0 0 1 3 (69676050528044) false = box30233_15_gram37_left := by decide +kernel

private def box30233_15_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_15_gram37_run0 0 0 1 3 (69676050528044) true).map Grid.toRows)
private def box30233_15_gram37_right : Option (Grid 12) := box30233_15_gram37_rightRows.map Grid.ofRows
private theorem box30233_15_gram37_right_eq : splitChild? row30233Orientation.signs box30233_15_gram37_run0 0 0 1 3 (69676050528044) true = box30233_15_gram37_right := by decide +kernel

private def box30233_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_15_gram37_left.bind (run row30233Orientation.signs 18 0x429392435062652042939243506265204293924350624270652050614231403161302130))).map Grid.toRows)
private def box30233_15_gram38_run0 : Option (Grid 12) := box30233_15_gram38_run0Rows.map Grid.ofRows
private theorem box30233_15_gram38_run0_eq : (box30233_15_gram37_left.bind (run row30233Orientation.signs 18 0x429392435062652042939243506265204293924350624270652050614231403161302130)) = box30233_15_gram38_run0 := by decide +kernel

private theorem box30233_15_gram38_run : box30233_15_gram37_left.bind (run row30233Orientation.signs 18 0x429392435062652042939243506265204293924350624270652050614231403161302130) = box30233_15_gram38_run0 :=
  box30233_15_gram38_run0_eq

private def box30233_15_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_15_gram38_run0 0 0 0 6 (200217052850733) false).map Grid.toRows)
private def box30233_15_gram38_left : Option (Grid 12) := box30233_15_gram38_leftRows.map Grid.ofRows
private theorem box30233_15_gram38_left_eq : splitChild? row30233Orientation.signs box30233_15_gram38_run0 0 0 0 6 (200217052850733) false = box30233_15_gram38_left := by decide +kernel

private def box30233_15_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_15_gram38_run0 0 0 0 6 (200217052850733) true).map Grid.toRows)
private def box30233_15_gram38_right : Option (Grid 12) := box30233_15_gram38_rightRows.map Grid.ofRows
private theorem box30233_15_gram38_right_eq : splitChild? row30233Orientation.signs box30233_15_gram38_run0 0 0 0 6 (200217052850733) true = box30233_15_gram38_right := by decide +kernel

private def box30233_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_15_gram38_left.bind (run row30233Orientation.signs 10 0x30a2a372a362a062a3423270a076429370633260))).map Grid.toRows)
private def box30233_15_gram39_run0 : Option (Grid 12) := box30233_15_gram39_run0Rows.map Grid.ofRows
private theorem box30233_15_gram39_run0_eq : (box30233_15_gram38_left.bind (run row30233Orientation.signs 10 0x30a2a372a362a062a3423270a076429370633260)) = box30233_15_gram39_run0 := by decide +kernel

private theorem box30233_15_gram39_run : box30233_15_gram38_left.bind (run row30233Orientation.signs 10 0x30a2a372a362a062a3423270a076429370633260) = box30233_15_gram39_run0 :=
  box30233_15_gram39_run0_eq

def box30233_15_gram39 : Tree 12 := .close 10 0x30a2a372a362a062a3423270a076429370633260
private theorem box30233_15_gram39_checked : box30233_15_gram39.checkToFrom row30233Orientation.signs (fun _ => false) box30233_15_gram38_left = true :=
  Tree.checkToFrom_close_eq box30233_15_gram39_run (by decide +kernel)

private def box30233_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_15_gram38_right.bind (run row30233Orientation.signs 23 0x40a2a472a062a432a361a051427032707260a076a17442937163706392435062a432506142707260326061306520))).map Grid.toRows)
private def box30233_15_gram40_run0 : Option (Grid 12) := box30233_15_gram40_run0Rows.map Grid.ofRows
private theorem box30233_15_gram40_run0_eq : (box30233_15_gram38_right.bind (run row30233Orientation.signs 23 0x40a2a472a062a432a361a051427032707260a076a17442937163706392435062a432506142707260326061306520)) = box30233_15_gram40_run0 := by decide +kernel

private theorem box30233_15_gram40_run : box30233_15_gram38_right.bind (run row30233Orientation.signs 23 0x40a2a472a062a432a361a051427032707260a076a17442937163706392435062a432506142707260326061306520) = box30233_15_gram40_run0 :=
  box30233_15_gram40_run0_eq

def box30233_15_gram40 : Tree 12 := .close 23 0x40a2a472a062a432a361a051427032707260a076a17442937163706392435062a432506142707260326061306520
private theorem box30233_15_gram40_checked : box30233_15_gram40.checkToFrom row30233Orientation.signs (fun _ => false) box30233_15_gram38_right = true :=
  Tree.checkToFrom_close_eq box30233_15_gram40_run (by decide +kernel)

def box30233_15_gram38 : Tree 12 := .split 18 0x429392435062652042939243506265204293924350624270652050614231403161302130 0 6 (200217052850733) box30233_15_gram39 box30233_15_gram40
private theorem box30233_15_gram38_checked : box30233_15_gram38.checkToFrom row30233Orientation.signs (fun _ => false) box30233_15_gram37_left = true :=
  Tree.checkToFrom_split_eq box30233_15_gram38_run box30233_15_gram38_left_eq box30233_15_gram38_right_eq box30233_15_gram39_checked box30233_15_gram40_checked

private def box30233_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_15_gram37_right.bind (run row30233Orientation.signs 20 0x10a7a1657163a062a05161306520a076706350626052653150315310506253615061653161305310))).map Grid.toRows)
private def box30233_15_gram41_run0 : Option (Grid 12) := box30233_15_gram41_run0Rows.map Grid.ofRows
private theorem box30233_15_gram41_run0_eq : (box30233_15_gram37_right.bind (run row30233Orientation.signs 20 0x10a7a1657163a062a05161306520a076706350626052653150315310506253615061653161305310)) = box30233_15_gram41_run0 := by decide +kernel

private theorem box30233_15_gram41_run : box30233_15_gram37_right.bind (run row30233Orientation.signs 20 0x10a7a1657163a062a05161306520a076706350626052653150315310506253615061653161305310) = box30233_15_gram41_run0 :=
  box30233_15_gram41_run0_eq

def box30233_15_gram41 : Tree 12 := .close 20 0x10a7a1657163a062a05161306520a076706350626052653150315310506253615061653161305310
private theorem box30233_15_gram41_checked : box30233_15_gram41.checkToFrom row30233Orientation.signs (fun _ => false) box30233_15_gram37_right = true :=
  Tree.checkToFrom_close_eq box30233_15_gram41_run (by decide +kernel)

def box30233_15_gram37 : Tree 12 := .split 8 0x50623270423065207063506132606130 1 3 (69676050528044) box30233_15_gram38 box30233_15_gram41
private theorem box30233_15_gram37_checked : box30233_15_gram37.checkToFrom row30233Orientation.signs (fun _ => false) box30233_15_gram35_right = true :=
  Tree.checkToFrom_split_eq box30233_15_gram37_run box30233_15_gram37_left_eq box30233_15_gram37_right_eq box30233_15_gram38_checked box30233_15_gram41_checked

def box30233_15_gram35 : Tree 12 := .split 1 0x4031 0 6 (190735248052028) box30233_15_gram36 box30233_15_gram37
private theorem box30233_15_gram35_checked : box30233_15_gram35.checkToFrom row30233Orientation.signs (fun _ => false) box30233_15_gram25_right = true :=
  Tree.checkToFrom_split_eq box30233_15_gram35_run box30233_15_gram35_left_eq box30233_15_gram35_right_eq box30233_15_gram36_checked box30233_15_gram37_checked

def box30233_15_gram25 : Tree 12 := .split 0 0x0 1 3 (56409491003230) box30233_15_gram26 box30233_15_gram35
private theorem box30233_15_gram25_checked : box30233_15_gram25.checkToFrom row30233Orientation.signs (fun _ => false) box30233_15_gram19_right = true :=
  Tree.checkToFrom_split_eq box30233_15_gram25_run box30233_15_gram25_left_eq box30233_15_gram25_right_eq box30233_15_gram26_checked box30233_15_gram35_checked

def box30233_15_gram19 : Tree 12 := .split 0 0x0 0 6 (171771638454617) box30233_15_gram20 box30233_15_gram25
private theorem box30233_15_gram19_checked : box30233_15_gram19.checkToFrom row30233Orientation.signs (fun _ => false) box30233_15_gram18_left = true :=
  Tree.checkToFrom_split_eq box30233_15_gram19_run box30233_15_gram19_left_eq box30233_15_gram19_right_eq box30233_15_gram20_checked box30233_15_gram25_checked

private def box30233_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_15_gram18_right.bind (run row30233Orientation.signs 2 0x50212130))).map Grid.toRows)
private def box30233_15_gram42_run0 : Option (Grid 12) := box30233_15_gram42_run0Rows.map Grid.ofRows
private theorem box30233_15_gram42_run0_eq : (box30233_15_gram18_right.bind (run row30233Orientation.signs 2 0x50212130)) = box30233_15_gram42_run0 := by decide +kernel

private theorem box30233_15_gram42_run : box30233_15_gram18_right.bind (run row30233Orientation.signs 2 0x50212130) = box30233_15_gram42_run0 :=
  box30233_15_gram42_run0_eq

private def box30233_15_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_15_gram42_run0 0 0 0 6 (171771638454617) false).map Grid.toRows)
private def box30233_15_gram42_left : Option (Grid 12) := box30233_15_gram42_leftRows.map Grid.ofRows
private theorem box30233_15_gram42_left_eq : splitChild? row30233Orientation.signs box30233_15_gram42_run0 0 0 0 6 (171771638454617) false = box30233_15_gram42_left := by decide +kernel

private def box30233_15_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_15_gram42_run0 0 0 0 6 (171771638454617) true).map Grid.toRows)
private def box30233_15_gram42_right : Option (Grid 12) := box30233_15_gram42_rightRows.map Grid.ofRows
private theorem box30233_15_gram42_right_eq : splitChild? row30233Orientation.signs box30233_15_gram42_run0 0 0 0 6 (171771638454617) true = box30233_15_gram42_right := by decide +kernel

private def box30233_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_15_gram42_left.bind (run row30233Orientation.signs 13 0x10a5a0626052a051502121502130a15250213270213070633260))).map Grid.toRows)
private def box30233_15_gram43_run0 : Option (Grid 12) := box30233_15_gram43_run0Rows.map Grid.ofRows
private theorem box30233_15_gram43_run0_eq : (box30233_15_gram42_left.bind (run row30233Orientation.signs 13 0x10a5a0626052a051502121502130a15250213270213070633260)) = box30233_15_gram43_run0 := by decide +kernel

private theorem box30233_15_gram43_run : box30233_15_gram42_left.bind (run row30233Orientation.signs 13 0x10a5a0626052a051502121502130a15250213270213070633260) = box30233_15_gram43_run0 :=
  box30233_15_gram43_run0_eq

def box30233_15_gram43 : Tree 12 := .close 13 0x10a5a0626052a051502121502130a15250213270213070633260
private theorem box30233_15_gram43_checked : box30233_15_gram43.checkToFrom row30233Orientation.signs (fun _ => false) box30233_15_gram42_left = true :=
  Tree.checkToFrom_close_eq box30233_15_gram43_run (by decide +kernel)

private def box30233_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_15_gram42_right.bind (run row30233Orientation.signs 32 0xa16261323270215021303210a165706361535062a1526052603250213270215021306520532061203210706350626052536150213270215021306520706350626052502132702150652070635062605250212150652050625021215021306520506250213270215065207063506261306520))).map Grid.toRows)
private def box30233_15_gram44_run0 : Option (Grid 12) := box30233_15_gram44_run0Rows.map Grid.ofRows
private theorem box30233_15_gram44_run0_eq : (box30233_15_gram42_right.bind (run row30233Orientation.signs 32 0xa16261323270215021303210a165706361535062a1526052603250213270215021306520532061203210706350626052536150213270215021306520706350626052502132702150652070635062605250212150652050625021215021306520506250213270215065207063506261306520)) = box30233_15_gram44_run0 := by decide +kernel

private def box30233_15_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_15_gram44_run0.bind (run row30233Orientation.signs 25 0xa16261323270215021303210a165706361535062a15260526032502132702150213065205320612032107063506260525361))).map Grid.toRows)
private def box30233_15_gram44_run32 : Option (Grid 12) := box30233_15_gram44_run32Rows.map Grid.ofRows
private theorem box30233_15_gram44_run32_eq : (box30233_15_gram44_run0.bind (run row30233Orientation.signs 25 0xa16261323270215021303210a165706361535062a15260526032502132702150213065205320612032107063506260525361)) = box30233_15_gram44_run32 := by decide +kernel

private theorem box30233_15_gram44_run : box30233_15_gram42_right.bind (run row30233Orientation.signs 57 0xa16261323270215021303210a165706361535062a1526052603250213270215021306520532061203210706350626052536150213270215021306520706350626052502132702150652070635062605250212150652050625021215021306520506250213270215065207063506261306520) = box30233_15_gram44_run32 :=
  run_from_eq row30233Orientation.signs 32 25 0xa16261323270215021303210a165706361535062a1526052603250213270215021306520532061203210706350626052536150213270215021306520706350626052502132702150652070635062605250212150652050625021215021306520506250213270215065207063506261306520 box30233_15_gram44_run0_eq (box30233_15_gram44_run32_eq)

def box30233_15_gram44 : Tree 12 := .close 57 0xa16261323270215021303210a165706361535062a1526052603250213270215021306520532061203210706350626052536150213270215021306520706350626052502132702150652070635062605250212150652050625021215021306520506250213270215065207063506261306520
private theorem box30233_15_gram44_checked : box30233_15_gram44.checkToFrom row30233Orientation.signs (fun _ => false) box30233_15_gram42_right = true :=
  Tree.checkToFrom_close_eq box30233_15_gram44_run (by decide +kernel)

def box30233_15_gram42 : Tree 12 := .split 2 0x50212130 0 6 (171771638454617) box30233_15_gram43 box30233_15_gram44
private theorem box30233_15_gram42_checked : box30233_15_gram42.checkToFrom row30233Orientation.signs (fun _ => false) box30233_15_gram18_right = true :=
  Tree.checkToFrom_split_eq box30233_15_gram42_run box30233_15_gram42_left_eq box30233_15_gram42_right_eq box30233_15_gram43_checked box30233_15_gram44_checked

def box30233_15_gram18 : Tree 12 := .split 2 0x32705062 1 3 (82942610052858) box30233_15_gram19 box30233_15_gram42
private theorem box30233_15_gram18_checked : box30233_15_gram18.checkToFrom row30233Orientation.signs (fun _ => false) box30233_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box30233_15_gram18_run box30233_15_gram18_left_eq box30233_15_gram18_right_eq box30233_15_gram19_checked box30233_15_gram42_checked

def box30233_15_gram0 : Tree 12 := .split 5 0x3140a386974360724031 0 6 (133844419259796) box30233_15_gram1 box30233_15_gram18
private theorem box30233_15_gram0_checked : box30233_15_gram0.checkToFrom row30233Orientation.signs (fun _ => false) box30233_15_start = true :=
  Tree.checkToFrom_split_eq box30233_15_gram0_run box30233_15_gram0_left_eq box30233_15_gram0_right_eq box30233_15_gram1_checked box30233_15_gram18_checked

def box30233_15 : CoherenceTree 12 := .box box30233_15_gram0

theorem box30233_15_checked : box30233_15.withAngles row30233Pattern row30233Orientation.signs row30233Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30233Pattern) (s := row30233Orientation.signs) (cuts := row30233Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box30233_15_gram0)
    box30233_15_start_eq box30233_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
