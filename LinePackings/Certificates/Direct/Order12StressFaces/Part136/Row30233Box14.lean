module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30233Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30233Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30233 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30233_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30233Pattern row30233Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box30233_14_start : Option (Grid 12) := box30233_14_startRows.map Grid.ofRows
private theorem box30233_14_start_eq : (some (angleStart row30233Pattern row30233Cuts (208959985835573, 209329421742506))) = box30233_14_start := by decide +kernel

private def box30233_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_14_start.bind (run row30233Orientation.signs 4 0xa386974360723140))).map Grid.toRows)
private def box30233_14_gram0_run0 : Option (Grid 12) := box30233_14_gram0_run0Rows.map Grid.ofRows
private theorem box30233_14_gram0_run0_eq : (box30233_14_start.bind (run row30233Orientation.signs 4 0xa386974360723140)) = box30233_14_gram0_run0 := by decide +kernel

private theorem box30233_14_gram0_run : box30233_14_start.bind (run row30233Orientation.signs 4 0xa386974360723140) = box30233_14_gram0_run0 :=
  box30233_14_gram0_run0_eq

private def box30233_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_14_gram0_run0 0 0 0 6 (133202044065256) false).map Grid.toRows)
private def box30233_14_gram0_left : Option (Grid 12) := box30233_14_gram0_leftRows.map Grid.ofRows
private theorem box30233_14_gram0_left_eq : splitChild? row30233Orientation.signs box30233_14_gram0_run0 0 0 0 6 (133202044065256) false = box30233_14_gram0_left := by decide +kernel

private def box30233_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_14_gram0_run0 0 0 0 6 (133202044065256) true).map Grid.toRows)
private def box30233_14_gram0_right : Option (Grid 12) := box30233_14_gram0_rightRows.map Grid.ofRows
private theorem box30233_14_gram0_right_eq : splitChild? row30233Orientation.signs box30233_14_gram0_run0 0 0 0 6 (133202044065256) true = box30233_14_gram0_right := by decide +kernel

private def box30233_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_14_gram0_left.bind (run row30233Orientation.signs 4 0xa0638063a3623260))).map Grid.toRows)
private def box30233_14_gram1_run0 : Option (Grid 12) := box30233_14_gram1_run0Rows.map Grid.ofRows
private theorem box30233_14_gram1_run0_eq : (box30233_14_gram0_left.bind (run row30233Orientation.signs 4 0xa0638063a3623260)) = box30233_14_gram1_run0 := by decide +kernel

private theorem box30233_14_gram1_run : box30233_14_gram0_left.bind (run row30233Orientation.signs 4 0xa0638063a3623260) = box30233_14_gram1_run0 :=
  box30233_14_gram1_run0_eq

private def box30233_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_14_gram1_run0 0 0 1 3 (82542570343543) false).map Grid.toRows)
private def box30233_14_gram1_left : Option (Grid 12) := box30233_14_gram1_leftRows.map Grid.ofRows
private theorem box30233_14_gram1_left_eq : splitChild? row30233Orientation.signs box30233_14_gram1_run0 0 0 1 3 (82542570343543) false = box30233_14_gram1_left := by decide +kernel

private def box30233_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_14_gram1_run0 0 0 1 3 (82542570343543) true).map Grid.toRows)
private def box30233_14_gram1_right : Option (Grid 12) := box30233_14_gram1_rightRows.map Grid.ofRows
private theorem box30233_14_gram1_right_eq : splitChild? row30233Orientation.signs box30233_14_gram1_run0 0 0 1 3 (82542570343543) true = box30233_14_gram1_right := by decide +kernel

private def box30233_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_14_gram1_left.bind (run row30233Orientation.signs 1 0x9143))).map Grid.toRows)
private def box30233_14_gram2_run0 : Option (Grid 12) := box30233_14_gram2_run0Rows.map Grid.ofRows
private theorem box30233_14_gram2_run0_eq : (box30233_14_gram1_left.bind (run row30233Orientation.signs 1 0x9143)) = box30233_14_gram2_run0 := by decide +kernel

private theorem box30233_14_gram2_run : box30233_14_gram1_left.bind (run row30233Orientation.signs 1 0x9143) = box30233_14_gram2_run0 :=
  box30233_14_gram2_run0_eq

private def box30233_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_14_gram2_run0 0 0 0 6 (95138355226631) false).map Grid.toRows)
private def box30233_14_gram2_left : Option (Grid 12) := box30233_14_gram2_leftRows.map Grid.ofRows
private theorem box30233_14_gram2_left_eq : splitChild? row30233Orientation.signs box30233_14_gram2_run0 0 0 0 6 (95138355226631) false = box30233_14_gram2_left := by decide +kernel

private def box30233_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_14_gram2_run0 0 0 0 6 (95138355226631) true).map Grid.toRows)
private def box30233_14_gram2_right : Option (Grid 12) := box30233_14_gram2_rightRows.map Grid.ofRows
private theorem box30233_14_gram2_right_eq : splitChild? row30233Orientation.signs box30233_14_gram2_run0 0 0 0 6 (95138355226631) true = box30233_14_gram2_right := by decide +kernel

private def box30233_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_14_gram2_left.bind (run row30233Orientation.signs 6 0x813090769063706360727260))).map Grid.toRows)
private def box30233_14_gram3_run0 : Option (Grid 12) := box30233_14_gram3_run0Rows.map Grid.ofRows
private theorem box30233_14_gram3_run0_eq : (box30233_14_gram2_left.bind (run row30233Orientation.signs 6 0x813090769063706360727260)) = box30233_14_gram3_run0 := by decide +kernel

private theorem box30233_14_gram3_run : box30233_14_gram2_left.bind (run row30233Orientation.signs 6 0x813090769063706360727260) = box30233_14_gram3_run0 :=
  box30233_14_gram3_run0_eq

private def box30233_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_14_gram3_run0 0 0 1 3 (55660466301126) false).map Grid.toRows)
private def box30233_14_gram3_left : Option (Grid 12) := box30233_14_gram3_leftRows.map Grid.ofRows
private theorem box30233_14_gram3_left_eq : splitChild? row30233Orientation.signs box30233_14_gram3_run0 0 0 1 3 (55660466301126) false = box30233_14_gram3_left := by decide +kernel

private def box30233_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_14_gram3_run0 0 0 1 3 (55660466301126) true).map Grid.toRows)
private def box30233_14_gram3_right : Option (Grid 12) := box30233_14_gram3_rightRows.map Grid.ofRows
private theorem box30233_14_gram3_right_eq : splitChild? row30233Orientation.signs box30233_14_gram3_run0 0 0 1 3 (55660466301126) true = box30233_14_gram3_right := by decide +kernel

private def box30233_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_14_gram3_left.bind (run row30233Orientation.signs 20 0xb196b183b36161b9b6a881b6b196b691ba6161b9b6a8ba6161b9b6a8ba61b69161949143b6316130))).map Grid.toRows)
private def box30233_14_gram4_run0 : Option (Grid 12) := box30233_14_gram4_run0Rows.map Grid.ofRows
private theorem box30233_14_gram4_run0_eq : (box30233_14_gram3_left.bind (run row30233Orientation.signs 20 0xb196b183b36161b9b6a881b6b196b691ba6161b9b6a8ba6161b9b6a8ba61b69161949143b6316130)) = box30233_14_gram4_run0 := by decide +kernel

private theorem box30233_14_gram4_run : box30233_14_gram3_left.bind (run row30233Orientation.signs 20 0xb196b183b36161b9b6a881b6b196b691ba6161b9b6a8ba6161b9b6a8ba61b69161949143b6316130) = box30233_14_gram4_run0 :=
  box30233_14_gram4_run0_eq

def box30233_14_gram4 : Tree 12 := .close 20 0xb196b183b36161b9b6a881b6b196b691ba6161b9b6a8ba6161b9b6a8ba61b69161949143b6316130
private theorem box30233_14_gram4_checked : box30233_14_gram4.checkToFrom row30233Orientation.signs (fun _ => false) box30233_14_gram3_left = true :=
  Tree.checkToFrom_close_eq box30233_14_gram4_run (by decide +kernel)

private def box30233_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_14_gram3_right.bind (run row30233Orientation.signs 1 0x9310))).map Grid.toRows)
private def box30233_14_gram5_run0 : Option (Grid 12) := box30233_14_gram5_run0Rows.map Grid.ofRows
private theorem box30233_14_gram5_run0_eq : (box30233_14_gram3_right.bind (run row30233Orientation.signs 1 0x9310)) = box30233_14_gram5_run0 := by decide +kernel

private theorem box30233_14_gram5_run : box30233_14_gram3_right.bind (run row30233Orientation.signs 1 0x9310) = box30233_14_gram5_run0 :=
  box30233_14_gram5_run0_eq

def box30233_14_gram5 : Tree 12 := .close 1 0x9310
private theorem box30233_14_gram5_checked : box30233_14_gram5.checkToFrom row30233Orientation.signs (fun _ => false) box30233_14_gram3_right = true :=
  Tree.checkToFrom_close_eq box30233_14_gram5_run (by decide +kernel)

def box30233_14_gram3 : Tree 12 := .split 6 0x813090769063706360727260 1 3 (55660466301126) box30233_14_gram4 box30233_14_gram5
private theorem box30233_14_gram3_checked : box30233_14_gram3.checkToFrom row30233Orientation.signs (fun _ => false) box30233_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box30233_14_gram3_run box30233_14_gram3_left_eq box30233_14_gram3_right_eq box30233_14_gram4_checked box30233_14_gram5_checked

private def box30233_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_14_gram2_right.bind (run row30233Orientation.signs 4 0x80a6a0727063a062))).map Grid.toRows)
private def box30233_14_gram6_run0 : Option (Grid 12) := box30233_14_gram6_run0Rows.map Grid.ofRows
private theorem box30233_14_gram6_run0_eq : (box30233_14_gram2_right.bind (run row30233Orientation.signs 4 0x80a6a0727063a062)) = box30233_14_gram6_run0 := by decide +kernel

private theorem box30233_14_gram6_run : box30233_14_gram2_right.bind (run row30233Orientation.signs 4 0x80a6a0727063a062) = box30233_14_gram6_run0 :=
  box30233_14_gram6_run0_eq

private def box30233_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_14_gram6_run0 0 0 1 3 (55660466301126) false).map Grid.toRows)
private def box30233_14_gram6_left : Option (Grid 12) := box30233_14_gram6_leftRows.map Grid.ofRows
private theorem box30233_14_gram6_left_eq : splitChild? row30233Orientation.signs box30233_14_gram6_run0 0 0 1 3 (55660466301126) false = box30233_14_gram6_left := by decide +kernel

private def box30233_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_14_gram6_run0 0 0 1 3 (55660466301126) true).map Grid.toRows)
private def box30233_14_gram6_right : Option (Grid 12) := box30233_14_gram6_rightRows.map Grid.ofRows
private theorem box30233_14_gram6_right_eq : splitChild? row30233Orientation.signs box30233_14_gram6_run0 0 0 1 3 (55660466301126) true = box30233_14_gram6_right := by decide +kernel

private def box30233_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_14_gram6_left.bind (run row30233Orientation.signs 1 0x9143))).map Grid.toRows)
private def box30233_14_gram7_run0 : Option (Grid 12) := box30233_14_gram7_run0Rows.map Grid.ofRows
private theorem box30233_14_gram7_run0_eq : (box30233_14_gram6_left.bind (run row30233Orientation.signs 1 0x9143)) = box30233_14_gram7_run0 := by decide +kernel

private theorem box30233_14_gram7_run : box30233_14_gram6_left.bind (run row30233Orientation.signs 1 0x9143) = box30233_14_gram7_run0 :=
  box30233_14_gram7_run0_eq

private def box30233_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_14_gram7_run0 0 0 0 6 (114170199645943) false).map Grid.toRows)
private def box30233_14_gram7_left : Option (Grid 12) := box30233_14_gram7_leftRows.map Grid.ofRows
private theorem box30233_14_gram7_left_eq : splitChild? row30233Orientation.signs box30233_14_gram7_run0 0 0 0 6 (114170199645943) false = box30233_14_gram7_left := by decide +kernel

private def box30233_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_14_gram7_run0 0 0 0 6 (114170199645943) true).map Grid.toRows)
private def box30233_14_gram7_right : Option (Grid 12) := box30233_14_gram7_rightRows.map Grid.ofRows
private theorem box30233_14_gram7_right_eq : splitChild? row30233Orientation.signs box30233_14_gram7_run0 0 0 0 6 (114170199645943) true = box30233_14_gram7_right := by decide +kernel

private def box30233_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_14_gram7_left.bind (run row30233Orientation.signs 3 0x813080a6a086))).map Grid.toRows)
private def box30233_14_gram8_run0 : Option (Grid 12) := box30233_14_gram8_run0Rows.map Grid.ofRows
private theorem box30233_14_gram8_run0_eq : (box30233_14_gram7_left.bind (run row30233Orientation.signs 3 0x813080a6a086)) = box30233_14_gram8_run0 := by decide +kernel

private theorem box30233_14_gram8_run : box30233_14_gram7_left.bind (run row30233Orientation.signs 3 0x813080a6a086) = box30233_14_gram8_run0 :=
  box30233_14_gram8_run0_eq

private def box30233_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_14_gram8_run0 0 0 1 3 (42219414279918) false).map Grid.toRows)
private def box30233_14_gram8_left : Option (Grid 12) := box30233_14_gram8_leftRows.map Grid.ofRows
private theorem box30233_14_gram8_left_eq : splitChild? row30233Orientation.signs box30233_14_gram8_run0 0 0 1 3 (42219414279918) false = box30233_14_gram8_left := by decide +kernel

private def box30233_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_14_gram8_run0 0 0 1 3 (42219414279918) true).map Grid.toRows)
private def box30233_14_gram8_right : Option (Grid 12) := box30233_14_gram8_rightRows.map Grid.ofRows
private theorem box30233_14_gram8_right_eq : splitChild? row30233Orientation.signs box30233_14_gram8_run0 0 0 1 3 (42219414279918) true = box30233_14_gram8_right := by decide +kernel

private def box30233_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_14_gram8_left.bind (run row30233Orientation.signs 3 0xb183b391b183))).map Grid.toRows)
private def box30233_14_gram9_run0 : Option (Grid 12) := box30233_14_gram9_run0Rows.map Grid.ofRows
private theorem box30233_14_gram9_run0_eq : (box30233_14_gram8_left.bind (run row30233Orientation.signs 3 0xb183b391b183)) = box30233_14_gram9_run0 := by decide +kernel

private theorem box30233_14_gram9_run : box30233_14_gram8_left.bind (run row30233Orientation.signs 3 0xb183b391b183) = box30233_14_gram9_run0 :=
  box30233_14_gram9_run0_eq

def box30233_14_gram9 : Tree 12 := .close 3 0xb183b391b183
private theorem box30233_14_gram9_checked : box30233_14_gram9.checkToFrom row30233Orientation.signs (fun _ => false) box30233_14_gram8_left = true :=
  Tree.checkToFrom_close_eq box30233_14_gram9_run (by decide +kernel)

private def box30233_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_14_gram8_right.bind (run row30233Orientation.signs 2 0xb1838130))).map Grid.toRows)
private def box30233_14_gram10_run0 : Option (Grid 12) := box30233_14_gram10_run0Rows.map Grid.ofRows
private theorem box30233_14_gram10_run0_eq : (box30233_14_gram8_right.bind (run row30233Orientation.signs 2 0xb1838130)) = box30233_14_gram10_run0 := by decide +kernel

private theorem box30233_14_gram10_run : box30233_14_gram8_right.bind (run row30233Orientation.signs 2 0xb1838130) = box30233_14_gram10_run0 :=
  box30233_14_gram10_run0_eq

def box30233_14_gram10 : Tree 12 := .close 2 0xb1838130
private theorem box30233_14_gram10_checked : box30233_14_gram10.checkToFrom row30233Orientation.signs (fun _ => false) box30233_14_gram8_right = true :=
  Tree.checkToFrom_close_eq box30233_14_gram10_run (by decide +kernel)

def box30233_14_gram8 : Tree 12 := .split 3 0x813080a6a086 1 3 (42219414279918) box30233_14_gram9 box30233_14_gram10
private theorem box30233_14_gram8_checked : box30233_14_gram8.checkToFrom row30233Orientation.signs (fun _ => false) box30233_14_gram7_left = true :=
  Tree.checkToFrom_split_eq box30233_14_gram8_run box30233_14_gram8_left_eq box30233_14_gram8_right_eq box30233_14_gram9_checked box30233_14_gram10_checked

private def box30233_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_14_gram7_right.bind (run row30233Orientation.signs 16 0xb183b39181b0b183b0838130807287a282a6823080a6a08672637063a0623260))).map Grid.toRows)
private def box30233_14_gram11_run0 : Option (Grid 12) := box30233_14_gram11_run0Rows.map Grid.ofRows
private theorem box30233_14_gram11_run0_eq : (box30233_14_gram7_right.bind (run row30233Orientation.signs 16 0xb183b39181b0b183b0838130807287a282a6823080a6a08672637063a0623260)) = box30233_14_gram11_run0 := by decide +kernel

private theorem box30233_14_gram11_run : box30233_14_gram7_right.bind (run row30233Orientation.signs 16 0xb183b39181b0b183b0838130807287a282a6823080a6a08672637063a0623260) = box30233_14_gram11_run0 :=
  box30233_14_gram11_run0_eq

def box30233_14_gram11 : Tree 12 := .close 16 0xb183b39181b0b183b0838130807287a282a6823080a6a08672637063a0623260
private theorem box30233_14_gram11_checked : box30233_14_gram11.checkToFrom row30233Orientation.signs (fun _ => false) box30233_14_gram7_right = true :=
  Tree.checkToFrom_close_eq box30233_14_gram11_run (by decide +kernel)

def box30233_14_gram7 : Tree 12 := .split 1 0x9143 0 6 (114170199645943) box30233_14_gram8 box30233_14_gram11
private theorem box30233_14_gram7_checked : box30233_14_gram7.checkToFrom row30233Orientation.signs (fun _ => false) box30233_14_gram6_left = true :=
  Tree.checkToFrom_split_eq box30233_14_gram7_run box30233_14_gram7_left_eq box30233_14_gram7_right_eq box30233_14_gram8_checked box30233_14_gram11_checked

private def box30233_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_14_gram6_right.bind (run row30233Orientation.signs 2 0xb1838130))).map Grid.toRows)
private def box30233_14_gram12_run0 : Option (Grid 12) := box30233_14_gram12_run0Rows.map Grid.ofRows
private theorem box30233_14_gram12_run0_eq : (box30233_14_gram6_right.bind (run row30233Orientation.signs 2 0xb1838130)) = box30233_14_gram12_run0 := by decide +kernel

private theorem box30233_14_gram12_run : box30233_14_gram6_right.bind (run row30233Orientation.signs 2 0xb1838130) = box30233_14_gram12_run0 :=
  box30233_14_gram12_run0_eq

def box30233_14_gram12 : Tree 12 := .close 2 0xb1838130
private theorem box30233_14_gram12_checked : box30233_14_gram12.checkToFrom row30233Orientation.signs (fun _ => false) box30233_14_gram6_right = true :=
  Tree.checkToFrom_close_eq box30233_14_gram12_run (by decide +kernel)

def box30233_14_gram6 : Tree 12 := .split 4 0x80a6a0727063a062 1 3 (55660466301126) box30233_14_gram7 box30233_14_gram12
private theorem box30233_14_gram6_checked : box30233_14_gram6.checkToFrom row30233Orientation.signs (fun _ => false) box30233_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box30233_14_gram6_run box30233_14_gram6_left_eq box30233_14_gram6_right_eq box30233_14_gram7_checked box30233_14_gram12_checked

def box30233_14_gram2 : Tree 12 := .split 1 0x9143 0 6 (95138355226631) box30233_14_gram3 box30233_14_gram6
private theorem box30233_14_gram2_checked : box30233_14_gram2.checkToFrom row30233Orientation.signs (fun _ => false) box30233_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box30233_14_gram2_run box30233_14_gram2_left_eq box30233_14_gram2_right_eq box30233_14_gram3_checked box30233_14_gram6_checked

private def box30233_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_14_gram1_right.bind (run row30233Orientation.signs 28 0x21a7a18671a5716361a2a172a162612021a6a18671a571636153a162a1526130213053106153325131407520532053104031502181302130))).map Grid.toRows)
private def box30233_14_gram13_run0 : Option (Grid 12) := box30233_14_gram13_run0Rows.map Grid.ofRows
private theorem box30233_14_gram13_run0_eq : (box30233_14_gram1_right.bind (run row30233Orientation.signs 28 0x21a7a18671a5716361a2a172a162612021a6a18671a571636153a162a1526130213053106153325131407520532053104031502181302130)) = box30233_14_gram13_run0 := by decide +kernel

private theorem box30233_14_gram13_run : box30233_14_gram1_right.bind (run row30233Orientation.signs 28 0x21a7a18671a5716361a2a172a162612021a6a18671a571636153a162a1526130213053106153325131407520532053104031502181302130) = box30233_14_gram13_run0 :=
  box30233_14_gram13_run0_eq

def box30233_14_gram13 : Tree 12 := .close 28 0x21a7a18671a5716361a2a172a162612021a6a18671a571636153a162a1526130213053106153325131407520532053104031502181302130
private theorem box30233_14_gram13_checked : box30233_14_gram13.checkToFrom row30233Orientation.signs (fun _ => false) box30233_14_gram1_right = true :=
  Tree.checkToFrom_close_eq box30233_14_gram13_run (by decide +kernel)

def box30233_14_gram1 : Tree 12 := .split 4 0xa0638063a3623260 1 3 (82542570343543) box30233_14_gram2 box30233_14_gram13
private theorem box30233_14_gram1_checked : box30233_14_gram1.checkToFrom row30233Orientation.signs (fun _ => false) box30233_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box30233_14_gram1_run box30233_14_gram1_left_eq box30233_14_gram1_right_eq box30233_14_gram2_checked box30233_14_gram13_checked

private def box30233_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_14_gram0_right.bind (run row30233Orientation.signs 2 0x32705062))).map Grid.toRows)
private def box30233_14_gram14_run0 : Option (Grid 12) := box30233_14_gram14_run0Rows.map Grid.ofRows
private theorem box30233_14_gram14_run0_eq : (box30233_14_gram0_right.bind (run row30233Orientation.signs 2 0x32705062)) = box30233_14_gram14_run0 := by decide +kernel

private theorem box30233_14_gram14_run : box30233_14_gram0_right.bind (run row30233Orientation.signs 2 0x32705062) = box30233_14_gram14_run0 :=
  box30233_14_gram14_run0_eq

private def box30233_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_14_gram14_run0 0 0 1 3 (82542570343543) false).map Grid.toRows)
private def box30233_14_gram14_left : Option (Grid 12) := box30233_14_gram14_leftRows.map Grid.ofRows
private theorem box30233_14_gram14_left_eq : splitChild? row30233Orientation.signs box30233_14_gram14_run0 0 0 1 3 (82542570343543) false = box30233_14_gram14_left := by decide +kernel

private def box30233_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_14_gram14_run0 0 0 1 3 (82542570343543) true).map Grid.toRows)
private def box30233_14_gram14_right : Option (Grid 12) := box30233_14_gram14_rightRows.map Grid.ofRows
private theorem box30233_14_gram14_right_eq : splitChild? row30233Orientation.signs box30233_14_gram14_run0 0 0 1 3 (82542570343543) true = box30233_14_gram14_right := by decide +kernel

private theorem box30233_14_gram15_run : box30233_14_gram14_left.bind (run row30233Orientation.signs 0 0x0) = box30233_14_gram14_left :=
  run_from_zero row30233Orientation.signs 0 box30233_14_gram14_left

private def box30233_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_14_gram14_left 0 0 0 6 (171265732903881) false).map Grid.toRows)
private def box30233_14_gram15_left : Option (Grid 12) := box30233_14_gram15_leftRows.map Grid.ofRows
private theorem box30233_14_gram15_left_eq : splitChild? row30233Orientation.signs box30233_14_gram14_left 0 0 0 6 (171265732903881) false = box30233_14_gram15_left := by decide +kernel

private def box30233_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_14_gram14_left 0 0 0 6 (171265732903881) true).map Grid.toRows)
private def box30233_14_gram15_right : Option (Grid 12) := box30233_14_gram15_rightRows.map Grid.ofRows
private theorem box30233_14_gram15_right_eq : splitChild? row30233Orientation.signs box30233_14_gram14_left 0 0 0 6 (171265732903881) true = box30233_14_gram15_right := by decide +kernel

private def box30233_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_14_gram15_left.bind (run row30233Orientation.signs 8 0x80a6a062a063a3623270a07670633260))).map Grid.toRows)
private def box30233_14_gram16_run0 : Option (Grid 12) := box30233_14_gram16_run0Rows.map Grid.ofRows
private theorem box30233_14_gram16_run0_eq : (box30233_14_gram15_left.bind (run row30233Orientation.signs 8 0x80a6a062a063a3623270a07670633260)) = box30233_14_gram16_run0 := by decide +kernel

private theorem box30233_14_gram16_run : box30233_14_gram15_left.bind (run row30233Orientation.signs 8 0x80a6a062a063a3623270a07670633260) = box30233_14_gram16_run0 :=
  box30233_14_gram16_run0_eq

private def box30233_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_14_gram16_run0 0 0 1 3 (55660466301126) false).map Grid.toRows)
private def box30233_14_gram16_left : Option (Grid 12) := box30233_14_gram16_leftRows.map Grid.ofRows
private theorem box30233_14_gram16_left_eq : splitChild? row30233Orientation.signs box30233_14_gram16_run0 0 0 1 3 (55660466301126) false = box30233_14_gram16_left := by decide +kernel

private def box30233_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_14_gram16_run0 0 0 1 3 (55660466301126) true).map Grid.toRows)
private def box30233_14_gram16_right : Option (Grid 12) := box30233_14_gram16_rightRows.map Grid.ofRows
private theorem box30233_14_gram16_right_eq : splitChild? row30233Orientation.signs box30233_14_gram16_run0 0 0 1 3 (55660466301126) true = box30233_14_gram16_right := by decide +kernel

private theorem box30233_14_gram17_run : box30233_14_gram16_left.bind (run row30233Orientation.signs 0 0x0) = box30233_14_gram16_left :=
  run_from_zero row30233Orientation.signs 0 box30233_14_gram16_left

private def box30233_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_14_gram16_left 0 0 0 6 (152233888484568) false).map Grid.toRows)
private def box30233_14_gram17_left : Option (Grid 12) := box30233_14_gram17_leftRows.map Grid.ofRows
private theorem box30233_14_gram17_left_eq : splitChild? row30233Orientation.signs box30233_14_gram16_left 0 0 0 6 (152233888484568) false = box30233_14_gram17_left := by decide +kernel

private def box30233_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_14_gram16_left 0 0 0 6 (152233888484568) true).map Grid.toRows)
private def box30233_14_gram17_right : Option (Grid 12) := box30233_14_gram17_rightRows.map Grid.ofRows
private theorem box30233_14_gram17_right_eq : splitChild? row30233Orientation.signs box30233_14_gram16_left 0 0 0 6 (152233888484568) true = box30233_14_gram17_right := by decide +kernel

private def box30233_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_14_gram17_left.bind (run row30233Orientation.signs 8 0xb18381b08130b310b08380a6a0767063))).map Grid.toRows)
private def box30233_14_gram18_run0 : Option (Grid 12) := box30233_14_gram18_run0Rows.map Grid.ofRows
private theorem box30233_14_gram18_run0_eq : (box30233_14_gram17_left.bind (run row30233Orientation.signs 8 0xb18381b08130b310b08380a6a0767063)) = box30233_14_gram18_run0 := by decide +kernel

private theorem box30233_14_gram18_run : box30233_14_gram17_left.bind (run row30233Orientation.signs 8 0xb18381b08130b310b08380a6a0767063) = box30233_14_gram18_run0 :=
  box30233_14_gram18_run0_eq

def box30233_14_gram18 : Tree 12 := .close 8 0xb18381b08130b310b08380a6a0767063
private theorem box30233_14_gram18_checked : box30233_14_gram18.checkToFrom row30233Orientation.signs (fun _ => false) box30233_14_gram17_left = true :=
  Tree.checkToFrom_close_eq box30233_14_gram18_run (by decide +kernel)

private def box30233_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_14_gram17_right.bind (run row30233Orientation.signs 6 0xb183813080a6a076a062a670))).map Grid.toRows)
private def box30233_14_gram19_run0 : Option (Grid 12) := box30233_14_gram19_run0Rows.map Grid.ofRows
private theorem box30233_14_gram19_run0_eq : (box30233_14_gram17_right.bind (run row30233Orientation.signs 6 0xb183813080a6a076a062a670)) = box30233_14_gram19_run0 := by decide +kernel

private theorem box30233_14_gram19_run : box30233_14_gram17_right.bind (run row30233Orientation.signs 6 0xb183813080a6a076a062a670) = box30233_14_gram19_run0 :=
  box30233_14_gram19_run0_eq

def box30233_14_gram19 : Tree 12 := .close 6 0xb183813080a6a076a062a670
private theorem box30233_14_gram19_checked : box30233_14_gram19.checkToFrom row30233Orientation.signs (fun _ => false) box30233_14_gram17_right = true :=
  Tree.checkToFrom_close_eq box30233_14_gram19_run (by decide +kernel)

def box30233_14_gram17 : Tree 12 := .split 0 0x0 0 6 (152233888484568) box30233_14_gram18 box30233_14_gram19
private theorem box30233_14_gram17_checked : box30233_14_gram17.checkToFrom row30233Orientation.signs (fun _ => false) box30233_14_gram16_left = true :=
  Tree.checkToFrom_split_eq box30233_14_gram17_run box30233_14_gram17_left_eq box30233_14_gram17_right_eq box30233_14_gram18_checked box30233_14_gram19_checked

private def box30233_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_14_gram16_right.bind (run row30233Orientation.signs 2 0xb1838130))).map Grid.toRows)
private def box30233_14_gram20_run0 : Option (Grid 12) := box30233_14_gram20_run0Rows.map Grid.ofRows
private theorem box30233_14_gram20_run0_eq : (box30233_14_gram16_right.bind (run row30233Orientation.signs 2 0xb1838130)) = box30233_14_gram20_run0 := by decide +kernel

private theorem box30233_14_gram20_run : box30233_14_gram16_right.bind (run row30233Orientation.signs 2 0xb1838130) = box30233_14_gram20_run0 :=
  box30233_14_gram20_run0_eq

def box30233_14_gram20 : Tree 12 := .close 2 0xb1838130
private theorem box30233_14_gram20_checked : box30233_14_gram20.checkToFrom row30233Orientation.signs (fun _ => false) box30233_14_gram16_right = true :=
  Tree.checkToFrom_close_eq box30233_14_gram20_run (by decide +kernel)

def box30233_14_gram16 : Tree 12 := .split 8 0x80a6a062a063a3623270a07670633260 1 3 (55660466301126) box30233_14_gram17 box30233_14_gram20
private theorem box30233_14_gram16_checked : box30233_14_gram16.checkToFrom row30233Orientation.signs (fun _ => false) box30233_14_gram15_left = true :=
  Tree.checkToFrom_split_eq box30233_14_gram16_run box30233_14_gram16_left_eq box30233_14_gram16_right_eq box30233_14_gram17_checked box30233_14_gram20_checked

private theorem box30233_14_gram21_run : box30233_14_gram15_right.bind (run row30233Orientation.signs 0 0x0) = box30233_14_gram15_right :=
  run_from_zero row30233Orientation.signs 0 box30233_14_gram15_right

private def box30233_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_14_gram15_right 0 0 1 3 (55660466301126) false).map Grid.toRows)
private def box30233_14_gram21_left : Option (Grid 12) := box30233_14_gram21_leftRows.map Grid.ofRows
private theorem box30233_14_gram21_left_eq : splitChild? row30233Orientation.signs box30233_14_gram15_right 0 0 1 3 (55660466301126) false = box30233_14_gram21_left := by decide +kernel

private def box30233_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_14_gram15_right 0 0 1 3 (55660466301126) true).map Grid.toRows)
private def box30233_14_gram21_right : Option (Grid 12) := box30233_14_gram21_rightRows.map Grid.ofRows
private theorem box30233_14_gram21_right_eq : splitChild? row30233Orientation.signs box30233_14_gram15_right 0 0 1 3 (55660466301126) true = box30233_14_gram21_right := by decide +kernel

private theorem box30233_14_gram22_run : box30233_14_gram21_left.bind (run row30233Orientation.signs 0 0x0) = box30233_14_gram21_left :=
  run_from_zero row30233Orientation.signs 0 box30233_14_gram21_left

private def box30233_14_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_14_gram21_left 0 0 0 6 (190297577323193) false).map Grid.toRows)
private def box30233_14_gram22_left : Option (Grid 12) := box30233_14_gram22_leftRows.map Grid.ofRows
private theorem box30233_14_gram22_left_eq : splitChild? row30233Orientation.signs box30233_14_gram21_left 0 0 0 6 (190297577323193) false = box30233_14_gram22_left := by decide +kernel

private def box30233_14_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_14_gram21_left 0 0 0 6 (190297577323193) true).map Grid.toRows)
private def box30233_14_gram22_right : Option (Grid 12) := box30233_14_gram22_rightRows.map Grid.ofRows
private theorem box30233_14_gram22_right_eq : splitChild? row30233Orientation.signs box30233_14_gram21_left 0 0 0 6 (190297577323193) true = box30233_14_gram22_right := by decide +kernel

private def box30233_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_14_gram22_left.bind (run row30233Orientation.signs 8 0xa062a073a372a3623270a07670633260))).map Grid.toRows)
private def box30233_14_gram23_run0 : Option (Grid 12) := box30233_14_gram23_run0Rows.map Grid.ofRows
private theorem box30233_14_gram23_run0_eq : (box30233_14_gram22_left.bind (run row30233Orientation.signs 8 0xa062a073a372a3623270a07670633260)) = box30233_14_gram23_run0 := by decide +kernel

private theorem box30233_14_gram23_run : box30233_14_gram22_left.bind (run row30233Orientation.signs 8 0xa062a073a372a3623270a07670633260) = box30233_14_gram23_run0 :=
  box30233_14_gram23_run0_eq

def box30233_14_gram23 : Tree 12 := .close 8 0xa062a073a372a3623270a07670633260
private theorem box30233_14_gram23_checked : box30233_14_gram23.checkToFrom row30233Orientation.signs (fun _ => false) box30233_14_gram22_left = true :=
  Tree.checkToFrom_close_eq box30233_14_gram23_run (by decide +kernel)

private def box30233_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_14_gram22_right.bind (run row30233Orientation.signs 2 0xa0763260))).map Grid.toRows)
private def box30233_14_gram24_run0 : Option (Grid 12) := box30233_14_gram24_run0Rows.map Grid.ofRows
private theorem box30233_14_gram24_run0_eq : (box30233_14_gram22_right.bind (run row30233Orientation.signs 2 0xa0763260)) = box30233_14_gram24_run0 := by decide +kernel

private theorem box30233_14_gram24_run : box30233_14_gram22_right.bind (run row30233Orientation.signs 2 0xa0763260) = box30233_14_gram24_run0 :=
  box30233_14_gram24_run0_eq

private def box30233_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_14_gram24_run0 0 0 1 3 (42219414279918) false).map Grid.toRows)
private def box30233_14_gram24_left : Option (Grid 12) := box30233_14_gram24_leftRows.map Grid.ofRows
private theorem box30233_14_gram24_left_eq : splitChild? row30233Orientation.signs box30233_14_gram24_run0 0 0 1 3 (42219414279918) false = box30233_14_gram24_left := by decide +kernel

private def box30233_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_14_gram24_run0 0 0 1 3 (42219414279918) true).map Grid.toRows)
private def box30233_14_gram24_right : Option (Grid 12) := box30233_14_gram24_rightRows.map Grid.ofRows
private theorem box30233_14_gram24_right_eq : splitChild? row30233Orientation.signs box30233_14_gram24_run0 0 0 1 3 (42219414279918) true = box30233_14_gram24_right := by decide +kernel

private def box30233_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_14_gram24_left.bind (run row30233Orientation.signs 1 0x2130))).map Grid.toRows)
private def box30233_14_gram25_run0 : Option (Grid 12) := box30233_14_gram25_run0Rows.map Grid.ofRows
private theorem box30233_14_gram25_run0_eq : (box30233_14_gram24_left.bind (run row30233Orientation.signs 1 0x2130)) = box30233_14_gram25_run0 := by decide +kernel

private theorem box30233_14_gram25_run : box30233_14_gram24_left.bind (run row30233Orientation.signs 1 0x2130) = box30233_14_gram25_run0 :=
  box30233_14_gram25_run0_eq

private def box30233_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_14_gram25_run0 0 0 0 6 (199813499532849) false).map Grid.toRows)
private def box30233_14_gram25_left : Option (Grid 12) := box30233_14_gram25_leftRows.map Grid.ofRows
private theorem box30233_14_gram25_left_eq : splitChild? row30233Orientation.signs box30233_14_gram25_run0 0 0 0 6 (199813499532849) false = box30233_14_gram25_left := by decide +kernel

private def box30233_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_14_gram25_run0 0 0 0 6 (199813499532849) true).map Grid.toRows)
private def box30233_14_gram25_right : Option (Grid 12) := box30233_14_gram25_rightRows.map Grid.ofRows
private theorem box30233_14_gram25_right_eq : splitChild? row30233Orientation.signs box30233_14_gram25_run0 0 0 0 6 (199813499532849) true = box30233_14_gram25_right := by decide +kernel

private def box30233_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_14_gram25_left.bind (run row30233Orientation.signs 7 0x30a2a372a362a062a36132606120))).map Grid.toRows)
private def box30233_14_gram26_run0 : Option (Grid 12) := box30233_14_gram26_run0Rows.map Grid.ofRows
private theorem box30233_14_gram26_run0_eq : (box30233_14_gram25_left.bind (run row30233Orientation.signs 7 0x30a2a372a362a062a36132606120)) = box30233_14_gram26_run0 := by decide +kernel

private theorem box30233_14_gram26_run : box30233_14_gram25_left.bind (run row30233Orientation.signs 7 0x30a2a372a362a062a36132606120) = box30233_14_gram26_run0 :=
  box30233_14_gram26_run0_eq

def box30233_14_gram26 : Tree 12 := .close 7 0x30a2a372a362a062a36132606120
private theorem box30233_14_gram26_checked : box30233_14_gram26.checkToFrom row30233Orientation.signs (fun _ => false) box30233_14_gram25_left = true :=
  Tree.checkToFrom_close_eq box30233_14_gram26_run (by decide +kernel)

private def box30233_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_14_gram25_right.bind (run row30233Orientation.signs 8 0xa05150212130a120a08650a2a0623260))).map Grid.toRows)
private def box30233_14_gram27_run0 : Option (Grid 12) := box30233_14_gram27_run0Rows.map Grid.ofRows
private theorem box30233_14_gram27_run0_eq : (box30233_14_gram25_right.bind (run row30233Orientation.signs 8 0xa05150212130a120a08650a2a0623260)) = box30233_14_gram27_run0 := by decide +kernel

private theorem box30233_14_gram27_run : box30233_14_gram25_right.bind (run row30233Orientation.signs 8 0xa05150212130a120a08650a2a0623260) = box30233_14_gram27_run0 :=
  box30233_14_gram27_run0_eq

def box30233_14_gram27 : Tree 12 := .close 8 0xa05150212130a120a08650a2a0623260
private theorem box30233_14_gram27_checked : box30233_14_gram27.checkToFrom row30233Orientation.signs (fun _ => false) box30233_14_gram25_right = true :=
  Tree.checkToFrom_close_eq box30233_14_gram27_run (by decide +kernel)

def box30233_14_gram25 : Tree 12 := .split 1 0x2130 0 6 (199813499532849) box30233_14_gram26 box30233_14_gram27
private theorem box30233_14_gram25_checked : box30233_14_gram25.checkToFrom row30233Orientation.signs (fun _ => false) box30233_14_gram24_left = true :=
  Tree.checkToFrom_split_eq box30233_14_gram25_run box30233_14_gram25_left_eq box30233_14_gram25_right_eq box30233_14_gram26_checked box30233_14_gram27_checked

private def box30233_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_14_gram24_right.bind (run row30233Orientation.signs 6 0xa05150626520506161302130))).map Grid.toRows)
private def box30233_14_gram28_run0 : Option (Grid 12) := box30233_14_gram28_run0Rows.map Grid.ofRows
private theorem box30233_14_gram28_run0_eq : (box30233_14_gram24_right.bind (run row30233Orientation.signs 6 0xa05150626520506161302130)) = box30233_14_gram28_run0 := by decide +kernel

private theorem box30233_14_gram28_run : box30233_14_gram24_right.bind (run row30233Orientation.signs 6 0xa05150626520506161302130) = box30233_14_gram28_run0 :=
  box30233_14_gram28_run0_eq

private def box30233_14_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_14_gram28_run0 0 0 0 6 (199813499532849) false).map Grid.toRows)
private def box30233_14_gram28_left : Option (Grid 12) := box30233_14_gram28_leftRows.map Grid.ofRows
private theorem box30233_14_gram28_left_eq : splitChild? row30233Orientation.signs box30233_14_gram28_run0 0 0 0 6 (199813499532849) false = box30233_14_gram28_left := by decide +kernel

private def box30233_14_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_14_gram28_run0 0 0 0 6 (199813499532849) true).map Grid.toRows)
private def box30233_14_gram28_right : Option (Grid 12) := box30233_14_gram28_rightRows.map Grid.ofRows
private theorem box30233_14_gram28_right_eq : splitChild? row30233Orientation.signs box30233_14_gram28_run0 0 0 0 6 (199813499532849) true = box30233_14_gram28_right := by decide +kernel

private def box30233_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_14_gram28_left.bind (run row30233Orientation.signs 7 0x30a2a372a362a062a36132606130))).map Grid.toRows)
private def box30233_14_gram29_run0 : Option (Grid 12) := box30233_14_gram29_run0Rows.map Grid.ofRows
private theorem box30233_14_gram29_run0_eq : (box30233_14_gram28_left.bind (run row30233Orientation.signs 7 0x30a2a372a362a062a36132606130)) = box30233_14_gram29_run0 := by decide +kernel

private theorem box30233_14_gram29_run : box30233_14_gram28_left.bind (run row30233Orientation.signs 7 0x30a2a372a362a062a36132606130) = box30233_14_gram29_run0 :=
  box30233_14_gram29_run0_eq

def box30233_14_gram29 : Tree 12 := .close 7 0x30a2a372a362a062a36132606130
private theorem box30233_14_gram29_checked : box30233_14_gram29.checkToFrom row30233Orientation.signs (fun _ => false) box30233_14_gram28_left = true :=
  Tree.checkToFrom_close_eq box30233_14_gram29_run (by decide +kernel)

private def box30233_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_14_gram28_right.bind (run row30233Orientation.signs 4 0xa051a12050a2a062))).map Grid.toRows)
private def box30233_14_gram30_run0 : Option (Grid 12) := box30233_14_gram30_run0Rows.map Grid.ofRows
private theorem box30233_14_gram30_run0_eq : (box30233_14_gram28_right.bind (run row30233Orientation.signs 4 0xa051a12050a2a062)) = box30233_14_gram30_run0 := by decide +kernel

private theorem box30233_14_gram30_run : box30233_14_gram28_right.bind (run row30233Orientation.signs 4 0xa051a12050a2a062) = box30233_14_gram30_run0 :=
  box30233_14_gram30_run0_eq

def box30233_14_gram30 : Tree 12 := .close 4 0xa051a12050a2a062
private theorem box30233_14_gram30_checked : box30233_14_gram30.checkToFrom row30233Orientation.signs (fun _ => false) box30233_14_gram28_right = true :=
  Tree.checkToFrom_close_eq box30233_14_gram30_run (by decide +kernel)

def box30233_14_gram28 : Tree 12 := .split 6 0xa05150626520506161302130 0 6 (199813499532849) box30233_14_gram29 box30233_14_gram30
private theorem box30233_14_gram28_checked : box30233_14_gram28.checkToFrom row30233Orientation.signs (fun _ => false) box30233_14_gram24_right = true :=
  Tree.checkToFrom_split_eq box30233_14_gram28_run box30233_14_gram28_left_eq box30233_14_gram28_right_eq box30233_14_gram29_checked box30233_14_gram30_checked

def box30233_14_gram24 : Tree 12 := .split 2 0xa0763260 1 3 (42219414279918) box30233_14_gram25 box30233_14_gram28
private theorem box30233_14_gram24_checked : box30233_14_gram24.checkToFrom row30233Orientation.signs (fun _ => false) box30233_14_gram22_right = true :=
  Tree.checkToFrom_split_eq box30233_14_gram24_run box30233_14_gram24_left_eq box30233_14_gram24_right_eq box30233_14_gram25_checked box30233_14_gram28_checked

def box30233_14_gram22 : Tree 12 := .split 0 0x0 0 6 (190297577323193) box30233_14_gram23 box30233_14_gram24
private theorem box30233_14_gram22_checked : box30233_14_gram22.checkToFrom row30233Orientation.signs (fun _ => false) box30233_14_gram21_left = true :=
  Tree.checkToFrom_split_eq box30233_14_gram22_run box30233_14_gram22_left_eq box30233_14_gram22_right_eq box30233_14_gram23_checked box30233_14_gram24_checked

private def box30233_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_14_gram21_right.bind (run row30233Orientation.signs 1 0x4031))).map Grid.toRows)
private def box30233_14_gram31_run0 : Option (Grid 12) := box30233_14_gram31_run0Rows.map Grid.ofRows
private theorem box30233_14_gram31_run0_eq : (box30233_14_gram21_right.bind (run row30233Orientation.signs 1 0x4031)) = box30233_14_gram31_run0 := by decide +kernel

private theorem box30233_14_gram31_run : box30233_14_gram21_right.bind (run row30233Orientation.signs 1 0x4031) = box30233_14_gram31_run0 :=
  box30233_14_gram31_run0_eq

private def box30233_14_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_14_gram31_run0 0 0 0 6 (190297577323193) false).map Grid.toRows)
private def box30233_14_gram31_left : Option (Grid 12) := box30233_14_gram31_leftRows.map Grid.ofRows
private theorem box30233_14_gram31_left_eq : splitChild? row30233Orientation.signs box30233_14_gram31_run0 0 0 0 6 (190297577323193) false = box30233_14_gram31_left := by decide +kernel

private def box30233_14_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_14_gram31_run0 0 0 0 6 (190297577323193) true).map Grid.toRows)
private def box30233_14_gram31_right : Option (Grid 12) := box30233_14_gram31_rightRows.map Grid.ofRows
private theorem box30233_14_gram31_right_eq : splitChild? row30233Orientation.signs box30233_14_gram31_run0 0 0 0 6 (190297577323193) true = box30233_14_gram31_right := by decide +kernel

private def box30233_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_14_gram31_left.bind (run row30233Orientation.signs 8 0xa062a073a372a3623270a07670633260))).map Grid.toRows)
private def box30233_14_gram32_run0 : Option (Grid 12) := box30233_14_gram32_run0Rows.map Grid.ofRows
private theorem box30233_14_gram32_run0_eq : (box30233_14_gram31_left.bind (run row30233Orientation.signs 8 0xa062a073a372a3623270a07670633260)) = box30233_14_gram32_run0 := by decide +kernel

private theorem box30233_14_gram32_run : box30233_14_gram31_left.bind (run row30233Orientation.signs 8 0xa062a073a372a3623270a07670633260) = box30233_14_gram32_run0 :=
  box30233_14_gram32_run0_eq

def box30233_14_gram32 : Tree 12 := .close 8 0xa062a073a372a3623270a07670633260
private theorem box30233_14_gram32_checked : box30233_14_gram32.checkToFrom row30233Orientation.signs (fun _ => false) box30233_14_gram31_left = true :=
  Tree.checkToFrom_close_eq box30233_14_gram32_run (by decide +kernel)

private def box30233_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_14_gram31_right.bind (run row30233Orientation.signs 6 0x42303270a076706350616130))).map Grid.toRows)
private def box30233_14_gram33_run0 : Option (Grid 12) := box30233_14_gram33_run0Rows.map Grid.ofRows
private theorem box30233_14_gram33_run0_eq : (box30233_14_gram31_right.bind (run row30233Orientation.signs 6 0x42303270a076706350616130)) = box30233_14_gram33_run0 := by decide +kernel

private theorem box30233_14_gram33_run : box30233_14_gram31_right.bind (run row30233Orientation.signs 6 0x42303270a076706350616130) = box30233_14_gram33_run0 :=
  box30233_14_gram33_run0_eq

private def box30233_14_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_14_gram33_run0 0 0 1 3 (69101518322334) false).map Grid.toRows)
private def box30233_14_gram33_left : Option (Grid 12) := box30233_14_gram33_leftRows.map Grid.ofRows
private theorem box30233_14_gram33_left_eq : splitChild? row30233Orientation.signs box30233_14_gram33_run0 0 0 1 3 (69101518322334) false = box30233_14_gram33_left := by decide +kernel

private def box30233_14_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_14_gram33_run0 0 0 1 3 (69101518322334) true).map Grid.toRows)
private def box30233_14_gram33_right : Option (Grid 12) := box30233_14_gram33_rightRows.map Grid.ofRows
private theorem box30233_14_gram33_right_eq : splitChild? row30233Orientation.signs box30233_14_gram33_run0 0 0 1 3 (69101518322334) true = box30233_14_gram33_right := by decide +kernel

private def box30233_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_14_gram33_left.bind (run row30233Orientation.signs 12 0xa05121505062652050626520506265205061403161302130))).map Grid.toRows)
private def box30233_14_gram34_run0 : Option (Grid 12) := box30233_14_gram34_run0Rows.map Grid.ofRows
private theorem box30233_14_gram34_run0_eq : (box30233_14_gram33_left.bind (run row30233Orientation.signs 12 0xa05121505062652050626520506265205061403161302130)) = box30233_14_gram34_run0 := by decide +kernel

private theorem box30233_14_gram34_run : box30233_14_gram33_left.bind (run row30233Orientation.signs 12 0xa05121505062652050626520506265205061403161302130) = box30233_14_gram34_run0 :=
  box30233_14_gram34_run0_eq

private def box30233_14_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_14_gram34_run0 0 0 0 6 (199813499532849) false).map Grid.toRows)
private def box30233_14_gram34_left : Option (Grid 12) := box30233_14_gram34_leftRows.map Grid.ofRows
private theorem box30233_14_gram34_left_eq : splitChild? row30233Orientation.signs box30233_14_gram34_run0 0 0 0 6 (199813499532849) false = box30233_14_gram34_left := by decide +kernel

private def box30233_14_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_14_gram34_run0 0 0 0 6 (199813499532849) true).map Grid.toRows)
private def box30233_14_gram34_right : Option (Grid 12) := box30233_14_gram34_rightRows.map Grid.ofRows
private theorem box30233_14_gram34_right_eq : splitChild? row30233Orientation.signs box30233_14_gram34_run0 0 0 0 6 (199813499532849) true = box30233_14_gram34_right := by decide +kernel

private def box30233_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_14_gram34_left.bind (run row30233Orientation.signs 9 0x402142a021a042707260a120a2107063a062))).map Grid.toRows)
private def box30233_14_gram35_run0 : Option (Grid 12) := box30233_14_gram35_run0Rows.map Grid.ofRows
private theorem box30233_14_gram35_run0_eq : (box30233_14_gram34_left.bind (run row30233Orientation.signs 9 0x402142a021a042707260a120a2107063a062)) = box30233_14_gram35_run0 := by decide +kernel

private theorem box30233_14_gram35_run : box30233_14_gram34_left.bind (run row30233Orientation.signs 9 0x402142a021a042707260a120a2107063a062) = box30233_14_gram35_run0 :=
  box30233_14_gram35_run0_eq

def box30233_14_gram35 : Tree 12 := .close 9 0x402142a021a042707260a120a2107063a062
private theorem box30233_14_gram35_checked : box30233_14_gram35.checkToFrom row30233Orientation.signs (fun _ => false) box30233_14_gram34_left = true :=
  Tree.checkToFrom_close_eq box30233_14_gram35_run (by decide +kernel)

private def box30233_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_14_gram34_right.bind (run row30233Orientation.signs 3 0xa051a120a062))).map Grid.toRows)
private def box30233_14_gram36_run0 : Option (Grid 12) := box30233_14_gram36_run0Rows.map Grid.ofRows
private theorem box30233_14_gram36_run0_eq : (box30233_14_gram34_right.bind (run row30233Orientation.signs 3 0xa051a120a062)) = box30233_14_gram36_run0 := by decide +kernel

private theorem box30233_14_gram36_run : box30233_14_gram34_right.bind (run row30233Orientation.signs 3 0xa051a120a062) = box30233_14_gram36_run0 :=
  box30233_14_gram36_run0_eq

def box30233_14_gram36 : Tree 12 := .close 3 0xa051a120a062
private theorem box30233_14_gram36_checked : box30233_14_gram36.checkToFrom row30233Orientation.signs (fun _ => false) box30233_14_gram34_right = true :=
  Tree.checkToFrom_close_eq box30233_14_gram36_run (by decide +kernel)

def box30233_14_gram34 : Tree 12 := .split 12 0xa05121505062652050626520506265205061403161302130 0 6 (199813499532849) box30233_14_gram35 box30233_14_gram36
private theorem box30233_14_gram34_checked : box30233_14_gram34.checkToFrom row30233Orientation.signs (fun _ => false) box30233_14_gram33_left = true :=
  Tree.checkToFrom_split_eq box30233_14_gram34_run box30233_14_gram34_left_eq box30233_14_gram34_right_eq box30233_14_gram35_checked box30233_14_gram36_checked

private def box30233_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_14_gram33_right.bind (run row30233Orientation.signs 19 0x10a7a165a0626520a076706350626052a0516531503153107163506253615061653161305310))).map Grid.toRows)
private def box30233_14_gram37_run0 : Option (Grid 12) := box30233_14_gram37_run0Rows.map Grid.ofRows
private theorem box30233_14_gram37_run0_eq : (box30233_14_gram33_right.bind (run row30233Orientation.signs 19 0x10a7a165a0626520a076706350626052a0516531503153107163506253615061653161305310)) = box30233_14_gram37_run0 := by decide +kernel

private theorem box30233_14_gram37_run : box30233_14_gram33_right.bind (run row30233Orientation.signs 19 0x10a7a165a0626520a076706350626052a0516531503153107163506253615061653161305310) = box30233_14_gram37_run0 :=
  box30233_14_gram37_run0_eq

def box30233_14_gram37 : Tree 12 := .close 19 0x10a7a165a0626520a076706350626052a0516531503153107163506253615061653161305310
private theorem box30233_14_gram37_checked : box30233_14_gram37.checkToFrom row30233Orientation.signs (fun _ => false) box30233_14_gram33_right = true :=
  Tree.checkToFrom_close_eq box30233_14_gram37_run (by decide +kernel)

def box30233_14_gram33 : Tree 12 := .split 6 0x42303270a076706350616130 1 3 (69101518322334) box30233_14_gram34 box30233_14_gram37
private theorem box30233_14_gram33_checked : box30233_14_gram33.checkToFrom row30233Orientation.signs (fun _ => false) box30233_14_gram31_right = true :=
  Tree.checkToFrom_split_eq box30233_14_gram33_run box30233_14_gram33_left_eq box30233_14_gram33_right_eq box30233_14_gram34_checked box30233_14_gram37_checked

def box30233_14_gram31 : Tree 12 := .split 1 0x4031 0 6 (190297577323193) box30233_14_gram32 box30233_14_gram33
private theorem box30233_14_gram31_checked : box30233_14_gram31.checkToFrom row30233Orientation.signs (fun _ => false) box30233_14_gram21_right = true :=
  Tree.checkToFrom_split_eq box30233_14_gram31_run box30233_14_gram31_left_eq box30233_14_gram31_right_eq box30233_14_gram32_checked box30233_14_gram33_checked

def box30233_14_gram21 : Tree 12 := .split 0 0x0 1 3 (55660466301126) box30233_14_gram22 box30233_14_gram31
private theorem box30233_14_gram21_checked : box30233_14_gram21.checkToFrom row30233Orientation.signs (fun _ => false) box30233_14_gram15_right = true :=
  Tree.checkToFrom_split_eq box30233_14_gram21_run box30233_14_gram21_left_eq box30233_14_gram21_right_eq box30233_14_gram22_checked box30233_14_gram31_checked

def box30233_14_gram15 : Tree 12 := .split 0 0x0 0 6 (171265732903881) box30233_14_gram16 box30233_14_gram21
private theorem box30233_14_gram15_checked : box30233_14_gram15.checkToFrom row30233Orientation.signs (fun _ => false) box30233_14_gram14_left = true :=
  Tree.checkToFrom_split_eq box30233_14_gram15_run box30233_14_gram15_left_eq box30233_14_gram15_right_eq box30233_14_gram16_checked box30233_14_gram21_checked

private def box30233_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_14_gram14_right.bind (run row30233Orientation.signs 2 0x50212130))).map Grid.toRows)
private def box30233_14_gram38_run0 : Option (Grid 12) := box30233_14_gram38_run0Rows.map Grid.ofRows
private theorem box30233_14_gram38_run0_eq : (box30233_14_gram14_right.bind (run row30233Orientation.signs 2 0x50212130)) = box30233_14_gram38_run0 := by decide +kernel

private theorem box30233_14_gram38_run : box30233_14_gram14_right.bind (run row30233Orientation.signs 2 0x50212130) = box30233_14_gram38_run0 :=
  box30233_14_gram38_run0_eq

private def box30233_14_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_14_gram38_run0 0 0 0 6 (171265732903881) false).map Grid.toRows)
private def box30233_14_gram38_left : Option (Grid 12) := box30233_14_gram38_leftRows.map Grid.ofRows
private theorem box30233_14_gram38_left_eq : splitChild? row30233Orientation.signs box30233_14_gram38_run0 0 0 0 6 (171265732903881) false = box30233_14_gram38_left := by decide +kernel

private def box30233_14_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_14_gram38_run0 0 0 0 6 (171265732903881) true).map Grid.toRows)
private def box30233_14_gram38_right : Option (Grid 12) := box30233_14_gram38_rightRows.map Grid.ofRows
private theorem box30233_14_gram38_right_eq : splitChild? row30233Orientation.signs box30233_14_gram38_run0 0 0 0 6 (171265732903881) true = box30233_14_gram38_right := by decide +kernel

private def box30233_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_14_gram38_left.bind (run row30233Orientation.signs 10 0x10a5a062a05150212130a1523270213070633260))).map Grid.toRows)
private def box30233_14_gram39_run0 : Option (Grid 12) := box30233_14_gram39_run0Rows.map Grid.ofRows
private theorem box30233_14_gram39_run0_eq : (box30233_14_gram38_left.bind (run row30233Orientation.signs 10 0x10a5a062a05150212130a1523270213070633260)) = box30233_14_gram39_run0 := by decide +kernel

private theorem box30233_14_gram39_run : box30233_14_gram38_left.bind (run row30233Orientation.signs 10 0x10a5a062a05150212130a1523270213070633260) = box30233_14_gram39_run0 :=
  box30233_14_gram39_run0_eq

def box30233_14_gram39 : Tree 12 := .close 10 0x10a5a062a05150212130a1523270213070633260
private theorem box30233_14_gram39_checked : box30233_14_gram39.checkToFrom row30233Orientation.signs (fun _ => false) box30233_14_gram38_left = true :=
  Tree.checkToFrom_close_eq box30233_14_gram39_run (by decide +kernel)

private def box30233_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_14_gram38_right.bind (run row30233Orientation.signs 32 0xa162a152613221502130321032a7a165a273726361535062a3425361425154315021327021506520532061203120321054934293926370635062605253615021215042306520612053103210506260525021215065205062502121502130652050625021327021506520706350626520))).map Grid.toRows)
private def box30233_14_gram40_run0 : Option (Grid 12) := box30233_14_gram40_run0Rows.map Grid.ofRows
private theorem box30233_14_gram40_run0_eq : (box30233_14_gram38_right.bind (run row30233Orientation.signs 32 0xa162a152613221502130321032a7a165a273726361535062a3425361425154315021327021506520532061203120321054934293926370635062605253615021215042306520612053103210506260525021215065205062502121502130652050625021327021506520706350626520)) = box30233_14_gram40_run0 := by decide +kernel

private def box30233_14_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_14_gram40_run0.bind (run row30233Orientation.signs 24 0xa162a152613221502130321032a7a165a273726361535062a34253614251543150213270215065205320612031203210))).map Grid.toRows)
private def box30233_14_gram40_run32 : Option (Grid 12) := box30233_14_gram40_run32Rows.map Grid.ofRows
private theorem box30233_14_gram40_run32_eq : (box30233_14_gram40_run0.bind (run row30233Orientation.signs 24 0xa162a152613221502130321032a7a165a273726361535062a34253614251543150213270215065205320612031203210)) = box30233_14_gram40_run32 := by decide +kernel

private theorem box30233_14_gram40_run : box30233_14_gram38_right.bind (run row30233Orientation.signs 56 0xa162a152613221502130321032a7a165a273726361535062a3425361425154315021327021506520532061203120321054934293926370635062605253615021215042306520612053103210506260525021215065205062502121502130652050625021327021506520706350626520) = box30233_14_gram40_run32 :=
  run_from_eq row30233Orientation.signs 32 24 0xa162a152613221502130321032a7a165a273726361535062a3425361425154315021327021506520532061203120321054934293926370635062605253615021215042306520612053103210506260525021215065205062502121502130652050625021327021506520706350626520 box30233_14_gram40_run0_eq (box30233_14_gram40_run32_eq)

def box30233_14_gram40 : Tree 12 := .close 56 0xa162a152613221502130321032a7a165a273726361535062a3425361425154315021327021506520532061203120321054934293926370635062605253615021215042306520612053103210506260525021215065205062502121502130652050625021327021506520706350626520
private theorem box30233_14_gram40_checked : box30233_14_gram40.checkToFrom row30233Orientation.signs (fun _ => false) box30233_14_gram38_right = true :=
  Tree.checkToFrom_close_eq box30233_14_gram40_run (by decide +kernel)

def box30233_14_gram38 : Tree 12 := .split 2 0x50212130 0 6 (171265732903881) box30233_14_gram39 box30233_14_gram40
private theorem box30233_14_gram38_checked : box30233_14_gram38.checkToFrom row30233Orientation.signs (fun _ => false) box30233_14_gram14_right = true :=
  Tree.checkToFrom_split_eq box30233_14_gram38_run box30233_14_gram38_left_eq box30233_14_gram38_right_eq box30233_14_gram39_checked box30233_14_gram40_checked

def box30233_14_gram14 : Tree 12 := .split 2 0x32705062 1 3 (82542570343543) box30233_14_gram15 box30233_14_gram38
private theorem box30233_14_gram14_checked : box30233_14_gram14.checkToFrom row30233Orientation.signs (fun _ => false) box30233_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box30233_14_gram14_run box30233_14_gram14_left_eq box30233_14_gram14_right_eq box30233_14_gram15_checked box30233_14_gram38_checked

def box30233_14_gram0 : Tree 12 := .split 4 0xa386974360723140 0 6 (133202044065256) box30233_14_gram1 box30233_14_gram14
private theorem box30233_14_gram0_checked : box30233_14_gram0.checkToFrom row30233Orientation.signs (fun _ => false) box30233_14_start = true :=
  Tree.checkToFrom_split_eq box30233_14_gram0_run box30233_14_gram0_left_eq box30233_14_gram0_right_eq box30233_14_gram1_checked box30233_14_gram14_checked

def box30233_14 : CoherenceTree 12 := .box box30233_14_gram0

theorem box30233_14_checked : box30233_14.withAngles row30233Pattern row30233Orientation.signs row30233Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30233Pattern) (s := row30233Orientation.signs) (cuts := row30233Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box30233_14_gram0)
    box30233_14_start_eq box30233_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
