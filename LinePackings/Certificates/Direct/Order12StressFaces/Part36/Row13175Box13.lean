module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13175Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13175Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13175 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13175_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13175Pattern row13175Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box13175_13_start : Option (Grid 12) := box13175_13_startRows.map Grid.ofRows
private theorem box13175_13_start_eq : (some (angleStart row13175Pattern row13175Cuts (208590549928640, 208959985835573))) = box13175_13_start := by decide +kernel

private def box13175_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_13_start.bind (run row13175Orientation.signs 1 0x51a7))).map Grid.toRows)
private def box13175_13_gram0_run0 : Option (Grid 12) := box13175_13_gram0_run0Rows.map Grid.ofRows
private theorem box13175_13_gram0_run0_eq : (box13175_13_start.bind (run row13175Orientation.signs 1 0x51a7)) = box13175_13_gram0_run0 := by decide +kernel

private theorem box13175_13_gram0_run : box13175_13_start.bind (run row13175Orientation.signs 1 0x51a7) = box13175_13_gram0_run0 :=
  box13175_13_gram0_run0_eq

private def box13175_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_13_gram0_run0 0 0 4 7 (-120001298707856) false).map Grid.toRows)
private def box13175_13_gram0_left : Option (Grid 12) := box13175_13_gram0_leftRows.map Grid.ofRows
private theorem box13175_13_gram0_left_eq : splitChild? row13175Orientation.signs box13175_13_gram0_run0 0 0 4 7 (-120001298707856) false = box13175_13_gram0_left := by decide +kernel

private def box13175_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_13_gram0_run0 0 0 4 7 (-120001298707856) true).map Grid.toRows)
private def box13175_13_gram0_right : Option (Grid 12) := box13175_13_gram0_rightRows.map Grid.ofRows
private theorem box13175_13_gram0_right_eq : splitChild? row13175Orientation.signs box13175_13_gram0_run0 0 0 4 7 (-120001298707856) true = box13175_13_gram0_right := by decide +kernel

private def box13175_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_13_gram0_left.bind (run row13175Orientation.signs 5 0x75b474b554b774b554b7))).map Grid.toRows)
private def box13175_13_gram1_run0 : Option (Grid 12) := box13175_13_gram1_run0Rows.map Grid.ofRows
private theorem box13175_13_gram1_run0_eq : (box13175_13_gram0_left.bind (run row13175Orientation.signs 5 0x75b474b554b774b554b7)) = box13175_13_gram1_run0 := by decide +kernel

private theorem box13175_13_gram1_run : box13175_13_gram0_left.bind (run row13175Orientation.signs 5 0x75b474b554b774b554b7) = box13175_13_gram1_run0 :=
  box13175_13_gram1_run0_eq

def box13175_13_gram1 : Tree 12 := .close 5 0x75b474b554b774b554b7
private theorem box13175_13_gram1_checked : box13175_13_gram1.checkToFrom row13175Orientation.signs (fun _ => false) box13175_13_gram0_left = true :=
  Tree.checkToFrom_close_eq box13175_13_gram1_run (by decide +kernel)

private theorem box13175_13_gram2_run : box13175_13_gram0_right.bind (run row13175Orientation.signs 0 0x0) = box13175_13_gram0_right :=
  run_from_zero row13175Orientation.signs 0 box13175_13_gram0_right

private def box13175_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_13_gram0_right 0 0 3 4 (108664802733089) false).map Grid.toRows)
private def box13175_13_gram2_left : Option (Grid 12) := box13175_13_gram2_leftRows.map Grid.ofRows
private theorem box13175_13_gram2_left_eq : splitChild? row13175Orientation.signs box13175_13_gram0_right 0 0 3 4 (108664802733089) false = box13175_13_gram2_left := by decide +kernel

private def box13175_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_13_gram0_right 0 0 3 4 (108664802733089) true).map Grid.toRows)
private def box13175_13_gram2_right : Option (Grid 12) := box13175_13_gram2_rightRows.map Grid.ofRows
private theorem box13175_13_gram2_right_eq : splitChild? row13175Orientation.signs box13175_13_gram0_right 0 0 3 4 (108664802733089) true = box13175_13_gram2_right := by decide +kernel

private theorem box13175_13_gram3_run : box13175_13_gram2_left.bind (run row13175Orientation.signs 0 0x0) = box13175_13_gram2_left :=
  run_from_zero row13175Orientation.signs 0 box13175_13_gram2_left

private def box13175_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_13_gram2_left 0 0 3 4 (68173547417708) false).map Grid.toRows)
private def box13175_13_gram3_left : Option (Grid 12) := box13175_13_gram3_leftRows.map Grid.ofRows
private theorem box13175_13_gram3_left_eq : splitChild? row13175Orientation.signs box13175_13_gram2_left 0 0 3 4 (68173547417708) false = box13175_13_gram3_left := by decide +kernel

private def box13175_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_13_gram2_left 0 0 3 4 (68173547417708) true).map Grid.toRows)
private def box13175_13_gram3_right : Option (Grid 12) := box13175_13_gram3_rightRows.map Grid.ofRows
private theorem box13175_13_gram3_right_eq : splitChild? row13175Orientation.signs box13175_13_gram2_left 0 0 3 4 (68173547417708) true = box13175_13_gram3_right := by decide +kernel

private def box13175_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_13_gram3_left.bind (run row13175Orientation.signs 1 0x4031))).map Grid.toRows)
private def box13175_13_gram4_run0 : Option (Grid 12) := box13175_13_gram4_run0Rows.map Grid.ofRows
private theorem box13175_13_gram4_run0_eq : (box13175_13_gram3_left.bind (run row13175Orientation.signs 1 0x4031)) = box13175_13_gram4_run0 := by decide +kernel

private theorem box13175_13_gram4_run : box13175_13_gram3_left.bind (run row13175Orientation.signs 1 0x4031) = box13175_13_gram4_run0 :=
  box13175_13_gram4_run0_eq

private def box13175_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_13_gram4_run0 0 0 4 7 (-82945901244177) false).map Grid.toRows)
private def box13175_13_gram4_left : Option (Grid 12) := box13175_13_gram4_leftRows.map Grid.ofRows
private theorem box13175_13_gram4_left_eq : splitChild? row13175Orientation.signs box13175_13_gram4_run0 0 0 4 7 (-82945901244177) false = box13175_13_gram4_left := by decide +kernel

private def box13175_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_13_gram4_run0 0 0 4 7 (-82945901244177) true).map Grid.toRows)
private def box13175_13_gram4_right : Option (Grid 12) := box13175_13_gram4_rightRows.map Grid.ofRows
private theorem box13175_13_gram4_right_eq : splitChild? row13175Orientation.signs box13175_13_gram4_run0 0 0 4 7 (-82945901244177) true = box13175_13_gram4_right := by decide +kernel

private def box13175_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_13_gram4_left.bind (run row13175Orientation.signs 3 0xb054705454b7))).map Grid.toRows)
private def box13175_13_gram5_run0 : Option (Grid 12) := box13175_13_gram5_run0Rows.map Grid.ofRows
private theorem box13175_13_gram5_run0_eq : (box13175_13_gram4_left.bind (run row13175Orientation.signs 3 0xb054705454b7)) = box13175_13_gram5_run0 := by decide +kernel

private theorem box13175_13_gram5_run : box13175_13_gram4_left.bind (run row13175Orientation.signs 3 0xb054705454b7) = box13175_13_gram5_run0 :=
  box13175_13_gram5_run0_eq

private def box13175_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_13_gram5_run0 0 0 3 4 (47927919760018) false).map Grid.toRows)
private def box13175_13_gram5_left : Option (Grid 12) := box13175_13_gram5_leftRows.map Grid.ofRows
private theorem box13175_13_gram5_left_eq : splitChild? row13175Orientation.signs box13175_13_gram5_run0 0 0 3 4 (47927919760018) false = box13175_13_gram5_left := by decide +kernel

private def box13175_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_13_gram5_run0 0 0 3 4 (47927919760018) true).map Grid.toRows)
private def box13175_13_gram5_right : Option (Grid 12) := box13175_13_gram5_rightRows.map Grid.ofRows
private theorem box13175_13_gram5_right_eq : splitChild? row13175Orientation.signs box13175_13_gram5_run0 0 0 3 4 (47927919760018) true = box13175_13_gram5_right := by decide +kernel

private def box13175_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_13_gram5_left.bind (run row13175Orientation.signs 5 0x2130b183814390414031))).map Grid.toRows)
private def box13175_13_gram6_run0 : Option (Grid 12) := box13175_13_gram6_run0Rows.map Grid.ofRows
private theorem box13175_13_gram6_run0_eq : (box13175_13_gram5_left.bind (run row13175Orientation.signs 5 0x2130b183814390414031)) = box13175_13_gram6_run0 := by decide +kernel

private theorem box13175_13_gram6_run : box13175_13_gram5_left.bind (run row13175Orientation.signs 5 0x2130b183814390414031) = box13175_13_gram6_run0 :=
  box13175_13_gram6_run0_eq

private def box13175_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_13_gram6_run0 0 0 4 7 (-101473599976017) false).map Grid.toRows)
private def box13175_13_gram6_left : Option (Grid 12) := box13175_13_gram6_leftRows.map Grid.ofRows
private theorem box13175_13_gram6_left_eq : splitChild? row13175Orientation.signs box13175_13_gram6_run0 0 0 4 7 (-101473599976017) false = box13175_13_gram6_left := by decide +kernel

private def box13175_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_13_gram6_run0 0 0 4 7 (-101473599976017) true).map Grid.toRows)
private def box13175_13_gram6_right : Option (Grid 12) := box13175_13_gram6_rightRows.map Grid.ofRows
private theorem box13175_13_gram6_right_eq : splitChild? row13175Orientation.signs box13175_13_gram6_run0 0 0 4 7 (-101473599976017) true = box13175_13_gram6_right := by decide +kernel

private def box13175_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_13_gram6_left.bind (run row13175Orientation.signs 32 0x3210219792a6a97472543254429397439143a25142513270217093b8a5b7329792a674b5b875a1b451b4ba74a9745374b1838753b943974370439271a251217093b8a9b7a5b754b7b3a774b5a3b4a1b451b4ba7453745174b183b943974391438143704393b854b7b3a774b5a3b49754a354705484b3b943954393b8a5b754b7b3a7a3b4ba74b3745374))).map Grid.toRows)
private def box13175_13_gram7_run0 : Option (Grid 12) := box13175_13_gram7_run0Rows.map Grid.ofRows
private theorem box13175_13_gram7_run0_eq : (box13175_13_gram6_left.bind (run row13175Orientation.signs 32 0x3210219792a6a97472543254429397439143a25142513270217093b8a5b7329792a674b5b875a1b451b4ba74a9745374b1838753b943974370439271a251217093b8a9b7a5b754b7b3a774b5a3b4a1b451b4ba7453745174b183b943974391438143704393b854b7b3a774b5a3b49754a354705484b3b943954393b8a5b754b7b3a7a3b4ba74b3745374)) = box13175_13_gram7_run0 := by decide +kernel

private def box13175_13_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_13_gram7_run0.bind (run row13175Orientation.signs 32 0x3210219792a6a97472543254429397439143a25142513270217093b8a5b7329792a674b5b875a1b451b4ba74a9745374b1838753b943974370439271a251217093b8a9b7a5b754b7b3a7))).map Grid.toRows)
private def box13175_13_gram7_run32 : Option (Grid 12) := box13175_13_gram7_run32Rows.map Grid.ofRows
private theorem box13175_13_gram7_run32_eq : (box13175_13_gram7_run0.bind (run row13175Orientation.signs 32 0x3210219792a6a97472543254429397439143a25142513270217093b8a5b7329792a674b5b875a1b451b4ba74a9745374b1838753b943974370439271a251217093b8a9b7a5b754b7b3a7)) = box13175_13_gram7_run32 := by decide +kernel

private def box13175_13_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_13_gram7_run32.bind (run row13175Orientation.signs 5 0x3210219792a6a9747254))).map Grid.toRows)
private def box13175_13_gram7_run64 : Option (Grid 12) := box13175_13_gram7_run64Rows.map Grid.ofRows
private theorem box13175_13_gram7_run64_eq : (box13175_13_gram7_run32.bind (run row13175Orientation.signs 5 0x3210219792a6a9747254)) = box13175_13_gram7_run64 := by decide +kernel

private theorem box13175_13_gram7_run : box13175_13_gram6_left.bind (run row13175Orientation.signs 69 0x3210219792a6a97472543254429397439143a25142513270217093b8a5b7329792a674b5b875a1b451b4ba74a9745374b1838753b943974370439271a251217093b8a9b7a5b754b7b3a774b5a3b4a1b451b4ba7453745174b183b943974391438143704393b854b7b3a774b5a3b49754a354705484b3b943954393b8a5b754b7b3a7a3b4ba74b3745374) = box13175_13_gram7_run64 :=
  run_from_eq row13175Orientation.signs 32 37 0x3210219792a6a97472543254429397439143a25142513270217093b8a5b7329792a674b5b875a1b451b4ba74a9745374b1838753b943974370439271a251217093b8a9b7a5b754b7b3a774b5a3b4a1b451b4ba7453745174b183b943974391438143704393b854b7b3a774b5a3b49754a354705484b3b943954393b8a5b754b7b3a7a3b4ba74b3745374 box13175_13_gram7_run0_eq (run_from_eq row13175Orientation.signs 32 5 0x3210219792a6a97472543254429397439143a25142513270217093b8a5b7329792a674b5b875a1b451b4ba74a9745374b1838753b943974370439271a251217093b8a9b7a5b754b7b3a7 box13175_13_gram7_run32_eq (box13175_13_gram7_run64_eq))

def box13175_13_gram7 : Tree 12 := .close 69 0x3210219792a6a97472543254429397439143a25142513270217093b8a5b7329792a674b5b875a1b451b4ba74a9745374b1838753b943974370439271a251217093b8a9b7a5b754b7b3a774b5a3b4a1b451b4ba7453745174b183b943974391438143704393b854b7b3a774b5a3b49754a354705484b3b943954393b8a5b754b7b3a7a3b4ba74b3745374
private theorem box13175_13_gram7_checked : box13175_13_gram7.checkToFrom row13175Orientation.signs (fun _ => false) box13175_13_gram6_left = true :=
  Tree.checkToFrom_close_eq box13175_13_gram7_run (by decide +kernel)

private def box13175_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_13_gram6_right.bind (run row13175Orientation.signs 29 0xa8738753a25193b8b3a7a354a154b943514393b853b8b3a7a2769785b875a3548753b9435174217093b8a5b754b751b4ba74b3745374b1747043))).map Grid.toRows)
private def box13175_13_gram8_run0 : Option (Grid 12) := box13175_13_gram8_run0Rows.map Grid.ofRows
private theorem box13175_13_gram8_run0_eq : (box13175_13_gram6_right.bind (run row13175Orientation.signs 29 0xa8738753a25193b8b3a7a354a154b943514393b853b8b3a7a2769785b875a3548753b9435174217093b8a5b754b751b4ba74b3745374b1747043)) = box13175_13_gram8_run0 := by decide +kernel

private theorem box13175_13_gram8_run : box13175_13_gram6_right.bind (run row13175Orientation.signs 29 0xa8738753a25193b8b3a7a354a154b943514393b853b8b3a7a2769785b875a3548753b9435174217093b8a5b754b751b4ba74b3745374b1747043) = box13175_13_gram8_run0 :=
  box13175_13_gram8_run0_eq

private def box13175_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_13_gram8_run0 0 0 3 4 (37805105931173) false).map Grid.toRows)
private def box13175_13_gram8_left : Option (Grid 12) := box13175_13_gram8_leftRows.map Grid.ofRows
private theorem box13175_13_gram8_left_eq : splitChild? row13175Orientation.signs box13175_13_gram8_run0 0 0 3 4 (37805105931173) false = box13175_13_gram8_left := by decide +kernel

private def box13175_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_13_gram8_run0 0 0 3 4 (37805105931173) true).map Grid.toRows)
private def box13175_13_gram8_right : Option (Grid 12) := box13175_13_gram8_rightRows.map Grid.ofRows
private theorem box13175_13_gram8_right_eq : splitChild? row13175Orientation.signs box13175_13_gram8_run0 0 0 3 4 (37805105931173) true = box13175_13_gram8_right := by decide +kernel

private def box13175_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_13_gram8_left.bind (run row13175Orientation.signs 25 0x312032b9219792a6a985b254a8738753974395439143a2514251217093b897855374a354a154b94395437143514370434031))).map Grid.toRows)
private def box13175_13_gram9_run0 : Option (Grid 12) := box13175_13_gram9_run0Rows.map Grid.ofRows
private theorem box13175_13_gram9_run0_eq : (box13175_13_gram8_left.bind (run row13175Orientation.signs 25 0x312032b9219792a6a985b254a8738753974395439143a2514251217093b897855374a354a154b94395437143514370434031)) = box13175_13_gram9_run0 := by decide +kernel

private theorem box13175_13_gram9_run : box13175_13_gram8_left.bind (run row13175Orientation.signs 25 0x312032b9219792a6a985b254a8738753974395439143a2514251217093b897855374a354a154b94395437143514370434031) = box13175_13_gram9_run0 :=
  box13175_13_gram9_run0_eq

def box13175_13_gram9 : Tree 12 := .close 25 0x312032b9219792a6a985b254a8738753974395439143a2514251217093b897855374a354a154b94395437143514370434031
private theorem box13175_13_gram9_checked : box13175_13_gram9.checkToFrom row13175Orientation.signs (fun _ => false) box13175_13_gram8_left = true :=
  Tree.checkToFrom_close_eq box13175_13_gram9_run (by decide +kernel)

private def box13175_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_13_gram8_right.bind (run row13175Orientation.signs 28 0xa296a985a89484b3a87384539543a962a2519270217093b8a9b7b3a792a6a98597855374a354a154b9439743954371435143904370434031))).map Grid.toRows)
private def box13175_13_gram10_run0 : Option (Grid 12) := box13175_13_gram10_run0Rows.map Grid.ofRows
private theorem box13175_13_gram10_run0_eq : (box13175_13_gram8_right.bind (run row13175Orientation.signs 28 0xa296a985a89484b3a87384539543a962a2519270217093b8a9b7b3a792a6a98597855374a354a154b9439743954371435143904370434031)) = box13175_13_gram10_run0 := by decide +kernel

private theorem box13175_13_gram10_run : box13175_13_gram8_right.bind (run row13175Orientation.signs 28 0xa296a985a89484b3a87384539543a962a2519270217093b8a9b7b3a792a6a98597855374a354a154b9439743954371435143904370434031) = box13175_13_gram10_run0 :=
  box13175_13_gram10_run0_eq

def box13175_13_gram10 : Tree 12 := .close 28 0xa296a985a89484b3a87384539543a962a2519270217093b8a9b7b3a792a6a98597855374a354a154b9439743954371435143904370434031
private theorem box13175_13_gram10_checked : box13175_13_gram10.checkToFrom row13175Orientation.signs (fun _ => false) box13175_13_gram8_right = true :=
  Tree.checkToFrom_close_eq box13175_13_gram10_run (by decide +kernel)

def box13175_13_gram8 : Tree 12 := .split 29 0xa8738753a25193b8b3a7a354a154b943514393b853b8b3a7a2769785b875a3548753b9435174217093b8a5b754b751b4ba74b3745374b1747043 3 4 (37805105931173) box13175_13_gram9 box13175_13_gram10
private theorem box13175_13_gram8_checked : box13175_13_gram8.checkToFrom row13175Orientation.signs (fun _ => false) box13175_13_gram6_right = true :=
  Tree.checkToFrom_split_eq box13175_13_gram8_run box13175_13_gram8_left_eq box13175_13_gram8_right_eq box13175_13_gram9_checked box13175_13_gram10_checked

def box13175_13_gram6 : Tree 12 := .split 5 0x2130b183814390414031 4 7 (-101473599976017) box13175_13_gram7 box13175_13_gram8
private theorem box13175_13_gram6_checked : box13175_13_gram6.checkToFrom row13175Orientation.signs (fun _ => false) box13175_13_gram5_left = true :=
  Tree.checkToFrom_split_eq box13175_13_gram6_run box13175_13_gram6_left_eq box13175_13_gram6_right_eq box13175_13_gram7_checked box13175_13_gram8_checked

private def box13175_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_13_gram5_right.bind (run row13175Orientation.signs 14 0xa94051404210a0549043213093b83270934090b8b043a04190414031))).map Grid.toRows)
private def box13175_13_gram11_run0 : Option (Grid 12) := box13175_13_gram11_run0Rows.map Grid.ofRows
private theorem box13175_13_gram11_run0_eq : (box13175_13_gram5_right.bind (run row13175Orientation.signs 14 0xa94051404210a0549043213093b83270934090b8b043a04190414031)) = box13175_13_gram11_run0 := by decide +kernel

private theorem box13175_13_gram11_run : box13175_13_gram5_right.bind (run row13175Orientation.signs 14 0xa94051404210a0549043213093b83270934090b8b043a04190414031) = box13175_13_gram11_run0 :=
  box13175_13_gram11_run0_eq

private def box13175_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_13_gram11_run0 0 0 4 7 (-101473599976017) false).map Grid.toRows)
private def box13175_13_gram11_left : Option (Grid 12) := box13175_13_gram11_leftRows.map Grid.ofRows
private theorem box13175_13_gram11_left_eq : splitChild? row13175Orientation.signs box13175_13_gram11_run0 0 0 4 7 (-101473599976017) false = box13175_13_gram11_left := by decide +kernel

private def box13175_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_13_gram11_run0 0 0 4 7 (-101473599976017) true).map Grid.toRows)
private def box13175_13_gram11_right : Option (Grid 12) := box13175_13_gram11_rightRows.map Grid.ofRows
private theorem box13175_13_gram11_right_eq : splitChild? row13175Orientation.signs box13175_13_gram11_run0 0 0 4 7 (-101473599976017) true = box13175_13_gram11_right := by decide +kernel

private def box13175_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_13_gram11_left.bind (run row13175Orientation.signs 32 0xa0525042a251427021303210a5b754b742a7a29674b521a5ba74a9745174a154a054974392435143704350434270213093b8a5b754b7b3a792a6a29674b5b9a4ba74a974a374537451749743704392713240421093b854b7b3a774b5b9a497a4ba749143213093b8a9b754b774b5a3b4b9a43240a9b754b797a4ba74b37497434271))).map Grid.toRows)
private def box13175_13_gram12_run0 : Option (Grid 12) := box13175_13_gram12_run0Rows.map Grid.ofRows
private theorem box13175_13_gram12_run0_eq : (box13175_13_gram11_left.bind (run row13175Orientation.signs 32 0xa0525042a251427021303210a5b754b742a7a29674b521a5ba74a9745174a154a054974392435143704350434270213093b8a5b754b7b3a792a6a29674b5b9a4ba74a974a374537451749743704392713240421093b854b7b3a774b5b9a497a4ba749143213093b8a9b754b774b5a3b4b9a43240a9b754b797a4ba74b37497434271)) = box13175_13_gram12_run0 := by decide +kernel

private def box13175_13_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_13_gram12_run0.bind (run row13175Orientation.signs 32 0xa0525042a251427021303210a5b754b742a7a29674b521a5ba74a9745174a154a054974392435143704350434270213093b8a5b754b7b3a792a6a29674b5b9a4ba74))).map Grid.toRows)
private def box13175_13_gram12_run32 : Option (Grid 12) := box13175_13_gram12_run32Rows.map Grid.ofRows
private theorem box13175_13_gram12_run32_eq : (box13175_13_gram12_run0.bind (run row13175Orientation.signs 32 0xa0525042a251427021303210a5b754b742a7a29674b521a5ba74a9745174a154a054974392435143704350434270213093b8a5b754b7b3a792a6a29674b5b9a4ba74)) = box13175_13_gram12_run32 := by decide +kernel

private def box13175_13_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_13_gram12_run32.bind (run row13175Orientation.signs 1 0xa052))).map Grid.toRows)
private def box13175_13_gram12_run64 : Option (Grid 12) := box13175_13_gram12_run64Rows.map Grid.ofRows
private theorem box13175_13_gram12_run64_eq : (box13175_13_gram12_run32.bind (run row13175Orientation.signs 1 0xa052)) = box13175_13_gram12_run64 := by decide +kernel

private theorem box13175_13_gram12_run : box13175_13_gram11_left.bind (run row13175Orientation.signs 65 0xa0525042a251427021303210a5b754b742a7a29674b521a5ba74a9745174a154a054974392435143704350434270213093b8a5b754b7b3a792a6a29674b5b9a4ba74a974a374537451749743704392713240421093b854b7b3a774b5b9a497a4ba749143213093b8a9b754b774b5a3b4b9a43240a9b754b797a4ba74b37497434271) = box13175_13_gram12_run64 :=
  run_from_eq row13175Orientation.signs 32 33 0xa0525042a251427021303210a5b754b742a7a29674b521a5ba74a9745174a154a054974392435143704350434270213093b8a5b754b7b3a792a6a29674b5b9a4ba74a974a374537451749743704392713240421093b854b7b3a774b5b9a497a4ba749143213093b8a9b754b774b5a3b4b9a43240a9b754b797a4ba74b37497434271 box13175_13_gram12_run0_eq (run_from_eq row13175Orientation.signs 32 1 0xa0525042a251427021303210a5b754b742a7a29674b521a5ba74a9745174a154a054974392435143704350434270213093b8a5b754b7b3a792a6a29674b5b9a4ba74 box13175_13_gram12_run32_eq (box13175_13_gram12_run64_eq))

def box13175_13_gram12 : Tree 12 := .close 65 0xa0525042a251427021303210a5b754b742a7a29674b521a5ba74a9745174a154a054974392435143704350434270213093b8a5b754b7b3a792a6a29674b5b9a4ba74a974a374537451749743704392713240421093b854b7b3a774b5b9a497a4ba749143213093b8a9b754b774b5a3b4b9a43240a9b754b797a4ba74b37497434271
private theorem box13175_13_gram12_checked : box13175_13_gram12.checkToFrom row13175Orientation.signs (fun _ => false) box13175_13_gram11_left = true :=
  Tree.checkToFrom_close_eq box13175_13_gram12_run (by decide +kernel)

private def box13175_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_13_gram11_right.bind (run row13175Orientation.signs 13 0x93b8a154b943514353b8b3a75174a354a5b754b797a4ba745374))).map Grid.toRows)
private def box13175_13_gram13_run0 : Option (Grid 12) := box13175_13_gram13_run0Rows.map Grid.ofRows
private theorem box13175_13_gram13_run0_eq : (box13175_13_gram11_right.bind (run row13175Orientation.signs 13 0x93b8a154b943514353b8b3a75174a354a5b754b797a4ba745374)) = box13175_13_gram13_run0 := by decide +kernel

private theorem box13175_13_gram13_run : box13175_13_gram11_right.bind (run row13175Orientation.signs 13 0x93b8a154b943514353b8b3a75174a354a5b754b797a4ba745374) = box13175_13_gram13_run0 :=
  box13175_13_gram13_run0_eq

private def box13175_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_13_gram13_run0 0 0 3 4 (58050733588863) false).map Grid.toRows)
private def box13175_13_gram13_left : Option (Grid 12) := box13175_13_gram13_leftRows.map Grid.ofRows
private theorem box13175_13_gram13_left_eq : splitChild? row13175Orientation.signs box13175_13_gram13_run0 0 0 3 4 (58050733588863) false = box13175_13_gram13_left := by decide +kernel

private def box13175_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_13_gram13_run0 0 0 3 4 (58050733588863) true).map Grid.toRows)
private def box13175_13_gram13_right : Option (Grid 12) := box13175_13_gram13_rightRows.map Grid.ofRows
private theorem box13175_13_gram13_right_eq : splitChild? row13175Orientation.signs box13175_13_gram13_run0 0 0 3 4 (58050733588863) true = box13175_13_gram13_right := by decide +kernel

private def box13175_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_13_gram13_left.bind (run row13175Orientation.signs 29 0x321032b993b8b3a7219792a6b875a354b2548753b94397439143a25142702170a94093b8b3a7a3745374a354a054b94351439043704350434031))).map Grid.toRows)
private def box13175_13_gram14_run0 : Option (Grid 12) := box13175_13_gram14_run0Rows.map Grid.ofRows
private theorem box13175_13_gram14_run0_eq : (box13175_13_gram13_left.bind (run row13175Orientation.signs 29 0x321032b993b8b3a7219792a6b875a354b2548753b94397439143a25142702170a94093b8b3a7a3745374a354a054b94351439043704350434031)) = box13175_13_gram14_run0 := by decide +kernel

private theorem box13175_13_gram14_run : box13175_13_gram13_left.bind (run row13175Orientation.signs 29 0x321032b993b8b3a7219792a6b875a354b2548753b94397439143a25142702170a94093b8b3a7a3745374a354a054b94351439043704350434031) = box13175_13_gram14_run0 :=
  box13175_13_gram14_run0_eq

def box13175_13_gram14 : Tree 12 := .close 29 0x321032b993b8b3a7219792a6b875a354b2548753b94397439143a25142702170a94093b8b3a7a3745374a354a054b94351439043704350434031
private theorem box13175_13_gram14_checked : box13175_13_gram14.checkToFrom row13175Orientation.signs (fun _ => false) box13175_13_gram13_left = true :=
  Tree.checkToFrom_close_eq box13175_13_gram14_run (by decide +kernel)

private def box13175_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_13_gram13_right.bind (run row13175Orientation.signs 25 0xa521213051203210219792a6a296974391435043a9719271a251217093b8b3a75374a354b943974391437143514370434031))).map Grid.toRows)
private def box13175_13_gram15_run0 : Option (Grid 12) := box13175_13_gram15_run0Rows.map Grid.ofRows
private theorem box13175_13_gram15_run0_eq : (box13175_13_gram13_right.bind (run row13175Orientation.signs 25 0xa521213051203210219792a6a296974391435043a9719271a251217093b8b3a75374a354b943974391437143514370434031)) = box13175_13_gram15_run0 := by decide +kernel

private theorem box13175_13_gram15_run : box13175_13_gram13_right.bind (run row13175Orientation.signs 25 0xa521213051203210219792a6a296974391435043a9719271a251217093b8b3a75374a354b943974391437143514370434031) = box13175_13_gram15_run0 :=
  box13175_13_gram15_run0_eq

def box13175_13_gram15 : Tree 12 := .close 25 0xa521213051203210219792a6a296974391435043a9719271a251217093b8b3a75374a354b943974391437143514370434031
private theorem box13175_13_gram15_checked : box13175_13_gram15.checkToFrom row13175Orientation.signs (fun _ => false) box13175_13_gram13_right = true :=
  Tree.checkToFrom_close_eq box13175_13_gram15_run (by decide +kernel)

def box13175_13_gram13 : Tree 12 := .split 13 0x93b8a154b943514353b8b3a75174a354a5b754b797a4ba745374 3 4 (58050733588863) box13175_13_gram14 box13175_13_gram15
private theorem box13175_13_gram13_checked : box13175_13_gram13.checkToFrom row13175Orientation.signs (fun _ => false) box13175_13_gram11_right = true :=
  Tree.checkToFrom_split_eq box13175_13_gram13_run box13175_13_gram13_left_eq box13175_13_gram13_right_eq box13175_13_gram14_checked box13175_13_gram15_checked

def box13175_13_gram11 : Tree 12 := .split 14 0xa94051404210a0549043213093b83270934090b8b043a04190414031 4 7 (-101473599976017) box13175_13_gram12 box13175_13_gram13
private theorem box13175_13_gram11_checked : box13175_13_gram11.checkToFrom row13175Orientation.signs (fun _ => false) box13175_13_gram5_right = true :=
  Tree.checkToFrom_split_eq box13175_13_gram11_run box13175_13_gram11_left_eq box13175_13_gram11_right_eq box13175_13_gram12_checked box13175_13_gram13_checked

def box13175_13_gram5 : Tree 12 := .split 3 0xb054705454b7 3 4 (47927919760018) box13175_13_gram6 box13175_13_gram11
private theorem box13175_13_gram5_checked : box13175_13_gram5.checkToFrom row13175Orientation.signs (fun _ => false) box13175_13_gram4_left = true :=
  Tree.checkToFrom_split_eq box13175_13_gram5_run box13175_13_gram5_left_eq box13175_13_gram5_right_eq box13175_13_gram6_checked box13175_13_gram11_checked

private def box13175_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_13_gram4_right.bind (run row13175Orientation.signs 32 0x9785a8755043a251217095b893b853b8a5b7b3a792a6a985b875a875ba7453745174a3548753954370434071a251217053b874a5b87570434071a154a87387537043213053b8a5b7ba7453745174a354705490835173504393b874a5b3855374a5b754a7ba74))).map Grid.toRows)
private def box13175_13_gram16_run0 : Option (Grid 12) := box13175_13_gram16_run0Rows.map Grid.ofRows
private theorem box13175_13_gram16_run0_eq : (box13175_13_gram4_right.bind (run row13175Orientation.signs 32 0x9785a8755043a251217095b893b853b8a5b7b3a792a6a985b875a875ba7453745174a3548753954370434071a251217053b874a5b87570434071a154a87387537043213053b8a5b7ba7453745174a354705490835173504393b874a5b3855374a5b754a7ba74)) = box13175_13_gram16_run0 := by decide +kernel

private def box13175_13_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_13_gram16_run0.bind (run row13175Orientation.signs 19 0x9785a8755043a251217095b893b853b8a5b7b3a792a6a985b875a875ba7453745174a3548753))).map Grid.toRows)
private def box13175_13_gram16_run32 : Option (Grid 12) := box13175_13_gram16_run32Rows.map Grid.ofRows
private theorem box13175_13_gram16_run32_eq : (box13175_13_gram16_run0.bind (run row13175Orientation.signs 19 0x9785a8755043a251217095b893b853b8a5b7b3a792a6a985b875a875ba7453745174a3548753)) = box13175_13_gram16_run32 := by decide +kernel

private theorem box13175_13_gram16_run : box13175_13_gram4_right.bind (run row13175Orientation.signs 51 0x9785a8755043a251217095b893b853b8a5b7b3a792a6a985b875a875ba7453745174a3548753954370434071a251217053b874a5b87570434071a154a87387537043213053b8a5b7ba7453745174a354705490835173504393b874a5b3855374a5b754a7ba74) = box13175_13_gram16_run32 :=
  run_from_eq row13175Orientation.signs 32 19 0x9785a8755043a251217095b893b853b8a5b7b3a792a6a985b875a875ba7453745174a3548753954370434071a251217053b874a5b87570434071a154a87387537043213053b8a5b7ba7453745174a354705490835173504393b874a5b3855374a5b754a7ba74 box13175_13_gram16_run0_eq (box13175_13_gram16_run32_eq)

private def box13175_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_13_gram16_run32 0 0 3 4 (47927919760018) false).map Grid.toRows)
private def box13175_13_gram16_left : Option (Grid 12) := box13175_13_gram16_leftRows.map Grid.ofRows
private theorem box13175_13_gram16_left_eq : splitChild? row13175Orientation.signs box13175_13_gram16_run32 0 0 3 4 (47927919760018) false = box13175_13_gram16_left := by decide +kernel

private def box13175_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_13_gram16_run32 0 0 3 4 (47927919760018) true).map Grid.toRows)
private def box13175_13_gram16_right : Option (Grid 12) := box13175_13_gram16_rightRows.map Grid.ofRows
private theorem box13175_13_gram16_right_eq : splitChild? row13175Orientation.signs box13175_13_gram16_run32 0 0 3 4 (47927919760018) true = box13175_13_gram16_right := by decide +kernel

private def box13175_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_13_gram16_left.bind (run row13175Orientation.signs 23 0x9084805454b3409384738453504390524031927093b843b792a6a985b3855374b943974395439043704350434031))).map Grid.toRows)
private def box13175_13_gram17_run0 : Option (Grid 12) := box13175_13_gram17_run0Rows.map Grid.ofRows
private theorem box13175_13_gram17_run0_eq : (box13175_13_gram16_left.bind (run row13175Orientation.signs 23 0x9084805454b3409384738453504390524031927093b843b792a6a985b3855374b943974395439043704350434031)) = box13175_13_gram17_run0 := by decide +kernel

private theorem box13175_13_gram17_run : box13175_13_gram16_left.bind (run row13175Orientation.signs 23 0x9084805454b3409384738453504390524031927093b843b792a6a985b3855374b943974395439043704350434031) = box13175_13_gram17_run0 :=
  box13175_13_gram17_run0_eq

def box13175_13_gram17 : Tree 12 := .close 23 0x9084805454b3409384738453504390524031927093b843b792a6a985b3855374b943974395439043704350434031
private theorem box13175_13_gram17_checked : box13175_13_gram17.checkToFrom row13175Orientation.signs (fun _ => false) box13175_13_gram16_left = true :=
  Tree.checkToFrom_close_eq box13175_13_gram17_run (by decide +kernel)

private def box13175_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_13_gram16_right.bind (run row13175Orientation.signs 12 0x90529270974092a6a9859785954390437043504390524031))).map Grid.toRows)
private def box13175_13_gram18_run0 : Option (Grid 12) := box13175_13_gram18_run0Rows.map Grid.ofRows
private theorem box13175_13_gram18_run0_eq : (box13175_13_gram16_right.bind (run row13175Orientation.signs 12 0x90529270974092a6a9859785954390437043504390524031)) = box13175_13_gram18_run0 := by decide +kernel

private theorem box13175_13_gram18_run : box13175_13_gram16_right.bind (run row13175Orientation.signs 12 0x90529270974092a6a9859785954390437043504390524031) = box13175_13_gram18_run0 :=
  box13175_13_gram18_run0_eq

def box13175_13_gram18 : Tree 12 := .close 12 0x90529270974092a6a9859785954390437043504390524031
private theorem box13175_13_gram18_checked : box13175_13_gram18.checkToFrom row13175Orientation.signs (fun _ => false) box13175_13_gram16_right = true :=
  Tree.checkToFrom_close_eq box13175_13_gram18_run (by decide +kernel)

def box13175_13_gram16 : Tree 12 := .split 51 0x9785a8755043a251217095b893b853b8a5b7b3a792a6a985b875a875ba7453745174a3548753954370434071a251217053b874a5b87570434071a154a87387537043213053b8a5b7ba7453745174a354705490835173504393b874a5b3855374a5b754a7ba74 3 4 (47927919760018) box13175_13_gram17 box13175_13_gram18
private theorem box13175_13_gram16_checked : box13175_13_gram16.checkToFrom row13175Orientation.signs (fun _ => false) box13175_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box13175_13_gram16_run box13175_13_gram16_left_eq box13175_13_gram16_right_eq box13175_13_gram17_checked box13175_13_gram18_checked

def box13175_13_gram4 : Tree 12 := .split 1 0x4031 4 7 (-82945901244177) box13175_13_gram5 box13175_13_gram16
private theorem box13175_13_gram4_checked : box13175_13_gram4.checkToFrom row13175Orientation.signs (fun _ => false) box13175_13_gram3_left = true :=
  Tree.checkToFrom_split_eq box13175_13_gram4_run box13175_13_gram4_left_eq box13175_13_gram4_right_eq box13175_13_gram5_checked box13175_13_gram16_checked

private def box13175_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_13_gram3_right.bind (run row13175Orientation.signs 4 0x4210213032704031))).map Grid.toRows)
private def box13175_13_gram19_run0 : Option (Grid 12) := box13175_13_gram19_run0Rows.map Grid.ofRows
private theorem box13175_13_gram19_run0_eq : (box13175_13_gram3_right.bind (run row13175Orientation.signs 4 0x4210213032704031)) = box13175_13_gram19_run0 := by decide +kernel

private theorem box13175_13_gram19_run : box13175_13_gram3_right.bind (run row13175Orientation.signs 4 0x4210213032704031) = box13175_13_gram19_run0 :=
  box13175_13_gram19_run0_eq

private def box13175_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_13_gram19_run0 0 0 4 7 (-82945901244177) false).map Grid.toRows)
private def box13175_13_gram19_left : Option (Grid 12) := box13175_13_gram19_leftRows.map Grid.ofRows
private theorem box13175_13_gram19_left_eq : splitChild? row13175Orientation.signs box13175_13_gram19_run0 0 0 4 7 (-82945901244177) false = box13175_13_gram19_left := by decide +kernel

private def box13175_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_13_gram19_run0 0 0 4 7 (-82945901244177) true).map Grid.toRows)
private def box13175_13_gram19_right : Option (Grid 12) := box13175_13_gram19_rightRows.map Grid.ofRows
private theorem box13175_13_gram19_right_eq : splitChild? row13175Orientation.signs box13175_13_gram19_run0 0 0 4 7 (-82945901244177) true = box13175_13_gram19_right := by decide +kernel

private def box13175_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_13_gram19_left.bind (run row13175Orientation.signs 3 0xb05454b74273))).map Grid.toRows)
private def box13175_13_gram20_run0 : Option (Grid 12) := box13175_13_gram20_run0Rows.map Grid.ofRows
private theorem box13175_13_gram20_run0_eq : (box13175_13_gram19_left.bind (run row13175Orientation.signs 3 0xb05454b74273)) = box13175_13_gram20_run0 := by decide +kernel

private theorem box13175_13_gram20_run : box13175_13_gram19_left.bind (run row13175Orientation.signs 3 0xb05454b74273) = box13175_13_gram20_run0 :=
  box13175_13_gram20_run0_eq

private def box13175_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_13_gram20_run0 0 0 3 4 (88419175075398) false).map Grid.toRows)
private def box13175_13_gram20_left : Option (Grid 12) := box13175_13_gram20_leftRows.map Grid.ofRows
private theorem box13175_13_gram20_left_eq : splitChild? row13175Orientation.signs box13175_13_gram20_run0 0 0 3 4 (88419175075398) false = box13175_13_gram20_left := by decide +kernel

private def box13175_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_13_gram20_run0 0 0 3 4 (88419175075398) true).map Grid.toRows)
private def box13175_13_gram20_right : Option (Grid 12) := box13175_13_gram20_rightRows.map Grid.ofRows
private theorem box13175_13_gram20_right_eq : splitChild? row13175Orientation.signs box13175_13_gram20_run0 0 0 3 4 (88419175075398) true = box13175_13_gram20_right := by decide +kernel

private def box13175_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_13_gram20_left.bind (run row13175Orientation.signs 19 0x2130a9403240421090435140213093b8a054934053403240421090b8a0b4b043504390414031))).map Grid.toRows)
private def box13175_13_gram21_run0 : Option (Grid 12) := box13175_13_gram21_run0Rows.map Grid.ofRows
private theorem box13175_13_gram21_run0_eq : (box13175_13_gram20_left.bind (run row13175Orientation.signs 19 0x2130a9403240421090435140213093b8a054934053403240421090b8a0b4b043504390414031)) = box13175_13_gram21_run0 := by decide +kernel

private theorem box13175_13_gram21_run : box13175_13_gram20_left.bind (run row13175Orientation.signs 19 0x2130a9403240421090435140213093b8a054934053403240421090b8a0b4b043504390414031) = box13175_13_gram21_run0 :=
  box13175_13_gram21_run0_eq

private def box13175_13_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_13_gram21_run0 0 0 4 7 (-101473599976017) false).map Grid.toRows)
private def box13175_13_gram21_left : Option (Grid 12) := box13175_13_gram21_leftRows.map Grid.ofRows
private theorem box13175_13_gram21_left_eq : splitChild? row13175Orientation.signs box13175_13_gram21_run0 0 0 4 7 (-101473599976017) false = box13175_13_gram21_left := by decide +kernel

private def box13175_13_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_13_gram21_run0 0 0 4 7 (-101473599976017) true).map Grid.toRows)
private def box13175_13_gram21_right : Option (Grid 12) := box13175_13_gram21_rightRows.map Grid.ofRows
private theorem box13175_13_gram21_right_eq : splitChild? row13175Orientation.signs box13175_13_gram21_run0 0 0 4 7 (-101473599976017) true = box13175_13_gram21_right := by decide +kernel

private def box13175_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_13_gram21_left.bind (run row13175Orientation.signs 22 0x4320429792a674b597a4a974a254974342313240213093b8a9b7a5b754b7b9a497a4ba744273974332404210))).map Grid.toRows)
private def box13175_13_gram22_run0 : Option (Grid 12) := box13175_13_gram22_run0Rows.map Grid.ofRows
private theorem box13175_13_gram22_run0_eq : (box13175_13_gram21_left.bind (run row13175Orientation.signs 22 0x4320429792a674b597a4a974a254974342313240213093b8a9b7a5b754b7b9a497a4ba744273974332404210)) = box13175_13_gram22_run0 := by decide +kernel

private theorem box13175_13_gram22_run : box13175_13_gram21_left.bind (run row13175Orientation.signs 22 0x4320429792a674b597a4a974a254974342313240213093b8a9b7a5b754b7b9a497a4ba744273974332404210) = box13175_13_gram22_run0 :=
  box13175_13_gram22_run0_eq

def box13175_13_gram22 : Tree 12 := .close 22 0x4320429792a674b597a4a974a254974342313240213093b8a9b7a5b754b7b9a497a4ba744273974332404210
private theorem box13175_13_gram22_checked : box13175_13_gram22.checkToFrom row13175Orientation.signs (fun _ => false) box13175_13_gram21_left = true :=
  Tree.checkToFrom_close_eq box13175_13_gram22_run (by decide +kernel)

private def box13175_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_13_gram21_right.bind (run row13175Orientation.signs 32 0xa940213093b8b3a797a4a3949043a9403240421093b8b3a7a3949043a940213093b8b3a7a394a05490435043a9403240421093b8b3a7a3745374a3542130a5b754b7a0b4ba74537432404210))).map Grid.toRows)
private def box13175_13_gram23_run0 : Option (Grid 12) := box13175_13_gram23_run0Rows.map Grid.ofRows
private theorem box13175_13_gram23_run0_eq : (box13175_13_gram21_right.bind (run row13175Orientation.signs 32 0xa940213093b8b3a797a4a3949043a9403240421093b8b3a7a3949043a940213093b8b3a7a394a05490435043a9403240421093b8b3a7a3745374a3542130a5b754b7a0b4ba74537432404210)) = box13175_13_gram23_run0 := by decide +kernel

private def box13175_13_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_13_gram23_run0.bind (run row13175Orientation.signs 6 0xa940213093b8b3a797a4a394))).map Grid.toRows)
private def box13175_13_gram23_run32 : Option (Grid 12) := box13175_13_gram23_run32Rows.map Grid.ofRows
private theorem box13175_13_gram23_run32_eq : (box13175_13_gram23_run0.bind (run row13175Orientation.signs 6 0xa940213093b8b3a797a4a394)) = box13175_13_gram23_run32 := by decide +kernel

private theorem box13175_13_gram23_run : box13175_13_gram21_right.bind (run row13175Orientation.signs 38 0xa940213093b8b3a797a4a3949043a9403240421093b8b3a7a3949043a940213093b8b3a7a394a05490435043a9403240421093b8b3a7a3745374a3542130a5b754b7a0b4ba74537432404210) = box13175_13_gram23_run32 :=
  run_from_eq row13175Orientation.signs 32 6 0xa940213093b8b3a797a4a3949043a9403240421093b8b3a7a3949043a940213093b8b3a7a394a05490435043a9403240421093b8b3a7a3745374a3542130a5b754b7a0b4ba74537432404210 box13175_13_gram23_run0_eq (box13175_13_gram23_run32_eq)

private def box13175_13_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_13_gram23_run32 0 0 3 4 (78296361246553) false).map Grid.toRows)
private def box13175_13_gram23_left : Option (Grid 12) := box13175_13_gram23_leftRows.map Grid.ofRows
private theorem box13175_13_gram23_left_eq : splitChild? row13175Orientation.signs box13175_13_gram23_run32 0 0 3 4 (78296361246553) false = box13175_13_gram23_left := by decide +kernel

private def box13175_13_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_13_gram23_run32 0 0 3 4 (78296361246553) true).map Grid.toRows)
private def box13175_13_gram23_right : Option (Grid 12) := box13175_13_gram23_rightRows.map Grid.ofRows
private theorem box13175_13_gram23_right_eq : splitChild? row13175Orientation.signs box13175_13_gram23_run32 0 0 3 4 (78296361246553) true = box13175_13_gram23_right := by decide +kernel

private def box13175_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_13_gram23_left.bind (run row13175Orientation.signs 32 0xa243a3525342a251423132402140213042a7a296a394514392714231a9403240213093b8b3a742a7a296a0b4a374537451749743924391437143b0439043423140313240))).map Grid.toRows)
private def box13175_13_gram24_run0 : Option (Grid 12) := box13175_13_gram24_run0Rows.map Grid.ofRows
private theorem box13175_13_gram24_run0_eq : (box13175_13_gram23_left.bind (run row13175Orientation.signs 32 0xa243a3525342a251423132402140213042a7a296a394514392714231a9403240213093b8b3a742a7a296a0b4a374537451749743924391437143b0439043423140313240)) = box13175_13_gram24_run0 := by decide +kernel

private def box13175_13_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_13_gram24_run0.bind (run row13175Orientation.signs 2 0xa243a352))).map Grid.toRows)
private def box13175_13_gram24_run32 : Option (Grid 12) := box13175_13_gram24_run32Rows.map Grid.ofRows
private theorem box13175_13_gram24_run32_eq : (box13175_13_gram24_run0.bind (run row13175Orientation.signs 2 0xa243a352)) = box13175_13_gram24_run32 := by decide +kernel

private theorem box13175_13_gram24_run : box13175_13_gram23_left.bind (run row13175Orientation.signs 34 0xa243a3525342a251423132402140213042a7a296a394514392714231a9403240213093b8b3a742a7a296a0b4a374537451749743924391437143b0439043423140313240) = box13175_13_gram24_run32 :=
  run_from_eq row13175Orientation.signs 32 2 0xa243a3525342a251423132402140213042a7a296a394514392714231a9403240213093b8b3a742a7a296a0b4a374537451749743924391437143b0439043423140313240 box13175_13_gram24_run0_eq (box13175_13_gram24_run32_eq)

def box13175_13_gram24 : Tree 12 := .close 34 0xa243a3525342a251423132402140213042a7a296a394514392714231a9403240213093b8b3a742a7a296a0b4a374537451749743924391437143b0439043423140313240
private theorem box13175_13_gram24_checked : box13175_13_gram24.checkToFrom row13175Orientation.signs (fun _ => false) box13175_13_gram23_left = true :=
  Tree.checkToFrom_close_eq box13175_13_gram24_run (by decide +kernel)

private def box13175_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_13_gram23_right.bind (run row13175Orientation.signs 27 0x906290424231213042a792a6a296a974a25497439243904360a24231a940324093b842a7a296b3749274a05442739743504342314031))).map Grid.toRows)
private def box13175_13_gram25_run0 : Option (Grid 12) := box13175_13_gram25_run0Rows.map Grid.ofRows
private theorem box13175_13_gram25_run0_eq : (box13175_13_gram23_right.bind (run row13175Orientation.signs 27 0x906290424231213042a792a6a296a974a25497439243904360a24231a940324093b842a7a296b3749274a05442739743504342314031)) = box13175_13_gram25_run0 := by decide +kernel

private theorem box13175_13_gram25_run : box13175_13_gram23_right.bind (run row13175Orientation.signs 27 0x906290424231213042a792a6a296a974a25497439243904360a24231a940324093b842a7a296b3749274a05442739743504342314031) = box13175_13_gram25_run0 :=
  box13175_13_gram25_run0_eq

def box13175_13_gram25 : Tree 12 := .close 27 0x906290424231213042a792a6a296a974a25497439243904360a24231a940324093b842a7a296b3749274a05442739743504342314031
private theorem box13175_13_gram25_checked : box13175_13_gram25.checkToFrom row13175Orientation.signs (fun _ => false) box13175_13_gram23_right = true :=
  Tree.checkToFrom_close_eq box13175_13_gram25_run (by decide +kernel)

def box13175_13_gram23 : Tree 12 := .split 38 0xa940213093b8b3a797a4a3949043a9403240421093b8b3a7a3949043a940213093b8b3a7a394a05490435043a9403240421093b8b3a7a3745374a3542130a5b754b7a0b4ba74537432404210 3 4 (78296361246553) box13175_13_gram24 box13175_13_gram25
private theorem box13175_13_gram23_checked : box13175_13_gram23.checkToFrom row13175Orientation.signs (fun _ => false) box13175_13_gram21_right = true :=
  Tree.checkToFrom_split_eq box13175_13_gram23_run box13175_13_gram23_left_eq box13175_13_gram23_right_eq box13175_13_gram24_checked box13175_13_gram25_checked

def box13175_13_gram21 : Tree 12 := .split 19 0x2130a9403240421090435140213093b8a054934053403240421090b8a0b4b043504390414031 4 7 (-101473599976017) box13175_13_gram22 box13175_13_gram23
private theorem box13175_13_gram21_checked : box13175_13_gram21.checkToFrom row13175Orientation.signs (fun _ => false) box13175_13_gram20_left = true :=
  Tree.checkToFrom_split_eq box13175_13_gram21_run box13175_13_gram21_left_eq box13175_13_gram21_right_eq box13175_13_gram22_checked box13175_13_gram23_checked

private def box13175_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_13_gram20_right.bind (run row13175Orientation.signs 29 0x9342423132402130429792a697a4a2549743924374324231a9403240213093b8a054423193403240421090b8a0b450744273b043704390414031))).map Grid.toRows)
private def box13175_13_gram26_run0 : Option (Grid 12) := box13175_13_gram26_run0Rows.map Grid.ofRows
private theorem box13175_13_gram26_run0_eq : (box13175_13_gram20_right.bind (run row13175Orientation.signs 29 0x9342423132402130429792a697a4a2549743924374324231a9403240213093b8a054423193403240421090b8a0b450744273b043704390414031)) = box13175_13_gram26_run0 := by decide +kernel

private theorem box13175_13_gram26_run : box13175_13_gram20_right.bind (run row13175Orientation.signs 29 0x9342423132402130429792a697a4a2549743924374324231a9403240213093b8a054423193403240421090b8a0b450744273b043704390414031) = box13175_13_gram26_run0 :=
  box13175_13_gram26_run0_eq

def box13175_13_gram26 : Tree 12 := .close 29 0x9342423132402130429792a697a4a2549743924374324231a9403240213093b8a054423193403240421090b8a0b450744273b043704390414031
private theorem box13175_13_gram26_checked : box13175_13_gram26.checkToFrom row13175Orientation.signs (fun _ => false) box13175_13_gram20_right = true :=
  Tree.checkToFrom_close_eq box13175_13_gram26_run (by decide +kernel)

def box13175_13_gram20 : Tree 12 := .split 3 0xb05454b74273 3 4 (88419175075398) box13175_13_gram21 box13175_13_gram26
private theorem box13175_13_gram20_checked : box13175_13_gram20.checkToFrom row13175Orientation.signs (fun _ => false) box13175_13_gram19_left = true :=
  Tree.checkToFrom_split_eq box13175_13_gram20_run box13175_13_gram20_left_eq box13175_13_gram20_right_eq box13175_13_gram21_checked box13175_13_gram26_checked

private def box13175_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_13_gram19_right.bind (run row13175Orientation.signs 18 0x74a53270a5b7ba74537474a5a5b7ba74a15474a55174b05470545340514054a774a597b4))).map Grid.toRows)
private def box13175_13_gram27_run0 : Option (Grid 12) := box13175_13_gram27_run0Rows.map Grid.ofRows
private theorem box13175_13_gram27_run0_eq : (box13175_13_gram19_right.bind (run row13175Orientation.signs 18 0x74a53270a5b7ba74537474a5a5b7ba74a15474a55174b05470545340514054a774a597b4)) = box13175_13_gram27_run0 := by decide +kernel

private theorem box13175_13_gram27_run : box13175_13_gram19_right.bind (run row13175Orientation.signs 18 0x74a53270a5b7ba74537474a5a5b7ba74a15474a55174b05470545340514054a774a597b4) = box13175_13_gram27_run0 :=
  box13175_13_gram27_run0_eq

private def box13175_13_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_13_gram27_run0 0 0 3 4 (88419175075398) false).map Grid.toRows)
private def box13175_13_gram27_left : Option (Grid 12) := box13175_13_gram27_leftRows.map Grid.ofRows
private theorem box13175_13_gram27_left_eq : splitChild? row13175Orientation.signs box13175_13_gram27_run0 0 0 3 4 (88419175075398) false = box13175_13_gram27_left := by decide +kernel

private def box13175_13_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_13_gram27_run0 0 0 3 4 (88419175075398) true).map Grid.toRows)
private def box13175_13_gram27_right : Option (Grid 12) := box13175_13_gram27_rightRows.map Grid.ofRows
private theorem box13175_13_gram27_right_eq : splitChild? row13175Orientation.signs box13175_13_gram27_run0 0 0 3 4 (88419175075398) true = box13175_13_gram27_right := by decide +kernel

private def box13175_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_13_gram27_left.bind (run row13175Orientation.signs 32 0x9052927197212130321092a621a595a4a15497439243914351a2a96292714271a25142312130321093b8b3a7a29621a5b875a394a3549271a9402130a29687539143514390439271a9403240213093b853b8b87542b387539743914390434270327093b890b8b3a7a0b4a3745374b0745074a3547143b0437043427190414031))).map Grid.toRows)
private def box13175_13_gram28_run0 : Option (Grid 12) := box13175_13_gram28_run0Rows.map Grid.ofRows
private theorem box13175_13_gram28_run0_eq : (box13175_13_gram27_left.bind (run row13175Orientation.signs 32 0x9052927197212130321092a621a595a4a15497439243914351a2a96292714271a25142312130321093b8b3a7a29621a5b875a394a3549271a9402130a29687539143514390439271a9403240213093b853b8b87542b387539743914390434270327093b890b8b3a7a0b4a3745374b0745074a3547143b0437043427190414031)) = box13175_13_gram28_run0 := by decide +kernel

private def box13175_13_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_13_gram28_run0.bind (run row13175Orientation.signs 32 0x9052927197212130321092a621a595a4a15497439243914351a2a96292714271a25142312130321093b8b3a7a29621a5b875a394a3549271a9402130a2968753))).map Grid.toRows)
private def box13175_13_gram28_run32 : Option (Grid 12) := box13175_13_gram28_run32Rows.map Grid.ofRows
private theorem box13175_13_gram28_run32_eq : (box13175_13_gram28_run0.bind (run row13175Orientation.signs 32 0x9052927197212130321092a621a595a4a15497439243914351a2a96292714271a25142312130321093b8b3a7a29621a5b875a394a3549271a9402130a2968753)) = box13175_13_gram28_run32 := by decide +kernel

private theorem box13175_13_gram28_run : box13175_13_gram27_left.bind (run row13175Orientation.signs 64 0x9052927197212130321092a621a595a4a15497439243914351a2a96292714271a25142312130321093b8b3a7a29621a5b875a394a3549271a9402130a29687539143514390439271a9403240213093b853b8b87542b387539743914390434270327093b890b8b3a7a0b4a3745374b0745074a3547143b0437043427190414031) = box13175_13_gram28_run32 :=
  run_from_eq row13175Orientation.signs 32 32 0x9052927197212130321092a621a595a4a15497439243914351a2a96292714271a25142312130321093b8b3a7a29621a5b875a394a3549271a9402130a29687539143514390439271a9403240213093b853b8b87542b387539743914390434270327093b890b8b3a7a0b4a3745374b0745074a3547143b0437043427190414031 box13175_13_gram28_run0_eq (box13175_13_gram28_run32_eq)

def box13175_13_gram28 : Tree 12 := .close 64 0x9052927197212130321092a621a595a4a15497439243914351a2a96292714271a25142312130321093b8b3a7a29621a5b875a394a3549271a9402130a29687539143514390439271a9403240213093b853b8b87542b387539743914390434270327093b890b8b3a7a0b4a3745374b0745074a3547143b0437043427190414031
private theorem box13175_13_gram28_checked : box13175_13_gram28.checkToFrom row13175Orientation.signs (fun _ => false) box13175_13_gram27_left = true :=
  Tree.checkToFrom_close_eq box13175_13_gram28_run (by decide +kernel)

private def box13175_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_13_gram27_right.bind (run row13175Orientation.signs 31 0x54a242313240213042a7a2969271a9403240213097439143904342313240213093b8423193403240421090b8a0b4b07442b37143b0437043904140312130))).map Grid.toRows)
private def box13175_13_gram29_run0 : Option (Grid 12) := box13175_13_gram29_run0Rows.map Grid.ofRows
private theorem box13175_13_gram29_run0_eq : (box13175_13_gram27_right.bind (run row13175Orientation.signs 31 0x54a242313240213042a7a2969271a9403240213097439143904342313240213093b8423193403240421090b8a0b4b07442b37143b0437043904140312130)) = box13175_13_gram29_run0 := by decide +kernel

private theorem box13175_13_gram29_run : box13175_13_gram27_right.bind (run row13175Orientation.signs 31 0x54a242313240213042a7a2969271a9403240213097439143904342313240213093b8423193403240421090b8a0b4b07442b37143b0437043904140312130) = box13175_13_gram29_run0 :=
  box13175_13_gram29_run0_eq

def box13175_13_gram29 : Tree 12 := .close 31 0x54a242313240213042a7a2969271a9403240213097439143904342313240213093b8423193403240421090b8a0b4b07442b37143b0437043904140312130
private theorem box13175_13_gram29_checked : box13175_13_gram29.checkToFrom row13175Orientation.signs (fun _ => false) box13175_13_gram27_right = true :=
  Tree.checkToFrom_close_eq box13175_13_gram29_run (by decide +kernel)

def box13175_13_gram27 : Tree 12 := .split 18 0x74a53270a5b7ba74537474a5a5b7ba74a15474a55174b05470545340514054a774a597b4 3 4 (88419175075398) box13175_13_gram28 box13175_13_gram29
private theorem box13175_13_gram27_checked : box13175_13_gram27.checkToFrom row13175Orientation.signs (fun _ => false) box13175_13_gram19_right = true :=
  Tree.checkToFrom_split_eq box13175_13_gram27_run box13175_13_gram27_left_eq box13175_13_gram27_right_eq box13175_13_gram28_checked box13175_13_gram29_checked

def box13175_13_gram19 : Tree 12 := .split 4 0x4210213032704031 4 7 (-82945901244177) box13175_13_gram20 box13175_13_gram27
private theorem box13175_13_gram19_checked : box13175_13_gram19.checkToFrom row13175Orientation.signs (fun _ => false) box13175_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box13175_13_gram19_run box13175_13_gram19_left_eq box13175_13_gram19_right_eq box13175_13_gram20_checked box13175_13_gram27_checked

def box13175_13_gram3 : Tree 12 := .split 0 0x0 3 4 (68173547417708) box13175_13_gram4 box13175_13_gram19
private theorem box13175_13_gram3_checked : box13175_13_gram3.checkToFrom row13175Orientation.signs (fun _ => false) box13175_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box13175_13_gram3_run box13175_13_gram3_left_eq box13175_13_gram3_right_eq box13175_13_gram4_checked box13175_13_gram19_checked

private def box13175_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_13_gram2_right.bind (run row13175Orientation.signs 1 0x3041))).map Grid.toRows)
private def box13175_13_gram30_run0 : Option (Grid 12) := box13175_13_gram30_run0Rows.map Grid.ofRows
private theorem box13175_13_gram30_run0_eq : (box13175_13_gram2_right.bind (run row13175Orientation.signs 1 0x3041)) = box13175_13_gram30_run0 := by decide +kernel

private theorem box13175_13_gram30_run : box13175_13_gram2_right.bind (run row13175Orientation.signs 1 0x3041) = box13175_13_gram30_run0 :=
  box13175_13_gram30_run0_eq

def box13175_13_gram30 : Tree 12 := .close 1 0x3041
private theorem box13175_13_gram30_checked : box13175_13_gram30.checkToFrom row13175Orientation.signs (fun _ => false) box13175_13_gram2_right = true :=
  Tree.checkToFrom_close_eq box13175_13_gram30_run (by decide +kernel)

def box13175_13_gram2 : Tree 12 := .split 0 0x0 3 4 (108664802733089) box13175_13_gram3 box13175_13_gram30
private theorem box13175_13_gram2_checked : box13175_13_gram2.checkToFrom row13175Orientation.signs (fun _ => false) box13175_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box13175_13_gram2_run box13175_13_gram2_left_eq box13175_13_gram2_right_eq box13175_13_gram3_checked box13175_13_gram30_checked

def box13175_13_gram0 : Tree 12 := .split 1 0x51a7 4 7 (-120001298707856) box13175_13_gram1 box13175_13_gram2
private theorem box13175_13_gram0_checked : box13175_13_gram0.checkToFrom row13175Orientation.signs (fun _ => false) box13175_13_start = true :=
  Tree.checkToFrom_split_eq box13175_13_gram0_run box13175_13_gram0_left_eq box13175_13_gram0_right_eq box13175_13_gram1_checked box13175_13_gram2_checked

def box13175_13 : CoherenceTree 12 := .box box13175_13_gram0

theorem box13175_13_checked : box13175_13.withAngles row13175Pattern row13175Orientation.signs row13175Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13175Pattern) (s := row13175Orientation.signs) (cuts := row13175Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box13175_13_gram0)
    box13175_13_start_eq box13175_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
