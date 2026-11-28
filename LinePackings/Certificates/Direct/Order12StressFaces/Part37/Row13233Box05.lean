module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13233Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13233Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13233 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13233_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13233Pattern row13233Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box13233_5_start : Option (Grid 12) := box13233_5_startRows.map Grid.ofRows
private theorem box13233_5_start_eq : (some (angleStart row13233Pattern row13233Cuts (205635062673177, 206004498580110))) = box13233_5_start := by decide +kernel

private def box13233_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_5_start.bind (run row13233Orientation.signs 13 0x51b4b741b04121303210b1a7b74121303210a897b197a9719174))).map Grid.toRows)
private def box13233_5_gram0_run0 : Option (Grid 12) := box13233_5_gram0_run0Rows.map Grid.ofRows
private theorem box13233_5_gram0_run0_eq : (box13233_5_start.bind (run row13233Orientation.signs 13 0x51b4b741b04121303210b1a7b74121303210a897b197a9719174)) = box13233_5_gram0_run0 := by decide +kernel

private theorem box13233_5_gram0_run : box13233_5_start.bind (run row13233Orientation.signs 13 0x51b4b741b04121303210b1a7b74121303210a897b197a9719174) = box13233_5_gram0_run0 :=
  box13233_5_gram0_run0_eq

private def box13233_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_5_gram0_run0 0 0 4 8 (112492704668437) false).map Grid.toRows)
private def box13233_5_gram0_left : Option (Grid 12) := box13233_5_gram0_leftRows.map Grid.ofRows
private theorem box13233_5_gram0_left_eq : splitChild? row13233Orientation.signs box13233_5_gram0_run0 0 0 4 8 (112492704668437) false = box13233_5_gram0_left := by decide +kernel

private def box13233_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_5_gram0_run0 0 0 4 8 (112492704668437) true).map Grid.toRows)
private def box13233_5_gram0_right : Option (Grid 12) := box13233_5_gram0_rightRows.map Grid.ofRows
private theorem box13233_5_gram0_right_eq : splitChild? row13233Orientation.signs box13233_5_gram0_run0 0 0 4 8 (112492704668437) true = box13233_5_gram0_right := by decide +kernel

private def box13233_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_5_gram0_left.bind (run row13233Orientation.signs 5 0x40314310403143878194))).map Grid.toRows)
private def box13233_5_gram1_run0 : Option (Grid 12) := box13233_5_gram1_run0Rows.map Grid.ofRows
private theorem box13233_5_gram1_run0_eq : (box13233_5_gram0_left.bind (run row13233Orientation.signs 5 0x40314310403143878194)) = box13233_5_gram1_run0 := by decide +kernel

private theorem box13233_5_gram1_run : box13233_5_gram0_left.bind (run row13233Orientation.signs 5 0x40314310403143878194) = box13233_5_gram1_run0 :=
  box13233_5_gram1_run0_eq

private def box13233_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_5_gram1_run0 0 0 8 10 (-94415359673008) false).map Grid.toRows)
private def box13233_5_gram1_left : Option (Grid 12) := box13233_5_gram1_leftRows.map Grid.ofRows
private theorem box13233_5_gram1_left_eq : splitChild? row13233Orientation.signs box13233_5_gram1_run0 0 0 8 10 (-94415359673008) false = box13233_5_gram1_left := by decide +kernel

private def box13233_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_5_gram1_run0 0 0 8 10 (-94415359673008) true).map Grid.toRows)
private def box13233_5_gram1_right : Option (Grid 12) := box13233_5_gram1_rightRows.map Grid.ofRows
private theorem box13233_5_gram1_right_eq : splitChild? row13233Orientation.signs box13233_5_gram1_run0 0 0 8 10 (-94415359673008) true = box13233_5_gram1_right := by decide +kernel

private def box13233_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_5_gram1_left.bind (run row13233Orientation.signs 9 0x843184ba43bab8a7b3a781a7a387b3414310))).map Grid.toRows)
private def box13233_5_gram2_run0 : Option (Grid 12) := box13233_5_gram2_run0Rows.map Grid.ofRows
private theorem box13233_5_gram2_run0_eq : (box13233_5_gram1_left.bind (run row13233Orientation.signs 9 0x843184ba43bab8a7b3a781a7a387b3414310)) = box13233_5_gram2_run0 := by decide +kernel

private theorem box13233_5_gram2_run : box13233_5_gram1_left.bind (run row13233Orientation.signs 9 0x843184ba43bab8a7b3a781a7a387b3414310) = box13233_5_gram2_run0 :=
  box13233_5_gram2_run0_eq

def box13233_5_gram2 : Tree 12 := .close 9 0x843184ba43bab8a7b3a781a7a387b3414310
private theorem box13233_5_gram2_checked : box13233_5_gram2.checkToFrom row13233Orientation.signs (fun _ => false) box13233_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box13233_5_gram2_run (by decide +kernel)

private def box13233_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_5_gram1_right.bind (run row13233Orientation.signs 5 0x43104031431040314310))).map Grid.toRows)
private def box13233_5_gram3_run0 : Option (Grid 12) := box13233_5_gram3_run0Rows.map Grid.ofRows
private theorem box13233_5_gram3_run0_eq : (box13233_5_gram1_right.bind (run row13233Orientation.signs 5 0x43104031431040314310)) = box13233_5_gram3_run0 := by decide +kernel

private theorem box13233_5_gram3_run : box13233_5_gram1_right.bind (run row13233Orientation.signs 5 0x43104031431040314310) = box13233_5_gram3_run0 :=
  box13233_5_gram3_run0_eq

private def box13233_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_5_gram3_run0 0 0 4 8 (65738129453061) false).map Grid.toRows)
private def box13233_5_gram3_left : Option (Grid 12) := box13233_5_gram3_leftRows.map Grid.ofRows
private theorem box13233_5_gram3_left_eq : splitChild? row13233Orientation.signs box13233_5_gram3_run0 0 0 4 8 (65738129453061) false = box13233_5_gram3_left := by decide +kernel

private def box13233_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_5_gram3_run0 0 0 4 8 (65738129453061) true).map Grid.toRows)
private def box13233_5_gram3_right : Option (Grid 12) := box13233_5_gram3_rightRows.map Grid.ofRows
private theorem box13233_5_gram3_right_eq : splitChild? row13233Orientation.signs box13233_5_gram3_run0 0 0 4 8 (65738129453061) true = box13233_5_gram3_right := by decide +kernel

private def box13233_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_5_gram3_left.bind (run row13233Orientation.signs 2 0x30414387))).map Grid.toRows)
private def box13233_5_gram4_run0 : Option (Grid 12) := box13233_5_gram4_run0Rows.map Grid.ofRows
private theorem box13233_5_gram4_run0_eq : (box13233_5_gram3_left.bind (run row13233Orientation.signs 2 0x30414387)) = box13233_5_gram4_run0 := by decide +kernel

private theorem box13233_5_gram4_run : box13233_5_gram3_left.bind (run row13233Orientation.signs 2 0x30414387) = box13233_5_gram4_run0 :=
  box13233_5_gram4_run0_eq

def box13233_5_gram4 : Tree 12 := .close 2 0x30414387
private theorem box13233_5_gram4_checked : box13233_5_gram4.checkToFrom row13233Orientation.signs (fun _ => false) box13233_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box13233_5_gram4_run (by decide +kernel)

private def box13233_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_5_gram3_right.bind (run row13233Orientation.signs 32 0x90a6a096a0b49084a974b07474838473807370434031431060b94387b9a4b7a4b0a490847084a974a0747483847380737043a9714031713043104387708491747483847380737043a04140314310438774834031431043877483904140314310403143877084))).map Grid.toRows)
private def box13233_5_gram5_run0 : Option (Grid 12) := box13233_5_gram5_run0Rows.map Grid.ofRows
private theorem box13233_5_gram5_run0_eq : (box13233_5_gram3_right.bind (run row13233Orientation.signs 32 0x90a6a096a0b49084a974b07474838473807370434031431060b94387b9a4b7a4b0a490847084a974a0747483847380737043a9714031713043104387708491747483847380737043a04140314310438774834031431043877483904140314310403143877084)) = box13233_5_gram5_run0 := by decide +kernel

private def box13233_5_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_5_gram5_run0.bind (run row13233Orientation.signs 19 0x90a6a096a0b49084a974b07474838473807370434031431060b94387b9a4b7a4b0a490847084))).map Grid.toRows)
private def box13233_5_gram5_run32 : Option (Grid 12) := box13233_5_gram5_run32Rows.map Grid.ofRows
private theorem box13233_5_gram5_run32_eq : (box13233_5_gram5_run0.bind (run row13233Orientation.signs 19 0x90a6a096a0b49084a974b07474838473807370434031431060b94387b9a4b7a4b0a490847084)) = box13233_5_gram5_run32 := by decide +kernel

private theorem box13233_5_gram5_run : box13233_5_gram3_right.bind (run row13233Orientation.signs 51 0x90a6a096a0b49084a974b07474838473807370434031431060b94387b9a4b7a4b0a490847084a974a0747483847380737043a9714031713043104387708491747483847380737043a04140314310438774834031431043877483904140314310403143877084) = box13233_5_gram5_run32 :=
  run_from_eq row13233Orientation.signs 32 19 0x90a6a096a0b49084a974b07474838473807370434031431060b94387b9a4b7a4b0a490847084a974a0747483847380737043a9714031713043104387708491747483847380737043a04140314310438774834031431043877483904140314310403143877084 box13233_5_gram5_run0_eq (box13233_5_gram5_run32_eq)

def box13233_5_gram5 : Tree 12 := .close 51 0x90a6a096a0b49084a974b07474838473807370434031431060b94387b9a4b7a4b0a490847084a974a0747483847380737043a9714031713043104387708491747483847380737043a04140314310438774834031431043877483904140314310403143877084
private theorem box13233_5_gram5_checked : box13233_5_gram5.checkToFrom row13233Orientation.signs (fun _ => false) box13233_5_gram3_right = true :=
  Tree.checkToFrom_close_eq box13233_5_gram5_run (by decide +kernel)

def box13233_5_gram3 : Tree 12 := .split 5 0x43104031431040314310 4 8 (65738129453061) box13233_5_gram4 box13233_5_gram5
private theorem box13233_5_gram3_checked : box13233_5_gram3.checkToFrom row13233Orientation.signs (fun _ => false) box13233_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box13233_5_gram3_run box13233_5_gram3_left_eq box13233_5_gram3_right_eq box13233_5_gram4_checked box13233_5_gram5_checked

def box13233_5_gram1 : Tree 12 := .split 5 0x40314310403143878194 8 10 (-94415359673008) box13233_5_gram2 box13233_5_gram3
private theorem box13233_5_gram1_checked : box13233_5_gram1.checkToFrom row13233Orientation.signs (fun _ => false) box13233_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box13233_5_gram1_run box13233_5_gram1_left_eq box13233_5_gram1_right_eq box13233_5_gram2_checked box13233_5_gram3_checked

private def box13233_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_5_gram0_right.bind (run row13233Orientation.signs 5 0x84ba64a8548781a4a894))).map Grid.toRows)
private def box13233_5_gram6_run0 : Option (Grid 12) := box13233_5_gram6_run0Rows.map Grid.ofRows
private theorem box13233_5_gram6_run0_eq : (box13233_5_gram0_right.bind (run row13233Orientation.signs 5 0x84ba64a8548781a4a894)) = box13233_5_gram6_run0 := by decide +kernel

private theorem box13233_5_gram6_run : box13233_5_gram0_right.bind (run row13233Orientation.signs 5 0x84ba64a8548781a4a894) = box13233_5_gram6_run0 :=
  box13233_5_gram6_run0_eq

private def box13233_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_5_gram6_run0 0 0 8 10 (-70707988856755) false).map Grid.toRows)
private def box13233_5_gram6_left : Option (Grid 12) := box13233_5_gram6_leftRows.map Grid.ofRows
private theorem box13233_5_gram6_left_eq : splitChild? row13233Orientation.signs box13233_5_gram6_run0 0 0 8 10 (-70707988856755) false = box13233_5_gram6_left := by decide +kernel

private def box13233_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_5_gram6_run0 0 0 8 10 (-70707988856755) true).map Grid.toRows)
private def box13233_5_gram6_right : Option (Grid 12) := box13233_5_gram6_rightRows.map Grid.ofRows
private theorem box13233_5_gram6_right_eq : splitChild? row13233Orientation.signs box13233_5_gram6_run0 0 0 8 10 (-70707988856755) true = box13233_5_gram6_right := by decide +kernel

private def box13233_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_5_gram6_left.bind (run row13233Orientation.signs 9 0x843184ba43b8b3a8b8a781a7a387b385b8a4))).map Grid.toRows)
private def box13233_5_gram7_run0 : Option (Grid 12) := box13233_5_gram7_run0Rows.map Grid.ofRows
private theorem box13233_5_gram7_run0_eq : (box13233_5_gram6_left.bind (run row13233Orientation.signs 9 0x843184ba43b8b3a8b8a781a7a387b385b8a4)) = box13233_5_gram7_run0 := by decide +kernel

private theorem box13233_5_gram7_run : box13233_5_gram6_left.bind (run row13233Orientation.signs 9 0x843184ba43b8b3a8b8a781a7a387b385b8a4) = box13233_5_gram7_run0 :=
  box13233_5_gram7_run0_eq

def box13233_5_gram7 : Tree 12 := .close 9 0x843184ba43b8b3a8b8a781a7a387b385b8a4
private theorem box13233_5_gram7_checked : box13233_5_gram7.checkToFrom row13233Orientation.signs (fun _ => false) box13233_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box13233_5_gram7_run (by decide +kernel)

private def box13233_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_5_gram6_right.bind (run row13233Orientation.signs 2 0x84baa387))).map Grid.toRows)
private def box13233_5_gram8_run0 : Option (Grid 12) := box13233_5_gram8_run0Rows.map Grid.ofRows
private theorem box13233_5_gram8_run0_eq : (box13233_5_gram6_right.bind (run row13233Orientation.signs 2 0x84baa387)) = box13233_5_gram8_run0 := by decide +kernel

private theorem box13233_5_gram8_run : box13233_5_gram6_right.bind (run row13233Orientation.signs 2 0x84baa387) = box13233_5_gram8_run0 :=
  box13233_5_gram8_run0_eq

private def box13233_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_5_gram8_run0 0 0 4 8 (143766245604314) false).map Grid.toRows)
private def box13233_5_gram8_left : Option (Grid 12) := box13233_5_gram8_leftRows.map Grid.ofRows
private theorem box13233_5_gram8_left_eq : splitChild? row13233Orientation.signs box13233_5_gram8_run0 0 0 4 8 (143766245604314) false = box13233_5_gram8_left := by decide +kernel

private def box13233_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_5_gram8_run0 0 0 4 8 (143766245604314) true).map Grid.toRows)
private def box13233_5_gram8_right : Option (Grid 12) := box13233_5_gram8_rightRows.map Grid.ofRows
private theorem box13233_5_gram8_right_eq : splitChild? row13233Orientation.signs box13233_5_gram8_run0 0 0 4 8 (143766245604314) true = box13233_5_gram8_right := by decide +kernel

private def box13233_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_5_gram8_left.bind (run row13233Orientation.signs 1 0x8694))).map Grid.toRows)
private def box13233_5_gram9_run0 : Option (Grid 12) := box13233_5_gram9_run0Rows.map Grid.ofRows
private theorem box13233_5_gram9_run0_eq : (box13233_5_gram8_left.bind (run row13233Orientation.signs 1 0x8694)) = box13233_5_gram9_run0 := by decide +kernel

private theorem box13233_5_gram9_run : box13233_5_gram8_left.bind (run row13233Orientation.signs 1 0x8694) = box13233_5_gram9_run0 :=
  box13233_5_gram9_run0_eq

private def box13233_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_5_gram9_run0 0 0 8 10 (-44845771547221) false).map Grid.toRows)
private def box13233_5_gram9_left : Option (Grid 12) := box13233_5_gram9_leftRows.map Grid.ofRows
private theorem box13233_5_gram9_left_eq : splitChild? row13233Orientation.signs box13233_5_gram9_run0 0 0 8 10 (-44845771547221) false = box13233_5_gram9_left := by decide +kernel

private def box13233_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_5_gram9_run0 0 0 8 10 (-44845771547221) true).map Grid.toRows)
private def box13233_5_gram9_right : Option (Grid 12) := box13233_5_gram9_rightRows.map Grid.ofRows
private theorem box13233_5_gram9_right_eq : splitChild? row13233Orientation.signs box13233_5_gram9_run0 0 0 8 10 (-44845771547221) true = box13233_5_gram9_right := by decide +kernel

private def box13233_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_5_gram9_left.bind (run row13233Orientation.signs 3 0xa831a38781a4))).map Grid.toRows)
private def box13233_5_gram10_run0 : Option (Grid 12) := box13233_5_gram10_run0Rows.map Grid.ofRows
private theorem box13233_5_gram10_run0_eq : (box13233_5_gram9_left.bind (run row13233Orientation.signs 3 0xa831a38781a4)) = box13233_5_gram10_run0 := by decide +kernel

private theorem box13233_5_gram10_run : box13233_5_gram9_left.bind (run row13233Orientation.signs 3 0xa831a38781a4) = box13233_5_gram10_run0 :=
  box13233_5_gram10_run0_eq

def box13233_5_gram10 : Tree 12 := .close 3 0xa831a38781a4
private theorem box13233_5_gram10_checked : box13233_5_gram10.checkToFrom row13233Orientation.signs (fun _ => false) box13233_5_gram9_left = true :=
  Tree.checkToFrom_close_eq box13233_5_gram10_run (by decide +kernel)

private def box13233_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_5_gram9_right.bind (run row13233Orientation.signs 1 0xa387))).map Grid.toRows)
private def box13233_5_gram11_run0 : Option (Grid 12) := box13233_5_gram11_run0Rows.map Grid.ofRows
private theorem box13233_5_gram11_run0_eq : (box13233_5_gram9_right.bind (run row13233Orientation.signs 1 0xa387)) = box13233_5_gram11_run0 := by decide +kernel

private theorem box13233_5_gram11_run : box13233_5_gram9_right.bind (run row13233Orientation.signs 1 0xa387) = box13233_5_gram11_run0 :=
  box13233_5_gram11_run0_eq

private def box13233_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_5_gram11_run0 0 0 4 8 (128129475136375) false).map Grid.toRows)
private def box13233_5_gram11_left : Option (Grid 12) := box13233_5_gram11_leftRows.map Grid.ofRows
private theorem box13233_5_gram11_left_eq : splitChild? row13233Orientation.signs box13233_5_gram11_run0 0 0 4 8 (128129475136375) false = box13233_5_gram11_left := by decide +kernel

private def box13233_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_5_gram11_run0 0 0 4 8 (128129475136375) true).map Grid.toRows)
private def box13233_5_gram11_right : Option (Grid 12) := box13233_5_gram11_rightRows.map Grid.ofRows
private theorem box13233_5_gram11_right_eq : splitChild? row13233Orientation.signs box13233_5_gram11_run0 0 0 4 8 (128129475136375) true = box13233_5_gram11_right := by decide +kernel

private def box13233_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_5_gram11_left.bind (run row13233Orientation.signs 23 0x9084804140314310409890a6a0b46084a0814031431064a8b08681a3a041403186b943a84387b9a4b8a48194a984))).map Grid.toRows)
private def box13233_5_gram12_run0 : Option (Grid 12) := box13233_5_gram12_run0Rows.map Grid.ofRows
private theorem box13233_5_gram12_run0_eq : (box13233_5_gram11_left.bind (run row13233Orientation.signs 23 0x9084804140314310409890a6a0b46084a0814031431064a8b08681a3a041403186b943a84387b9a4b8a48194a984)) = box13233_5_gram12_run0 := by decide +kernel

private theorem box13233_5_gram12_run : box13233_5_gram11_left.bind (run row13233Orientation.signs 23 0x9084804140314310409890a6a0b46084a0814031431064a8b08681a3a041403186b943a84387b9a4b8a48194a984) = box13233_5_gram12_run0 :=
  box13233_5_gram12_run0_eq

def box13233_5_gram12 : Tree 12 := .close 23 0x9084804140314310409890a6a0b46084a0814031431064a8b08681a3a041403186b943a84387b9a4b8a48194a984
private theorem box13233_5_gram12_checked : box13233_5_gram12.checkToFrom row13233Orientation.signs (fun _ => false) box13233_5_gram11_left = true :=
  Tree.checkToFrom_close_eq box13233_5_gram12_run (by decide +kernel)

private def box13233_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_5_gram11_right.bind (run row13233Orientation.signs 32 0x30a1a310a0866084a0314031431064a84385a0845483a0624031431086b9b6a8a0b46084403143104031431086b9b6a864a86498b0864385403186b9548743874385b9a4b8a4a984))).map Grid.toRows)
private def box13233_5_gram13_run0 : Option (Grid 12) := box13233_5_gram13_run0Rows.map Grid.ofRows
private theorem box13233_5_gram13_run0_eq : (box13233_5_gram11_right.bind (run row13233Orientation.signs 32 0x30a1a310a0866084a0314031431064a84385a0845483a0624031431086b9b6a8a0b46084403143104031431086b9b6a864a86498b0864385403186b9548743874385b9a4b8a4a984)) = box13233_5_gram13_run0 := by decide +kernel

private def box13233_5_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_5_gram13_run0.bind (run row13233Orientation.signs 4 0x30a1a310a0866084))).map Grid.toRows)
private def box13233_5_gram13_run32 : Option (Grid 12) := box13233_5_gram13_run32Rows.map Grid.ofRows
private theorem box13233_5_gram13_run32_eq : (box13233_5_gram13_run0.bind (run row13233Orientation.signs 4 0x30a1a310a0866084)) = box13233_5_gram13_run32 := by decide +kernel

private theorem box13233_5_gram13_run : box13233_5_gram11_right.bind (run row13233Orientation.signs 36 0x30a1a310a0866084a0314031431064a84385a0845483a0624031431086b9b6a8a0b46084403143104031431086b9b6a864a86498b0864385403186b9548743874385b9a4b8a4a984) = box13233_5_gram13_run32 :=
  run_from_eq row13233Orientation.signs 32 4 0x30a1a310a0866084a0314031431064a84385a0845483a0624031431086b9b6a8a0b46084403143104031431086b9b6a864a86498b0864385403186b9548743874385b9a4b8a4a984 box13233_5_gram13_run0_eq (box13233_5_gram13_run32_eq)

def box13233_5_gram13 : Tree 12 := .close 36 0x30a1a310a0866084a0314031431064a84385a0845483a0624031431086b9b6a8a0b46084403143104031431086b9b6a864a86498b0864385403186b9548743874385b9a4b8a4a984
private theorem box13233_5_gram13_checked : box13233_5_gram13.checkToFrom row13233Orientation.signs (fun _ => false) box13233_5_gram11_right = true :=
  Tree.checkToFrom_close_eq box13233_5_gram13_run (by decide +kernel)

def box13233_5_gram11 : Tree 12 := .split 1 0xa387 4 8 (128129475136375) box13233_5_gram12 box13233_5_gram13
private theorem box13233_5_gram11_checked : box13233_5_gram11.checkToFrom row13233Orientation.signs (fun _ => false) box13233_5_gram9_right = true :=
  Tree.checkToFrom_split_eq box13233_5_gram11_run box13233_5_gram11_left_eq box13233_5_gram11_right_eq box13233_5_gram12_checked box13233_5_gram13_checked

def box13233_5_gram9 : Tree 12 := .split 1 0x8694 8 10 (-44845771547221) box13233_5_gram10 box13233_5_gram11
private theorem box13233_5_gram9_checked : box13233_5_gram9.checkToFrom row13233Orientation.signs (fun _ => false) box13233_5_gram8_left = true :=
  Tree.checkToFrom_split_eq box13233_5_gram9_run box13233_5_gram9_left_eq box13233_5_gram9_right_eq box13233_5_gram10_checked box13233_5_gram11_checked

private def box13233_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_5_gram8_right.bind (run row13233Orientation.signs 32 0x90439062605265a1927140316180934072406130431086b963b961b960b961a8518790a64296928643857285a5b4a0b4b9a4b8a49384918490846084a8548254a054a5b381a374835483718381435143b043804370435043a9714251b3414031431054ba51a75187b3a54385a5b4b1a491745483a18371838143403143106498438561949031403163ba86b964a8548753874387b3854385b8a481a4a984a584758493845483))).map Grid.toRows)
private def box13233_5_gram14_run0 : Option (Grid 12) := box13233_5_gram14_run0Rows.map Grid.ofRows
private theorem box13233_5_gram14_run0_eq : (box13233_5_gram8_right.bind (run row13233Orientation.signs 32 0x90439062605265a1927140316180934072406130431086b963b961b960b961a8518790a64296928643857285a5b4a0b4b9a4b8a49384918490846084a8548254a054a5b381a374835483718381435143b043804370435043a9714251b3414031431054ba51a75187b3a54385a5b4b1a491745483a18371838143403143106498438561949031403163ba86b964a8548753874387b3854385b8a481a4a984a584758493845483)) = box13233_5_gram14_run0 := by decide +kernel

private def box13233_5_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_5_gram14_run0.bind (run row13233Orientation.signs 32 0x90439062605265a1927140316180934072406130431086b963b961b960b961a8518790a64296928643857285a5b4a0b4b9a4b8a49384918490846084a8548254a054a5b381a374835483718381435143b043804370435043a9714251b3414031431054ba51a7))).map Grid.toRows)
private def box13233_5_gram14_run32 : Option (Grid 12) := box13233_5_gram14_run32Rows.map Grid.ofRows
private theorem box13233_5_gram14_run32_eq : (box13233_5_gram14_run0.bind (run row13233Orientation.signs 32 0x90439062605265a1927140316180934072406130431086b963b961b960b961a8518790a64296928643857285a5b4a0b4b9a4b8a49384918490846084a8548254a054a5b381a374835483718381435143b043804370435043a9714251b3414031431054ba51a7)) = box13233_5_gram14_run32 := by decide +kernel

private def box13233_5_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_5_gram14_run32.bind (run row13233Orientation.signs 19 0x90439062605265a1927140316180934072406130431086b963b961b960b961a8518790a64296))).map Grid.toRows)
private def box13233_5_gram14_run64 : Option (Grid 12) := box13233_5_gram14_run64Rows.map Grid.ofRows
private theorem box13233_5_gram14_run64_eq : (box13233_5_gram14_run32.bind (run row13233Orientation.signs 19 0x90439062605265a1927140316180934072406130431086b963b961b960b961a8518790a64296)) = box13233_5_gram14_run64 := by decide +kernel

private theorem box13233_5_gram14_run : box13233_5_gram8_right.bind (run row13233Orientation.signs 83 0x90439062605265a1927140316180934072406130431086b963b961b960b961a8518790a64296928643857285a5b4a0b4b9a4b8a49384918490846084a8548254a054a5b381a374835483718381435143b043804370435043a9714251b3414031431054ba51a75187b3a54385a5b4b1a491745483a18371838143403143106498438561949031403163ba86b964a8548753874387b3854385b8a481a4a984a584758493845483) = box13233_5_gram14_run64 :=
  run_from_eq row13233Orientation.signs 32 51 0x90439062605265a1927140316180934072406130431086b963b961b960b961a8518790a64296928643857285a5b4a0b4b9a4b8a49384918490846084a8548254a054a5b381a374835483718381435143b043804370435043a9714251b3414031431054ba51a75187b3a54385a5b4b1a491745483a18371838143403143106498438561949031403163ba86b964a8548753874387b3854385b8a481a4a984a584758493845483 box13233_5_gram14_run0_eq (run_from_eq row13233Orientation.signs 32 19 0x90439062605265a1927140316180934072406130431086b963b961b960b961a8518790a64296928643857285a5b4a0b4b9a4b8a49384918490846084a8548254a054a5b381a374835483718381435143b043804370435043a9714251b3414031431054ba51a7 box13233_5_gram14_run32_eq (box13233_5_gram14_run64_eq))

def box13233_5_gram14 : Tree 12 := .close 83 0x90439062605265a1927140316180934072406130431086b963b961b960b961a8518790a64296928643857285a5b4a0b4b9a4b8a49384918490846084a8548254a054a5b381a374835483718381435143b043804370435043a9714251b3414031431054ba51a75187b3a54385a5b4b1a491745483a18371838143403143106498438561949031403163ba86b964a8548753874387b3854385b8a481a4a984a584758493845483
private theorem box13233_5_gram14_checked : box13233_5_gram14.checkToFrom row13233Orientation.signs (fun _ => false) box13233_5_gram8_right = true :=
  Tree.checkToFrom_close_eq box13233_5_gram14_run (by decide +kernel)

def box13233_5_gram8 : Tree 12 := .split 2 0x84baa387 4 8 (143766245604314) box13233_5_gram9 box13233_5_gram14
private theorem box13233_5_gram8_checked : box13233_5_gram8.checkToFrom row13233Orientation.signs (fun _ => false) box13233_5_gram6_right = true :=
  Tree.checkToFrom_split_eq box13233_5_gram8_run box13233_5_gram8_left_eq box13233_5_gram8_right_eq box13233_5_gram9_checked box13233_5_gram14_checked

def box13233_5_gram6 : Tree 12 := .split 5 0x84ba64a8548781a4a894 8 10 (-70707988856755) box13233_5_gram7 box13233_5_gram8
private theorem box13233_5_gram6_checked : box13233_5_gram6.checkToFrom row13233Orientation.signs (fun _ => false) box13233_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box13233_5_gram6_run box13233_5_gram6_left_eq box13233_5_gram6_right_eq box13233_5_gram7_checked box13233_5_gram8_checked

def box13233_5_gram0 : Tree 12 := .split 13 0x51b4b741b04121303210b1a7b74121303210a897b197a9719174 4 8 (112492704668437) box13233_5_gram1 box13233_5_gram6
private theorem box13233_5_gram0_checked : box13233_5_gram0.checkToFrom row13233Orientation.signs (fun _ => false) box13233_5_start = true :=
  Tree.checkToFrom_split_eq box13233_5_gram0_run box13233_5_gram0_left_eq box13233_5_gram0_right_eq box13233_5_gram1_checked box13233_5_gram6_checked

def box13233_5 : CoherenceTree 12 := .box box13233_5_gram0

theorem box13233_5_checked : box13233_5.withAngles row13233Pattern row13233Orientation.signs row13233Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13233Pattern) (s := row13233Orientation.signs) (cuts := row13233Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box13233_5_gram0)
    box13233_5_start_eq box13233_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
