module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12117Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12117Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12117 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12117_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12117Pattern row12117Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box12117_11_start : Option (Grid 12) := box12117_11_startRows.map Grid.ofRows
private theorem box12117_11_start_eq : (some (angleStart row12117Pattern row12117Cuts (207851678114774, 208221114021707))) = box12117_11_start := by decide +kernel

private def box12117_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_11_start.bind (run row12117Orientation.signs 19 0x21303210213032108173213087b33210a7b863b76197b3877496a964b0834031213051203210))).map Grid.toRows)
private def box12117_11_gram0_run0 : Option (Grid 12) := box12117_11_gram0_run0Rows.map Grid.ofRows
private theorem box12117_11_gram0_run0_eq : (box12117_11_start.bind (run row12117Orientation.signs 19 0x21303210213032108173213087b33210a7b863b76197b3877496a964b0834031213051203210)) = box12117_11_gram0_run0 := by decide +kernel

private theorem box12117_11_gram0_run : box12117_11_start.bind (run row12117Orientation.signs 19 0x21303210213032108173213087b33210a7b863b76197b3877496a964b0834031213051203210) = box12117_11_gram0_run0 :=
  box12117_11_gram0_run0_eq

private def box12117_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_11_gram0_run0 0 0 5 11 (-116035578456813) false).map Grid.toRows)
private def box12117_11_gram0_left : Option (Grid 12) := box12117_11_gram0_leftRows.map Grid.ofRows
private theorem box12117_11_gram0_left_eq : splitChild? row12117Orientation.signs box12117_11_gram0_run0 0 0 5 11 (-116035578456813) false = box12117_11_gram0_left := by decide +kernel

private def box12117_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_11_gram0_run0 0 0 5 11 (-116035578456813) true).map Grid.toRows)
private def box12117_11_gram0_right : Option (Grid 12) := box12117_11_gram0_rightRows.map Grid.ofRows
private theorem box12117_11_gram0_right_eq : splitChild? row12117Orientation.signs box12117_11_gram0_run0 0 0 5 11 (-116035578456813) true = box12117_11_gram0_right := by decide +kernel

private def box12117_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_11_gram0_left.bind (run row12117Orientation.signs 32 0xa7b8b5a8a8b5b5a8a8b582b5b5a8a8b5b5a8a8b5b5a8a8b5b5a8a8b5b5a8a8b587b35183b5a8b387a8b5b5a8a8b5b5a8a8b572b8b5a8a8b554ba87b995b875b853b8b5a8a8b582b5b8a5b495))).map Grid.toRows)
private def box12117_11_gram1_run0 : Option (Grid 12) := box12117_11_gram1_run0Rows.map Grid.ofRows
private theorem box12117_11_gram1_run0_eq : (box12117_11_gram0_left.bind (run row12117Orientation.signs 32 0xa7b8b5a8a8b5b5a8a8b582b5b5a8a8b5b5a8a8b5b5a8a8b5b5a8a8b5b5a8a8b587b35183b5a8b387a8b5b5a8a8b5b5a8a8b572b8b5a8a8b554ba87b995b875b853b8b5a8a8b582b5b8a5b495)) = box12117_11_gram1_run0 := by decide +kernel

private def box12117_11_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_11_gram1_run0.bind (run row12117Orientation.signs 6 0xa7b8b5a8a8b5b5a8a8b582b5))).map Grid.toRows)
private def box12117_11_gram1_run32 : Option (Grid 12) := box12117_11_gram1_run32Rows.map Grid.ofRows
private theorem box12117_11_gram1_run32_eq : (box12117_11_gram1_run0.bind (run row12117Orientation.signs 6 0xa7b8b5a8a8b5b5a8a8b582b5)) = box12117_11_gram1_run32 := by decide +kernel

private theorem box12117_11_gram1_run : box12117_11_gram0_left.bind (run row12117Orientation.signs 38 0xa7b8b5a8a8b5b5a8a8b582b5b5a8a8b5b5a8a8b5b5a8a8b5b5a8a8b5b5a8a8b587b35183b5a8b387a8b5b5a8a8b5b5a8a8b572b8b5a8a8b554ba87b995b875b853b8b5a8a8b582b5b8a5b495) = box12117_11_gram1_run32 :=
  run_from_eq row12117Orientation.signs 32 6 0xa7b8b5a8a8b5b5a8a8b582b5b5a8a8b5b5a8a8b5b5a8a8b5b5a8a8b5b5a8a8b587b35183b5a8b387a8b5b5a8a8b5b5a8a8b572b8b5a8a8b554ba87b995b875b853b8b5a8a8b582b5b8a5b495 box12117_11_gram1_run0_eq (box12117_11_gram1_run32_eq)

private def box12117_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_11_gram1_run32 0 0 5 9 (-60156587849747) false).map Grid.toRows)
private def box12117_11_gram1_left : Option (Grid 12) := box12117_11_gram1_leftRows.map Grid.ofRows
private theorem box12117_11_gram1_left_eq : splitChild? row12117Orientation.signs box12117_11_gram1_run32 0 0 5 9 (-60156587849747) false = box12117_11_gram1_left := by decide +kernel

private def box12117_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_11_gram1_run32 0 0 5 9 (-60156587849747) true).map Grid.toRows)
private def box12117_11_gram1_right : Option (Grid 12) := box12117_11_gram1_rightRows.map Grid.ofRows
private theorem box12117_11_gram1_right_eq : splitChild? row12117Orientation.signs box12117_11_gram1_run32 0 0 5 9 (-60156587849747) true = box12117_11_gram1_right := by decide +kernel

private def box12117_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_11_gram1_left.bind (run row12117Orientation.signs 20 0x612021b7b1a461a4a19791a460546172213054ba65b964b9a9b850b8a1977296a9b592b5b4953285))).map Grid.toRows)
private def box12117_11_gram2_run0 : Option (Grid 12) := box12117_11_gram2_run0Rows.map Grid.ofRows
private theorem box12117_11_gram2_run0_eq : (box12117_11_gram1_left.bind (run row12117Orientation.signs 20 0x612021b7b1a461a4a19791a460546172213054ba65b964b9a9b850b8a1977296a9b592b5b4953285)) = box12117_11_gram2_run0 := by decide +kernel

private theorem box12117_11_gram2_run : box12117_11_gram1_left.bind (run row12117Orientation.signs 20 0x612021b7b1a461a4a19791a460546172213054ba65b964b9a9b850b8a1977296a9b592b5b4953285) = box12117_11_gram2_run0 :=
  box12117_11_gram2_run0_eq

def box12117_11_gram2 : Tree 12 := .close 20 0x612021b7b1a461a4a19791a460546172213054ba65b964b9a9b850b8a1977296a9b592b5b4953285
private theorem box12117_11_gram2_checked : box12117_11_gram2.checkToFrom row12117Orientation.signs (fun _ => false) box12117_11_gram1_left = true :=
  Tree.checkToFrom_close_eq box12117_11_gram2_run (by decide +kernel)

private def box12117_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_11_gram1_right.bind (run row12117Orientation.signs 32 0x6541612051ba61b961986597b197a1975197219792768195728591a46054b13240517541b1a8a1975197a9b586957495a98591a451322130a7b965b9a9b850b8a1877596a8b5a9853285))).map Grid.toRows)
private def box12117_11_gram3_run0 : Option (Grid 12) := box12117_11_gram3_run0Rows.map Grid.ofRows
private theorem box12117_11_gram3_run0_eq : (box12117_11_gram1_right.bind (run row12117Orientation.signs 32 0x6541612051ba61b961986597b197a1975197219792768195728591a46054b13240517541b1a8a1975197a9b586957495a98591a451322130a7b965b9a9b850b8a1877596a8b5a9853285)) = box12117_11_gram3_run0 := by decide +kernel

private def box12117_11_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_11_gram3_run0.bind (run row12117Orientation.signs 5 0x6541612051ba61b96198))).map Grid.toRows)
private def box12117_11_gram3_run32 : Option (Grid 12) := box12117_11_gram3_run32Rows.map Grid.ofRows
private theorem box12117_11_gram3_run32_eq : (box12117_11_gram3_run0.bind (run row12117Orientation.signs 5 0x6541612051ba61b96198)) = box12117_11_gram3_run32 := by decide +kernel

private theorem box12117_11_gram3_run : box12117_11_gram1_right.bind (run row12117Orientation.signs 37 0x6541612051ba61b961986597b197a1975197219792768195728591a46054b13240517541b1a8a1975197a9b586957495a98591a451322130a7b965b9a9b850b8a1877596a8b5a9853285) = box12117_11_gram3_run32 :=
  run_from_eq row12117Orientation.signs 32 5 0x6541612051ba61b961986597b197a1975197219792768195728591a46054b13240517541b1a8a1975197a9b586957495a98591a451322130a7b965b9a9b850b8a1877596a8b5a9853285 box12117_11_gram3_run0_eq (box12117_11_gram3_run32_eq)

def box12117_11_gram3 : Tree 12 := .close 37 0x6541612051ba61b961986597b197a1975197219792768195728591a46054b13240517541b1a8a1975197a9b586957495a98591a451322130a7b965b9a9b850b8a1877596a8b5a9853285
private theorem box12117_11_gram3_checked : box12117_11_gram3.checkToFrom row12117Orientation.signs (fun _ => false) box12117_11_gram1_right = true :=
  Tree.checkToFrom_close_eq box12117_11_gram3_run (by decide +kernel)

def box12117_11_gram1 : Tree 12 := .split 38 0xa7b8b5a8a8b5b5a8a8b582b5b5a8a8b5b5a8a8b5b5a8a8b5b5a8a8b5b5a8a8b587b35183b5a8b387a8b5b5a8a8b5b5a8a8b572b8b5a8a8b554ba87b995b875b853b8b5a8a8b582b5b8a5b495 5 9 (-60156587849747) box12117_11_gram2 box12117_11_gram3
private theorem box12117_11_gram1_checked : box12117_11_gram1.checkToFrom row12117Orientation.signs (fun _ => false) box12117_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box12117_11_gram1_run box12117_11_gram1_left_eq box12117_11_gram1_right_eq box12117_11_gram2_checked box12117_11_gram3_checked

private theorem box12117_11_gram4_run : box12117_11_gram0_right.bind (run row12117Orientation.signs 0 0x0) = box12117_11_gram0_right :=
  run_from_zero row12117Orientation.signs 0 box12117_11_gram0_right

private def box12117_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_11_gram0_right 0 0 5 9 (-115052523533645) false).map Grid.toRows)
private def box12117_11_gram4_left : Option (Grid 12) := box12117_11_gram4_leftRows.map Grid.ofRows
private theorem box12117_11_gram4_left_eq : splitChild? row12117Orientation.signs box12117_11_gram0_right 0 0 5 9 (-115052523533645) false = box12117_11_gram4_left := by decide +kernel

private def box12117_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_11_gram0_right 0 0 5 9 (-115052523533645) true).map Grid.toRows)
private def box12117_11_gram4_right : Option (Grid 12) := box12117_11_gram4_rightRows.map Grid.ofRows
private theorem box12117_11_gram4_right_eq : splitChild? row12117Orientation.signs box12117_11_gram0_right 0 0 5 9 (-115052523533645) true = box12117_11_gram4_right := by decide +kernel

private theorem box12117_11_gram5_run : box12117_11_gram4_left.bind (run row12117Orientation.signs 0 0x0) = box12117_11_gram4_left :=
  run_from_zero row12117Orientation.signs 0 box12117_11_gram4_left

private def box12117_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_11_gram4_left 0 0 5 11 (-70765774430956) false).map Grid.toRows)
private def box12117_11_gram5_left : Option (Grid 12) := box12117_11_gram5_leftRows.map Grid.ofRows
private theorem box12117_11_gram5_left_eq : splitChild? row12117Orientation.signs box12117_11_gram4_left 0 0 5 11 (-70765774430956) false = box12117_11_gram5_left := by decide +kernel

private def box12117_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_11_gram4_left 0 0 5 11 (-70765774430956) true).map Grid.toRows)
private def box12117_11_gram5_right : Option (Grid 12) := box12117_11_gram5_rightRows.map Grid.ofRows
private theorem box12117_11_gram5_right_eq : splitChild? row12117Orientation.signs box12117_11_gram4_left 0 0 5 11 (-70765774430956) true = box12117_11_gram5_right := by decide +kernel

private def box12117_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_11_gram5_left.bind (run row12117Orientation.signs 10 0x3120219772969174725454ba75b974b992b5b495))).map Grid.toRows)
private def box12117_11_gram6_run0 : Option (Grid 12) := box12117_11_gram6_run0Rows.map Grid.ofRows
private theorem box12117_11_gram6_run0_eq : (box12117_11_gram5_left.bind (run row12117Orientation.signs 10 0x3120219772969174725454ba75b974b992b5b495)) = box12117_11_gram6_run0 := by decide +kernel

private theorem box12117_11_gram6_run : box12117_11_gram5_left.bind (run row12117Orientation.signs 10 0x3120219772969174725454ba75b974b992b5b495) = box12117_11_gram6_run0 :=
  box12117_11_gram6_run0_eq

def box12117_11_gram6 : Tree 12 := .close 10 0x3120219772969174725454ba75b974b992b5b495
private theorem box12117_11_gram6_checked : box12117_11_gram6.checkToFrom row12117Orientation.signs (fun _ => false) box12117_11_gram5_left = true :=
  Tree.checkToFrom_close_eq box12117_11_gram6_run (by decide +kernel)

private theorem box12117_11_gram7_run : box12117_11_gram5_right.bind (run row12117Orientation.signs 0 0x0) = box12117_11_gram5_right :=
  run_from_zero row12117Orientation.signs 0 box12117_11_gram5_right

private def box12117_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_11_gram5_right 0 0 5 9 (-155201495972473) false).map Grid.toRows)
private def box12117_11_gram7_left : Option (Grid 12) := box12117_11_gram7_leftRows.map Grid.ofRows
private theorem box12117_11_gram7_left_eq : splitChild? row12117Orientation.signs box12117_11_gram5_right 0 0 5 9 (-155201495972473) false = box12117_11_gram7_left := by decide +kernel

private def box12117_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_11_gram5_right 0 0 5 9 (-155201495972473) true).map Grid.toRows)
private def box12117_11_gram7_right : Option (Grid 12) := box12117_11_gram7_rightRows.map Grid.ofRows
private theorem box12117_11_gram7_right_eq : splitChild? row12117Orientation.signs box12117_11_gram5_right 0 0 5 9 (-155201495972473) true = box12117_11_gram7_right := by decide +kernel

private def box12117_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_11_gram7_left.bind (run row12117Orientation.signs 1 0xa095))).map Grid.toRows)
private def box12117_11_gram8_run0 : Option (Grid 12) := box12117_11_gram8_run0Rows.map Grid.ofRows
private theorem box12117_11_gram8_run0_eq : (box12117_11_gram7_left.bind (run row12117Orientation.signs 1 0xa095)) = box12117_11_gram8_run0 := by decide +kernel

private theorem box12117_11_gram8_run : box12117_11_gram7_left.bind (run row12117Orientation.signs 1 0xa095) = box12117_11_gram8_run0 :=
  box12117_11_gram8_run0_eq

def box12117_11_gram8 : Tree 12 := .close 1 0xa095
private theorem box12117_11_gram8_checked : box12117_11_gram8.checkToFrom row12117Orientation.signs (fun _ => false) box12117_11_gram7_left = true :=
  Tree.checkToFrom_close_eq box12117_11_gram8_run (by decide +kernel)

private def box12117_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_11_gram7_right.bind (run row12117Orientation.signs 1 0x75b9))).map Grid.toRows)
private def box12117_11_gram9_run0 : Option (Grid 12) := box12117_11_gram9_run0Rows.map Grid.ofRows
private theorem box12117_11_gram9_run0_eq : (box12117_11_gram7_right.bind (run row12117Orientation.signs 1 0x75b9)) = box12117_11_gram9_run0 := by decide +kernel

private theorem box12117_11_gram9_run : box12117_11_gram7_right.bind (run row12117Orientation.signs 1 0x75b9) = box12117_11_gram9_run0 :=
  box12117_11_gram9_run0_eq

private def box12117_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_11_gram9_run0 0 0 5 11 (-48130872418027) false).map Grid.toRows)
private def box12117_11_gram9_left : Option (Grid 12) := box12117_11_gram9_leftRows.map Grid.ofRows
private theorem box12117_11_gram9_left_eq : splitChild? row12117Orientation.signs box12117_11_gram9_run0 0 0 5 11 (-48130872418027) false = box12117_11_gram9_left := by decide +kernel

private def box12117_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_11_gram9_run0 0 0 5 11 (-48130872418027) true).map Grid.toRows)
private def box12117_11_gram9_right : Option (Grid 12) := box12117_11_gram9_rightRows.map Grid.ofRows
private theorem box12117_11_gram9_right_eq : splitChild? row12117Orientation.signs box12117_11_gram9_run0 0 0 5 11 (-48130872418027) true = box12117_11_gram9_right := by decide +kernel

private def box12117_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_11_gram9_left.bind (run row12117Orientation.signs 16 0x631061a463716031a19761a4a1946194917491a4a197a7b974b964b9a9b5b495))).map Grid.toRows)
private def box12117_11_gram10_run0 : Option (Grid 12) := box12117_11_gram10_run0Rows.map Grid.ofRows
private theorem box12117_11_gram10_run0_eq : (box12117_11_gram9_left.bind (run row12117Orientation.signs 16 0x631061a463716031a19761a4a1946194917491a4a197a7b974b964b9a9b5b495)) = box12117_11_gram10_run0 := by decide +kernel

private theorem box12117_11_gram10_run : box12117_11_gram9_left.bind (run row12117Orientation.signs 16 0x631061a463716031a19761a4a1946194917491a4a197a7b974b964b9a9b5b495) = box12117_11_gram10_run0 :=
  box12117_11_gram10_run0_eq

def box12117_11_gram10 : Tree 12 := .close 16 0x631061a463716031a19761a4a1946194917491a4a197a7b974b964b9a9b5b495
private theorem box12117_11_gram10_checked : box12117_11_gram10.checkToFrom row12117Orientation.signs (fun _ => false) box12117_11_gram9_left = true :=
  Tree.checkToFrom_close_eq box12117_11_gram10_run (by decide +kernel)

private def box12117_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_11_gram9_right.bind (run row12117Orientation.signs 25 0x621021b55174b1546031519854975197b17661a461945194917475ba74b9a197b1a491a4a19791a464b9b4a9a197a7b9a9b5))).map Grid.toRows)
private def box12117_11_gram11_run0 : Option (Grid 12) := box12117_11_gram11_run0Rows.map Grid.ofRows
private theorem box12117_11_gram11_run0_eq : (box12117_11_gram9_right.bind (run row12117Orientation.signs 25 0x621021b55174b1546031519854975197b17661a461945194917475ba74b9a197b1a491a4a19791a464b9b4a9a197a7b9a9b5)) = box12117_11_gram11_run0 := by decide +kernel

private theorem box12117_11_gram11_run : box12117_11_gram9_right.bind (run row12117Orientation.signs 25 0x621021b55174b1546031519854975197b17661a461945194917475ba74b9a197b1a491a4a19791a464b9b4a9a197a7b9a9b5) = box12117_11_gram11_run0 :=
  box12117_11_gram11_run0_eq

def box12117_11_gram11 : Tree 12 := .close 25 0x621021b55174b1546031519854975197b17661a461945194917475ba74b9a197b1a491a4a19791a464b9b4a9a197a7b9a9b5
private theorem box12117_11_gram11_checked : box12117_11_gram11.checkToFrom row12117Orientation.signs (fun _ => false) box12117_11_gram9_right = true :=
  Tree.checkToFrom_close_eq box12117_11_gram11_run (by decide +kernel)

def box12117_11_gram9 : Tree 12 := .split 1 0x75b9 5 11 (-48130872418027) box12117_11_gram10 box12117_11_gram11
private theorem box12117_11_gram9_checked : box12117_11_gram9.checkToFrom row12117Orientation.signs (fun _ => false) box12117_11_gram7_right = true :=
  Tree.checkToFrom_split_eq box12117_11_gram9_run box12117_11_gram9_left_eq box12117_11_gram9_right_eq box12117_11_gram10_checked box12117_11_gram11_checked

def box12117_11_gram7 : Tree 12 := .split 0 0x0 5 9 (-155201495972473) box12117_11_gram8 box12117_11_gram9
private theorem box12117_11_gram7_checked : box12117_11_gram7.checkToFrom row12117Orientation.signs (fun _ => false) box12117_11_gram5_right = true :=
  Tree.checkToFrom_split_eq box12117_11_gram7_run box12117_11_gram7_left_eq box12117_11_gram7_right_eq box12117_11_gram8_checked box12117_11_gram9_checked

def box12117_11_gram5 : Tree 12 := .split 0 0x0 5 11 (-70765774430956) box12117_11_gram6 box12117_11_gram7
private theorem box12117_11_gram5_checked : box12117_11_gram5.checkToFrom row12117Orientation.signs (fun _ => false) box12117_11_gram4_left = true :=
  Tree.checkToFrom_split_eq box12117_11_gram5_run box12117_11_gram5_left_eq box12117_11_gram5_right_eq box12117_11_gram6_checked box12117_11_gram7_checked

private theorem box12117_11_gram12_run : box12117_11_gram4_right.bind (run row12117Orientation.signs 0 0x0) = box12117_11_gram4_right :=
  run_from_zero row12117Orientation.signs 0 box12117_11_gram4_right

private def box12117_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_11_gram4_right 0 0 5 11 (-70765774430956) false).map Grid.toRows)
private def box12117_11_gram12_left : Option (Grid 12) := box12117_11_gram12_leftRows.map Grid.ofRows
private theorem box12117_11_gram12_left_eq : splitChild? row12117Orientation.signs box12117_11_gram4_right 0 0 5 11 (-70765774430956) false = box12117_11_gram12_left := by decide +kernel

private def box12117_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_11_gram4_right 0 0 5 11 (-70765774430956) true).map Grid.toRows)
private def box12117_11_gram12_right : Option (Grid 12) := box12117_11_gram12_rightRows.map Grid.ofRows
private theorem box12117_11_gram12_right_eq : splitChild? row12117Orientation.signs box12117_11_gram4_right 0 0 5 11 (-70765774430956) true = box12117_11_gram12_right := by decide +kernel

private def box12117_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_11_gram12_left.bind (run row12117Orientation.signs 2 0x75b853b8))).map Grid.toRows)
private def box12117_11_gram13_run0 : Option (Grid 12) := box12117_11_gram13_run0Rows.map Grid.ofRows
private theorem box12117_11_gram13_run0_eq : (box12117_11_gram12_left.bind (run row12117Orientation.signs 2 0x75b853b8)) = box12117_11_gram13_run0 := by decide +kernel

private theorem box12117_11_gram13_run : box12117_11_gram12_left.bind (run row12117Orientation.signs 2 0x75b853b8) = box12117_11_gram13_run0 :=
  box12117_11_gram13_run0_eq

private def box12117_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_11_gram13_run0 0 0 5 9 (-70274246969372) false).map Grid.toRows)
private def box12117_11_gram13_left : Option (Grid 12) := box12117_11_gram13_leftRows.map Grid.ofRows
private theorem box12117_11_gram13_left_eq : splitChild? row12117Orientation.signs box12117_11_gram13_run0 0 0 5 9 (-70274246969372) false = box12117_11_gram13_left := by decide +kernel

private def box12117_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_11_gram13_run0 0 0 5 9 (-70274246969372) true).map Grid.toRows)
private def box12117_11_gram13_right : Option (Grid 12) := box12117_11_gram13_rightRows.map Grid.ofRows
private theorem box12117_11_gram13_right_eq : splitChild? row12117Orientation.signs box12117_11_gram13_run0 0 0 5 9 (-70274246969372) true = box12117_11_gram13_right := by decide +kernel

private def box12117_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_11_gram13_left.bind (run row12117Orientation.signs 3 0x54ba7596b495))).map Grid.toRows)
private def box12117_11_gram14_run0 : Option (Grid 12) := box12117_11_gram14_run0Rows.map Grid.ofRows
private theorem box12117_11_gram14_run0_eq : (box12117_11_gram13_left.bind (run row12117Orientation.signs 3 0x54ba7596b495)) = box12117_11_gram14_run0 := by decide +kernel

private theorem box12117_11_gram14_run : box12117_11_gram13_left.bind (run row12117Orientation.signs 3 0x54ba7596b495) = box12117_11_gram14_run0 :=
  box12117_11_gram14_run0_eq

private def box12117_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_11_gram14_run0 0 0 5 11 (-93400676443885) false).map Grid.toRows)
private def box12117_11_gram14_left : Option (Grid 12) := box12117_11_gram14_leftRows.map Grid.ofRows
private theorem box12117_11_gram14_left_eq : splitChild? row12117Orientation.signs box12117_11_gram14_run0 0 0 5 11 (-93400676443885) false = box12117_11_gram14_left := by decide +kernel

private def box12117_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_11_gram14_run0 0 0 5 11 (-93400676443885) true).map Grid.toRows)
private def box12117_11_gram14_right : Option (Grid 12) := box12117_11_gram14_rightRows.map Grid.ofRows
private theorem box12117_11_gram14_right_eq : splitChild? row12117Orientation.signs box12117_11_gram14_run0 0 0 5 11 (-93400676443885) true = box12117_11_gram14_right := by decide +kernel

private def box12117_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_11_gram14_left.bind (run row12117Orientation.signs 7 0x7296728575b974b992b582b5b495))).map Grid.toRows)
private def box12117_11_gram15_run0 : Option (Grid 12) := box12117_11_gram15_run0Rows.map Grid.ofRows
private theorem box12117_11_gram15_run0_eq : (box12117_11_gram14_left.bind (run row12117Orientation.signs 7 0x7296728575b974b992b582b5b495)) = box12117_11_gram15_run0 := by decide +kernel

private theorem box12117_11_gram15_run : box12117_11_gram14_left.bind (run row12117Orientation.signs 7 0x7296728575b974b992b582b5b495) = box12117_11_gram15_run0 :=
  box12117_11_gram15_run0_eq

private def box12117_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_11_gram15_run0 0 0 5 9 (-92663385251509) false).map Grid.toRows)
private def box12117_11_gram15_left : Option (Grid 12) := box12117_11_gram15_leftRows.map Grid.ofRows
private theorem box12117_11_gram15_left_eq : splitChild? row12117Orientation.signs box12117_11_gram15_run0 0 0 5 9 (-92663385251509) false = box12117_11_gram15_left := by decide +kernel

private def box12117_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_11_gram15_run0 0 0 5 9 (-92663385251509) true).map Grid.toRows)
private def box12117_11_gram15_right : Option (Grid 12) := box12117_11_gram15_rightRows.map Grid.ofRows
private theorem box12117_11_gram15_right_eq : splitChild? row12117Orientation.signs box12117_11_gram15_run0 0 0 5 9 (-92663385251509) true = box12117_11_gram15_right := by decide +kernel

private def box12117_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_11_gram15_left.bind (run row12117Orientation.signs 7 0x31202197917474b9729692b5b495))).map Grid.toRows)
private def box12117_11_gram16_run0 : Option (Grid 12) := box12117_11_gram16_run0Rows.map Grid.ofRows
private theorem box12117_11_gram16_run0_eq : (box12117_11_gram15_left.bind (run row12117Orientation.signs 7 0x31202197917474b9729692b5b495)) = box12117_11_gram16_run0 := by decide +kernel

private theorem box12117_11_gram16_run : box12117_11_gram15_left.bind (run row12117Orientation.signs 7 0x31202197917474b9729692b5b495) = box12117_11_gram16_run0 :=
  box12117_11_gram16_run0_eq

def box12117_11_gram16 : Tree 12 := .close 7 0x31202197917474b9729692b5b495
private theorem box12117_11_gram16_checked : box12117_11_gram16.checkToFrom row12117Orientation.signs (fun _ => false) box12117_11_gram15_left = true :=
  Tree.checkToFrom_close_eq box12117_11_gram16_run (by decide +kernel)

private def box12117_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_11_gram15_right.bind (run row12117Orientation.signs 2 0x75b97596))).map Grid.toRows)
private def box12117_11_gram17_run0 : Option (Grid 12) := box12117_11_gram17_run0Rows.map Grid.ofRows
private theorem box12117_11_gram17_run0_eq : (box12117_11_gram15_right.bind (run row12117Orientation.signs 2 0x75b97596)) = box12117_11_gram17_run0 := by decide +kernel

private theorem box12117_11_gram17_run : box12117_11_gram15_right.bind (run row12117Orientation.signs 2 0x75b97596) = box12117_11_gram17_run0 :=
  box12117_11_gram17_run0_eq

private def box12117_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_11_gram17_run0 0 0 5 11 (-104718127450349) false).map Grid.toRows)
private def box12117_11_gram17_left : Option (Grid 12) := box12117_11_gram17_leftRows.map Grid.ofRows
private theorem box12117_11_gram17_left_eq : splitChild? row12117Orientation.signs box12117_11_gram17_run0 0 0 5 11 (-104718127450349) false = box12117_11_gram17_left := by decide +kernel

private def box12117_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_11_gram17_run0 0 0 5 11 (-104718127450349) true).map Grid.toRows)
private def box12117_11_gram17_right : Option (Grid 12) := box12117_11_gram17_rightRows.map Grid.ofRows
private theorem box12117_11_gram17_right_eq : splitChild? row12117Orientation.signs box12117_11_gram17_run0 0 0 5 11 (-104718127450349) true = box12117_11_gram17_right := by decide +kernel

private def box12117_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_11_gram17_left.bind (run row12117Orientation.signs 30 0x6031632121306120321063b7219761a461949174b3722130a197a7b591a4605454ba75b965b974b932b850b8a1977296a9b5a7b592b582b5b8a5b495))).map Grid.toRows)
private def box12117_11_gram18_run0 : Option (Grid 12) := box12117_11_gram18_run0Rows.map Grid.ofRows
private theorem box12117_11_gram18_run0_eq : (box12117_11_gram17_left.bind (run row12117Orientation.signs 30 0x6031632121306120321063b7219761a461949174b3722130a197a7b591a4605454ba75b965b974b932b850b8a1977296a9b5a7b592b582b5b8a5b495)) = box12117_11_gram18_run0 := by decide +kernel

private theorem box12117_11_gram18_run : box12117_11_gram17_left.bind (run row12117Orientation.signs 30 0x6031632121306120321063b7219761a461949174b3722130a197a7b591a4605454ba75b965b974b932b850b8a1977296a9b5a7b592b582b5b8a5b495) = box12117_11_gram18_run0 :=
  box12117_11_gram18_run0_eq

def box12117_11_gram18 : Tree 12 := .close 30 0x6031632121306120321063b7219761a461949174b3722130a197a7b591a4605454ba75b965b974b932b850b8a1977296a9b5a7b592b582b5b8a5b495
private theorem box12117_11_gram18_checked : box12117_11_gram18.checkToFrom row12117Orientation.signs (fun _ => false) box12117_11_gram17_left = true :=
  Tree.checkToFrom_close_eq box12117_11_gram18_run (by decide +kernel)

private def box12117_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_11_gram17_right.bind (run row12117Orientation.signs 20 0x612021977296917661a492716031a19761a461949174a19791a4a197a7b591a475b9a197a9b5a7b5))).map Grid.toRows)
private def box12117_11_gram19_run0 : Option (Grid 12) := box12117_11_gram19_run0Rows.map Grid.ofRows
private theorem box12117_11_gram19_run0_eq : (box12117_11_gram17_right.bind (run row12117Orientation.signs 20 0x612021977296917661a492716031a19761a461949174a19791a4a197a7b591a475b9a197a9b5a7b5)) = box12117_11_gram19_run0 := by decide +kernel

private theorem box12117_11_gram19_run : box12117_11_gram17_right.bind (run row12117Orientation.signs 20 0x612021977296917661a492716031a19761a461949174a19791a4a197a7b591a475b9a197a9b5a7b5) = box12117_11_gram19_run0 :=
  box12117_11_gram19_run0_eq

def box12117_11_gram19 : Tree 12 := .close 20 0x612021977296917661a492716031a19761a461949174a19791a4a197a7b591a475b9a197a9b5a7b5
private theorem box12117_11_gram19_checked : box12117_11_gram19.checkToFrom row12117Orientation.signs (fun _ => false) box12117_11_gram17_right = true :=
  Tree.checkToFrom_close_eq box12117_11_gram19_run (by decide +kernel)

def box12117_11_gram17 : Tree 12 := .split 2 0x75b97596 5 11 (-104718127450349) box12117_11_gram18 box12117_11_gram19
private theorem box12117_11_gram17_checked : box12117_11_gram17.checkToFrom row12117Orientation.signs (fun _ => false) box12117_11_gram15_right = true :=
  Tree.checkToFrom_split_eq box12117_11_gram17_run box12117_11_gram17_left_eq box12117_11_gram17_right_eq box12117_11_gram18_checked box12117_11_gram19_checked

def box12117_11_gram15 : Tree 12 := .split 7 0x7296728575b974b992b582b5b495 5 9 (-92663385251509) box12117_11_gram16 box12117_11_gram17
private theorem box12117_11_gram15_checked : box12117_11_gram15.checkToFrom row12117Orientation.signs (fun _ => false) box12117_11_gram14_left = true :=
  Tree.checkToFrom_split_eq box12117_11_gram15_run box12117_11_gram15_left_eq box12117_11_gram15_right_eq box12117_11_gram16_checked box12117_11_gram17_checked

private theorem box12117_11_gram20_run : box12117_11_gram14_right.bind (run row12117Orientation.signs 0 0x0) = box12117_11_gram14_right :=
  run_from_zero row12117Orientation.signs 0 box12117_11_gram14_right

private def box12117_11_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_11_gram14_right 0 0 5 9 (-92663385251509) false).map Grid.toRows)
private def box12117_11_gram20_left : Option (Grid 12) := box12117_11_gram20_leftRows.map Grid.ofRows
private theorem box12117_11_gram20_left_eq : splitChild? row12117Orientation.signs box12117_11_gram14_right 0 0 5 9 (-92663385251509) false = box12117_11_gram20_left := by decide +kernel

private def box12117_11_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_11_gram14_right 0 0 5 9 (-92663385251509) true).map Grid.toRows)
private def box12117_11_gram20_right : Option (Grid 12) := box12117_11_gram20_rightRows.map Grid.ofRows
private theorem box12117_11_gram20_right_eq : splitChild? row12117Orientation.signs box12117_11_gram14_right 0 0 5 9 (-92663385251509) true = box12117_11_gram20_right := by decide +kernel

private def box12117_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_11_gram20_left.bind (run row12117Orientation.signs 32 0x1063613263212130321063b7b37621b551b4b1a461a463715198b197a1975197b176b1a461a461945194917491a4a19791a4a19791a4a19791a4a197a7b9a96454ba74b964b9a796a9b5b495))).map Grid.toRows)
private def box12117_11_gram21_run0 : Option (Grid 12) := box12117_11_gram21_run0Rows.map Grid.ofRows
private theorem box12117_11_gram21_run0_eq : (box12117_11_gram20_left.bind (run row12117Orientation.signs 32 0x1063613263212130321063b7b37621b551b4b1a461a463715198b197a1975197b176b1a461a461945194917491a4a19791a4a19791a4a19791a4a197a7b9a96454ba74b964b9a796a9b5b495)) = box12117_11_gram21_run0 := by decide +kernel

private def box12117_11_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_11_gram21_run0.bind (run row12117Orientation.signs 6 0x1063613263212130321063b7))).map Grid.toRows)
private def box12117_11_gram21_run32 : Option (Grid 12) := box12117_11_gram21_run32Rows.map Grid.ofRows
private theorem box12117_11_gram21_run32_eq : (box12117_11_gram21_run0.bind (run row12117Orientation.signs 6 0x1063613263212130321063b7)) = box12117_11_gram21_run32 := by decide +kernel

private theorem box12117_11_gram21_run : box12117_11_gram20_left.bind (run row12117Orientation.signs 38 0x1063613263212130321063b7b37621b551b4b1a461a463715198b197a1975197b176b1a461a461945194917491a4a19791a4a19791a4a19791a4a197a7b9a96454ba74b964b9a796a9b5b495) = box12117_11_gram21_run32 :=
  run_from_eq row12117Orientation.signs 32 6 0x1063613263212130321063b7b37621b551b4b1a461a463715198b197a1975197b176b1a461a461945194917491a4a19791a4a19791a4a19791a4a197a7b9a96454ba74b964b9a796a9b5b495 box12117_11_gram21_run0_eq (box12117_11_gram21_run32_eq)

def box12117_11_gram21 : Tree 12 := .close 38 0x1063613263212130321063b7b37621b551b4b1a461a463715198b197a1975197b176b1a461a461945194917491a4a19791a4a19791a4a19791a4a197a7b9a96454ba74b964b9a796a9b5b495
private theorem box12117_11_gram21_checked : box12117_11_gram21.checkToFrom row12117Orientation.signs (fun _ => false) box12117_11_gram20_left = true :=
  Tree.checkToFrom_close_eq box12117_11_gram21_run (by decide +kernel)

private def box12117_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_11_gram20_right.bind (run row12117Orientation.signs 3 0x749575b97596))).map Grid.toRows)
private def box12117_11_gram22_run0 : Option (Grid 12) := box12117_11_gram22_run0Rows.map Grid.ofRows
private theorem box12117_11_gram22_run0_eq : (box12117_11_gram20_right.bind (run row12117Orientation.signs 3 0x749575b97596)) = box12117_11_gram22_run0 := by decide +kernel

private theorem box12117_11_gram22_run : box12117_11_gram20_right.bind (run row12117Orientation.signs 3 0x749575b97596) = box12117_11_gram22_run0 :=
  box12117_11_gram22_run0_eq

private def box12117_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_11_gram22_run0 0 0 5 11 (-82083225437421) false).map Grid.toRows)
private def box12117_11_gram22_left : Option (Grid 12) := box12117_11_gram22_leftRows.map Grid.ofRows
private theorem box12117_11_gram22_left_eq : splitChild? row12117Orientation.signs box12117_11_gram22_run0 0 0 5 11 (-82083225437421) false = box12117_11_gram22_left := by decide +kernel

private def box12117_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_11_gram22_run0 0 0 5 11 (-82083225437421) true).map Grid.toRows)
private def box12117_11_gram22_right : Option (Grid 12) := box12117_11_gram22_rightRows.map Grid.ofRows
private theorem box12117_11_gram22_right_eq : splitChild? row12117Orientation.signs box12117_11_gram22_run0 0 0 5 11 (-82083225437421) true = box12117_11_gram22_right := by decide +kernel

private def box12117_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_11_gram22_left.bind (run row12117Orientation.signs 32 0xb152b1425142b13242714251723121303210519742a521a5b1a491a45174a1975197a7b5a2b591a451a4517354ba75b974b953b8a2b8a197a9b5a8b5a7b582b5b895b495))).map Grid.toRows)
private def box12117_11_gram23_run0 : Option (Grid 12) := box12117_11_gram23_run0Rows.map Grid.ofRows
private theorem box12117_11_gram23_run0_eq : (box12117_11_gram22_left.bind (run row12117Orientation.signs 32 0xb152b1425142b13242714251723121303210519742a521a5b1a491a45174a1975197a7b5a2b591a451a4517354ba75b974b953b8a2b8a197a9b5a8b5a7b582b5b895b495)) = box12117_11_gram23_run0 := by decide +kernel

private def box12117_11_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_11_gram23_run0.bind (run row12117Orientation.signs 2 0xb152b142))).map Grid.toRows)
private def box12117_11_gram23_run32 : Option (Grid 12) := box12117_11_gram23_run32Rows.map Grid.ofRows
private theorem box12117_11_gram23_run32_eq : (box12117_11_gram23_run0.bind (run row12117Orientation.signs 2 0xb152b142)) = box12117_11_gram23_run32 := by decide +kernel

private theorem box12117_11_gram23_run : box12117_11_gram22_left.bind (run row12117Orientation.signs 34 0xb152b1425142b13242714251723121303210519742a521a5b1a491a45174a1975197a7b5a2b591a451a4517354ba75b974b953b8a2b8a197a9b5a8b5a7b582b5b895b495) = box12117_11_gram23_run32 :=
  run_from_eq row12117Orientation.signs 32 2 0xb152b1425142b13242714251723121303210519742a521a5b1a491a45174a1975197a7b5a2b591a451a4517354ba75b974b953b8a2b8a197a9b5a8b5a7b582b5b895b495 box12117_11_gram23_run0_eq (box12117_11_gram23_run32_eq)

def box12117_11_gram23 : Tree 12 := .close 34 0xb152b1425142b13242714251723121303210519742a521a5b1a491a45174a1975197a7b5a2b591a451a4517354ba75b974b953b8a2b8a197a9b5a8b5a7b582b5b895b495
private theorem box12117_11_gram23_checked : box12117_11_gram23.checkToFrom row12117Orientation.signs (fun _ => false) box12117_11_gram22_left = true :=
  Tree.checkToFrom_close_eq box12117_11_gram23_run (by decide +kernel)

private def box12117_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_11_gram22_right.bind (run row12117Orientation.signs 20 0x316561a4a19451746152a1975197a976a7b5917591a451a4517375b965b953b8a197a9b5a7b5b895))).map Grid.toRows)
private def box12117_11_gram24_run0 : Option (Grid 12) := box12117_11_gram24_run0Rows.map Grid.ofRows
private theorem box12117_11_gram24_run0_eq : (box12117_11_gram22_right.bind (run row12117Orientation.signs 20 0x316561a4a19451746152a1975197a976a7b5917591a451a4517375b965b953b8a197a9b5a7b5b895)) = box12117_11_gram24_run0 := by decide +kernel

private theorem box12117_11_gram24_run : box12117_11_gram22_right.bind (run row12117Orientation.signs 20 0x316561a4a19451746152a1975197a976a7b5917591a451a4517375b965b953b8a197a9b5a7b5b895) = box12117_11_gram24_run0 :=
  box12117_11_gram24_run0_eq

def box12117_11_gram24 : Tree 12 := .close 20 0x316561a4a19451746152a1975197a976a7b5917591a451a4517375b965b953b8a197a9b5a7b5b895
private theorem box12117_11_gram24_checked : box12117_11_gram24.checkToFrom row12117Orientation.signs (fun _ => false) box12117_11_gram22_right = true :=
  Tree.checkToFrom_close_eq box12117_11_gram24_run (by decide +kernel)

def box12117_11_gram22 : Tree 12 := .split 3 0x749575b97596 5 11 (-82083225437421) box12117_11_gram23 box12117_11_gram24
private theorem box12117_11_gram22_checked : box12117_11_gram22.checkToFrom row12117Orientation.signs (fun _ => false) box12117_11_gram20_right = true :=
  Tree.checkToFrom_split_eq box12117_11_gram22_run box12117_11_gram22_left_eq box12117_11_gram22_right_eq box12117_11_gram23_checked box12117_11_gram24_checked

def box12117_11_gram20 : Tree 12 := .split 0 0x0 5 9 (-92663385251509) box12117_11_gram21 box12117_11_gram22
private theorem box12117_11_gram20_checked : box12117_11_gram20.checkToFrom row12117Orientation.signs (fun _ => false) box12117_11_gram14_right = true :=
  Tree.checkToFrom_split_eq box12117_11_gram20_run box12117_11_gram20_left_eq box12117_11_gram20_right_eq box12117_11_gram21_checked box12117_11_gram22_checked

def box12117_11_gram14 : Tree 12 := .split 3 0x54ba7596b495 5 11 (-93400676443885) box12117_11_gram15 box12117_11_gram20
private theorem box12117_11_gram14_checked : box12117_11_gram14.checkToFrom row12117Orientation.signs (fun _ => false) box12117_11_gram13_left = true :=
  Tree.checkToFrom_split_eq box12117_11_gram14_run box12117_11_gram14_left_eq box12117_11_gram14_right_eq box12117_11_gram15_checked box12117_11_gram20_checked

private def box12117_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_11_gram13_right.bind (run row12117Orientation.signs 1 0x7596))).map Grid.toRows)
private def box12117_11_gram25_run0 : Option (Grid 12) := box12117_11_gram25_run0Rows.map Grid.ofRows
private theorem box12117_11_gram25_run0_eq : (box12117_11_gram13_right.bind (run row12117Orientation.signs 1 0x7596)) = box12117_11_gram25_run0 := by decide +kernel

private theorem box12117_11_gram25_run : box12117_11_gram13_right.bind (run row12117Orientation.signs 1 0x7596) = box12117_11_gram25_run0 :=
  box12117_11_gram25_run0_eq

private def box12117_11_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_11_gram25_run0 0 0 5 11 (-93400676443885) false).map Grid.toRows)
private def box12117_11_gram25_left : Option (Grid 12) := box12117_11_gram25_leftRows.map Grid.ofRows
private theorem box12117_11_gram25_left_eq : splitChild? row12117Orientation.signs box12117_11_gram25_run0 0 0 5 11 (-93400676443885) false = box12117_11_gram25_left := by decide +kernel

private def box12117_11_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_11_gram25_run0 0 0 5 11 (-93400676443885) true).map Grid.toRows)
private def box12117_11_gram25_right : Option (Grid 12) := box12117_11_gram25_rightRows.map Grid.ofRows
private theorem box12117_11_gram25_right_eq : splitChild? row12117Orientation.signs box12117_11_gram25_run0 0 0 5 11 (-93400676443885) true = box12117_11_gram25_right := by decide +kernel

private def box12117_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_11_gram25_left.bind (run row12117Orientation.signs 2 0x53b8a8b5))).map Grid.toRows)
private def box12117_11_gram26_run0 : Option (Grid 12) := box12117_11_gram26_run0Rows.map Grid.ofRows
private theorem box12117_11_gram26_run0_eq : (box12117_11_gram25_left.bind (run row12117Orientation.signs 2 0x53b8a8b5)) = box12117_11_gram26_run0 := by decide +kernel

private theorem box12117_11_gram26_run : box12117_11_gram25_left.bind (run row12117Orientation.signs 2 0x53b8a8b5) = box12117_11_gram26_run0 :=
  box12117_11_gram26_run0_eq

private def box12117_11_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_11_gram26_run0 0 0 5 9 (-47885108687235) false).map Grid.toRows)
private def box12117_11_gram26_left : Option (Grid 12) := box12117_11_gram26_leftRows.map Grid.ofRows
private theorem box12117_11_gram26_left_eq : splitChild? row12117Orientation.signs box12117_11_gram26_run0 0 0 5 9 (-47885108687235) false = box12117_11_gram26_left := by decide +kernel

private def box12117_11_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_11_gram26_run0 0 0 5 9 (-47885108687235) true).map Grid.toRows)
private def box12117_11_gram26_right : Option (Grid 12) := box12117_11_gram26_rightRows.map Grid.ofRows
private theorem box12117_11_gram26_right_eq : splitChild? row12117Orientation.signs box12117_11_gram26_run0 0 0 5 9 (-47885108687235) true = box12117_11_gram26_right := by decide +kernel

private def box12117_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_11_gram26_left.bind (run row12117Orientation.signs 3 0x54ba75b9b495))).map Grid.toRows)
private def box12117_11_gram27_run0 : Option (Grid 12) := box12117_11_gram27_run0Rows.map Grid.ofRows
private theorem box12117_11_gram27_run0_eq : (box12117_11_gram26_left.bind (run row12117Orientation.signs 3 0x54ba75b9b495)) = box12117_11_gram27_run0 := by decide +kernel

private theorem box12117_11_gram27_run : box12117_11_gram26_left.bind (run row12117Orientation.signs 3 0x54ba75b9b495) = box12117_11_gram27_run0 :=
  box12117_11_gram27_run0_eq

private def box12117_11_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_11_gram27_run0 0 0 5 11 (-104718127450349) false).map Grid.toRows)
private def box12117_11_gram27_left : Option (Grid 12) := box12117_11_gram27_leftRows.map Grid.ofRows
private theorem box12117_11_gram27_left_eq : splitChild? row12117Orientation.signs box12117_11_gram27_run0 0 0 5 11 (-104718127450349) false = box12117_11_gram27_left := by decide +kernel

private def box12117_11_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_11_gram27_run0 0 0 5 11 (-104718127450349) true).map Grid.toRows)
private def box12117_11_gram27_right : Option (Grid 12) := box12117_11_gram27_rightRows.map Grid.ofRows
private theorem box12117_11_gram27_right_eq : splitChild? row12117Orientation.signs box12117_11_gram27_run0 0 0 5 11 (-104718127450349) true = box12117_11_gram27_right := by decide +kernel

private def box12117_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_11_gram27_left.bind (run row12117Orientation.signs 13 0x5198519791a4a197a9b5a98591a4a197a187a9b5a8b5a7b5b8a5))).map Grid.toRows)
private def box12117_11_gram28_run0 : Option (Grid 12) := box12117_11_gram28_run0Rows.map Grid.ofRows
private theorem box12117_11_gram28_run0_eq : (box12117_11_gram27_left.bind (run row12117Orientation.signs 13 0x5198519791a4a197a9b5a98591a4a197a187a9b5a8b5a7b5b8a5)) = box12117_11_gram28_run0 := by decide +kernel

private theorem box12117_11_gram28_run : box12117_11_gram27_left.bind (run row12117Orientation.signs 13 0x5198519791a4a197a9b5a98591a4a197a187a9b5a8b5a7b5b8a5) = box12117_11_gram28_run0 :=
  box12117_11_gram28_run0_eq

def box12117_11_gram28 : Tree 12 := .close 13 0x5198519791a4a197a9b5a98591a4a197a187a9b5a8b5a7b5b8a5
private theorem box12117_11_gram28_checked : box12117_11_gram28.checkToFrom row12117Orientation.signs (fun _ => false) box12117_11_gram27_left = true :=
  Tree.checkToFrom_close_eq box12117_11_gram28_run (by decide +kernel)

private def box12117_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_11_gram27_right.bind (run row12117Orientation.signs 15 0x917591a451a4a194a197a187a9b5a7b587b59175a964517375b964b9b495))).map Grid.toRows)
private def box12117_11_gram29_run0 : Option (Grid 12) := box12117_11_gram29_run0Rows.map Grid.ofRows
private theorem box12117_11_gram29_run0_eq : (box12117_11_gram27_right.bind (run row12117Orientation.signs 15 0x917591a451a4a194a197a187a9b5a7b587b59175a964517375b964b9b495)) = box12117_11_gram29_run0 := by decide +kernel

private theorem box12117_11_gram29_run : box12117_11_gram27_right.bind (run row12117Orientation.signs 15 0x917591a451a4a194a197a187a9b5a7b587b59175a964517375b964b9b495) = box12117_11_gram29_run0 :=
  box12117_11_gram29_run0_eq

def box12117_11_gram29 : Tree 12 := .close 15 0x917591a451a4a194a197a187a9b5a7b587b59175a964517375b964b9b495
private theorem box12117_11_gram29_checked : box12117_11_gram29.checkToFrom row12117Orientation.signs (fun _ => false) box12117_11_gram27_right = true :=
  Tree.checkToFrom_close_eq box12117_11_gram29_run (by decide +kernel)

def box12117_11_gram27 : Tree 12 := .split 3 0x54ba75b9b495 5 11 (-104718127450349) box12117_11_gram28 box12117_11_gram29
private theorem box12117_11_gram27_checked : box12117_11_gram27.checkToFrom row12117Orientation.signs (fun _ => false) box12117_11_gram26_left = true :=
  Tree.checkToFrom_split_eq box12117_11_gram27_run box12117_11_gram27_left_eq box12117_11_gram27_right_eq box12117_11_gram28_checked box12117_11_gram29_checked

private def box12117_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_11_gram26_right.bind (run row12117Orientation.signs 14 0x519881a751a7519791a451a4a194a187a976a7b587959175517375b9))).map Grid.toRows)
private def box12117_11_gram30_run0 : Option (Grid 12) := box12117_11_gram30_run0Rows.map Grid.ofRows
private theorem box12117_11_gram30_run0_eq : (box12117_11_gram26_right.bind (run row12117Orientation.signs 14 0x519881a751a7519791a451a4a194a187a976a7b587959175517375b9)) = box12117_11_gram30_run0 := by decide +kernel

private theorem box12117_11_gram30_run : box12117_11_gram26_right.bind (run row12117Orientation.signs 14 0x519881a751a7519791a451a4a194a187a976a7b587959175517375b9) = box12117_11_gram30_run0 :=
  box12117_11_gram30_run0_eq

def box12117_11_gram30 : Tree 12 := .close 14 0x519881a751a7519791a451a4a194a187a976a7b587959175517375b9
private theorem box12117_11_gram30_checked : box12117_11_gram30.checkToFrom row12117Orientation.signs (fun _ => false) box12117_11_gram26_right = true :=
  Tree.checkToFrom_close_eq box12117_11_gram30_run (by decide +kernel)

def box12117_11_gram26 : Tree 12 := .split 2 0x53b8a8b5 5 9 (-47885108687235) box12117_11_gram27 box12117_11_gram30
private theorem box12117_11_gram26_checked : box12117_11_gram26.checkToFrom row12117Orientation.signs (fun _ => false) box12117_11_gram25_left = true :=
  Tree.checkToFrom_split_eq box12117_11_gram26_run box12117_11_gram26_left_eq box12117_11_gram26_right_eq box12117_11_gram27_checked box12117_11_gram30_checked

private def box12117_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_11_gram25_right.bind (run row12117Orientation.signs 4 0xa7b5517375b9a8b5))).map Grid.toRows)
private def box12117_11_gram31_run0 : Option (Grid 12) := box12117_11_gram31_run0Rows.map Grid.ofRows
private theorem box12117_11_gram31_run0_eq : (box12117_11_gram25_right.bind (run row12117Orientation.signs 4 0xa7b5517375b9a8b5)) = box12117_11_gram31_run0 := by decide +kernel

private theorem box12117_11_gram31_run : box12117_11_gram25_right.bind (run row12117Orientation.signs 4 0xa7b5517375b9a8b5) = box12117_11_gram31_run0 :=
  box12117_11_gram31_run0_eq

private def box12117_11_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_11_gram31_run0 0 0 5 9 (-47885108687235) false).map Grid.toRows)
private def box12117_11_gram31_left : Option (Grid 12) := box12117_11_gram31_leftRows.map Grid.ofRows
private theorem box12117_11_gram31_left_eq : splitChild? row12117Orientation.signs box12117_11_gram31_run0 0 0 5 9 (-47885108687235) false = box12117_11_gram31_left := by decide +kernel

private def box12117_11_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_11_gram31_run0 0 0 5 9 (-47885108687235) true).map Grid.toRows)
private def box12117_11_gram31_right : Option (Grid 12) := box12117_11_gram31_rightRows.map Grid.ofRows
private theorem box12117_11_gram31_right_eq : splitChild? row12117Orientation.signs box12117_11_gram31_run0 0 0 5 9 (-47885108687235) true = box12117_11_gram31_right := by decide +kernel

private def box12117_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_11_gram31_left.bind (run row12117Orientation.signs 4 0xa976a7b5917575b9))).map Grid.toRows)
private def box12117_11_gram32_run0 : Option (Grid 12) := box12117_11_gram32_run0Rows.map Grid.ofRows
private theorem box12117_11_gram32_run0_eq : (box12117_11_gram31_left.bind (run row12117Orientation.signs 4 0xa976a7b5917575b9)) = box12117_11_gram32_run0 := by decide +kernel

private theorem box12117_11_gram32_run : box12117_11_gram31_left.bind (run row12117Orientation.signs 4 0xa976a7b5917575b9) = box12117_11_gram32_run0 :=
  box12117_11_gram32_run0_eq

private def box12117_11_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_11_gram32_run0 0 0 5 11 (-82083225437421) false).map Grid.toRows)
private def box12117_11_gram32_left : Option (Grid 12) := box12117_11_gram32_leftRows.map Grid.ofRows
private theorem box12117_11_gram32_left_eq : splitChild? row12117Orientation.signs box12117_11_gram32_run0 0 0 5 11 (-82083225437421) false = box12117_11_gram32_left := by decide +kernel

private def box12117_11_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_11_gram32_run0 0 0 5 11 (-82083225437421) true).map Grid.toRows)
private def box12117_11_gram32_right : Option (Grid 12) := box12117_11_gram32_rightRows.map Grid.ofRows
private theorem box12117_11_gram32_right_eq : splitChild? row12117Orientation.signs box12117_11_gram32_run0 0 0 5 11 (-82083225437421) true = box12117_11_gram32_right := by decide +kernel

private def box12117_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_11_gram32_left.bind (run row12117Orientation.signs 8 0xa94191a7a197a187a9b5a8b5a7b5a194))).map Grid.toRows)
private def box12117_11_gram33_run0 : Option (Grid 12) := box12117_11_gram33_run0Rows.map Grid.ofRows
private theorem box12117_11_gram33_run0_eq : (box12117_11_gram32_left.bind (run row12117Orientation.signs 8 0xa94191a7a197a187a9b5a8b5a7b5a194)) = box12117_11_gram33_run0 := by decide +kernel

private theorem box12117_11_gram33_run : box12117_11_gram32_left.bind (run row12117Orientation.signs 8 0xa94191a7a197a187a9b5a8b5a7b5a194) = box12117_11_gram33_run0 :=
  box12117_11_gram33_run0_eq

def box12117_11_gram33 : Tree 12 := .close 8 0xa94191a7a197a187a9b5a8b5a7b5a194
private theorem box12117_11_gram33_checked : box12117_11_gram33.checkToFrom row12117Orientation.signs (fun _ => false) box12117_11_gram32_left = true :=
  Tree.checkToFrom_close_eq box12117_11_gram33_run (by decide +kernel)

private def box12117_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_11_gram32_right.bind (run row12117Orientation.signs 12 0x917591a451a4517375b9a197a187a976a9b5a8b5a7b587b5))).map Grid.toRows)
private def box12117_11_gram34_run0 : Option (Grid 12) := box12117_11_gram34_run0Rows.map Grid.ofRows
private theorem box12117_11_gram34_run0_eq : (box12117_11_gram32_right.bind (run row12117Orientation.signs 12 0x917591a451a4517375b9a197a187a976a9b5a8b5a7b587b5)) = box12117_11_gram34_run0 := by decide +kernel

private theorem box12117_11_gram34_run : box12117_11_gram32_right.bind (run row12117Orientation.signs 12 0x917591a451a4517375b9a197a187a976a9b5a8b5a7b587b5) = box12117_11_gram34_run0 :=
  box12117_11_gram34_run0_eq

def box12117_11_gram34 : Tree 12 := .close 12 0x917591a451a4517375b9a197a187a976a9b5a8b5a7b587b5
private theorem box12117_11_gram34_checked : box12117_11_gram34.checkToFrom row12117Orientation.signs (fun _ => false) box12117_11_gram32_right = true :=
  Tree.checkToFrom_close_eq box12117_11_gram34_run (by decide +kernel)

def box12117_11_gram32 : Tree 12 := .split 4 0xa976a7b5917575b9 5 11 (-82083225437421) box12117_11_gram33 box12117_11_gram34
private theorem box12117_11_gram32_checked : box12117_11_gram32.checkToFrom row12117Orientation.signs (fun _ => false) box12117_11_gram31_left = true :=
  Tree.checkToFrom_split_eq box12117_11_gram32_run box12117_11_gram32_left_eq box12117_11_gram32_right_eq box12117_11_gram33_checked box12117_11_gram34_checked

private def box12117_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_11_gram31_right.bind (run row12117Orientation.signs 13 0xa197a987a187a9b5a7b58795a9759175a19475b97598a9859175))).map Grid.toRows)
private def box12117_11_gram35_run0 : Option (Grid 12) := box12117_11_gram35_run0Rows.map Grid.ofRows
private theorem box12117_11_gram35_run0_eq : (box12117_11_gram31_right.bind (run row12117Orientation.signs 13 0xa197a987a187a9b5a7b58795a9759175a19475b97598a9859175)) = box12117_11_gram35_run0 := by decide +kernel

private theorem box12117_11_gram35_run : box12117_11_gram31_right.bind (run row12117Orientation.signs 13 0xa197a987a187a9b5a7b58795a9759175a19475b97598a9859175) = box12117_11_gram35_run0 :=
  box12117_11_gram35_run0_eq

def box12117_11_gram35 : Tree 12 := .close 13 0xa197a987a187a9b5a7b58795a9759175a19475b97598a9859175
private theorem box12117_11_gram35_checked : box12117_11_gram35.checkToFrom row12117Orientation.signs (fun _ => false) box12117_11_gram31_right = true :=
  Tree.checkToFrom_close_eq box12117_11_gram35_run (by decide +kernel)

def box12117_11_gram31 : Tree 12 := .split 4 0xa7b5517375b9a8b5 5 9 (-47885108687235) box12117_11_gram32 box12117_11_gram35
private theorem box12117_11_gram31_checked : box12117_11_gram31.checkToFrom row12117Orientation.signs (fun _ => false) box12117_11_gram25_right = true :=
  Tree.checkToFrom_split_eq box12117_11_gram31_run box12117_11_gram31_left_eq box12117_11_gram31_right_eq box12117_11_gram32_checked box12117_11_gram35_checked

def box12117_11_gram25 : Tree 12 := .split 1 0x7596 5 11 (-93400676443885) box12117_11_gram26 box12117_11_gram31
private theorem box12117_11_gram25_checked : box12117_11_gram25.checkToFrom row12117Orientation.signs (fun _ => false) box12117_11_gram13_right = true :=
  Tree.checkToFrom_split_eq box12117_11_gram25_run box12117_11_gram25_left_eq box12117_11_gram25_right_eq box12117_11_gram26_checked box12117_11_gram31_checked

def box12117_11_gram13 : Tree 12 := .split 2 0x75b853b8 5 9 (-70274246969372) box12117_11_gram14 box12117_11_gram25
private theorem box12117_11_gram13_checked : box12117_11_gram13.checkToFrom row12117Orientation.signs (fun _ => false) box12117_11_gram12_left = true :=
  Tree.checkToFrom_split_eq box12117_11_gram13_run box12117_11_gram13_left_eq box12117_11_gram13_right_eq box12117_11_gram14_checked box12117_11_gram25_checked

private def box12117_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_11_gram12_right.bind (run row12117Orientation.signs 1 0x82b5))).map Grid.toRows)
private def box12117_11_gram36_run0 : Option (Grid 12) := box12117_11_gram36_run0Rows.map Grid.ofRows
private theorem box12117_11_gram36_run0_eq : (box12117_11_gram12_right.bind (run row12117Orientation.signs 1 0x82b5)) = box12117_11_gram36_run0 := by decide +kernel

private theorem box12117_11_gram36_run : box12117_11_gram12_right.bind (run row12117Orientation.signs 1 0x82b5) = box12117_11_gram36_run0 :=
  box12117_11_gram36_run0_eq

private def box12117_11_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_11_gram36_run0 0 0 5 9 (-70274246969372) false).map Grid.toRows)
private def box12117_11_gram36_left : Option (Grid 12) := box12117_11_gram36_leftRows.map Grid.ofRows
private theorem box12117_11_gram36_left_eq : splitChild? row12117Orientation.signs box12117_11_gram36_run0 0 0 5 9 (-70274246969372) false = box12117_11_gram36_left := by decide +kernel

private def box12117_11_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_11_gram36_run0 0 0 5 9 (-70274246969372) true).map Grid.toRows)
private def box12117_11_gram36_right : Option (Grid 12) := box12117_11_gram36_rightRows.map Grid.ofRows
private theorem box12117_11_gram36_right_eq : splitChild? row12117Orientation.signs box12117_11_gram36_run0 0 0 5 9 (-70274246969372) true = box12117_11_gram36_right := by decide +kernel

private theorem box12117_11_gram37_run : box12117_11_gram36_left.bind (run row12117Orientation.signs 0 0x0) = box12117_11_gram36_left :=
  run_from_zero row12117Orientation.signs 0 box12117_11_gram36_left

private def box12117_11_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_11_gram36_left 0 0 5 11 (-48130872418027) false).map Grid.toRows)
private def box12117_11_gram37_left : Option (Grid 12) := box12117_11_gram37_leftRows.map Grid.ofRows
private theorem box12117_11_gram37_left_eq : splitChild? row12117Orientation.signs box12117_11_gram36_left 0 0 5 11 (-48130872418027) false = box12117_11_gram37_left := by decide +kernel

private def box12117_11_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_11_gram36_left 0 0 5 11 (-48130872418027) true).map Grid.toRows)
private def box12117_11_gram37_right : Option (Grid 12) := box12117_11_gram37_rightRows.map Grid.ofRows
private theorem box12117_11_gram37_right_eq : splitChild? row12117Orientation.signs box12117_11_gram36_left 0 0 5 11 (-48130872418027) true = box12117_11_gram37_right := by decide +kernel

private def box12117_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_11_gram37_left.bind (run row12117Orientation.signs 2 0x65b9b495))).map Grid.toRows)
private def box12117_11_gram38_run0 : Option (Grid 12) := box12117_11_gram38_run0Rows.map Grid.ofRows
private theorem box12117_11_gram38_run0_eq : (box12117_11_gram37_left.bind (run row12117Orientation.signs 2 0x65b9b495)) = box12117_11_gram38_run0 := by decide +kernel

private theorem box12117_11_gram38_run : box12117_11_gram37_left.bind (run row12117Orientation.signs 2 0x65b9b495) = box12117_11_gram38_run0 :=
  box12117_11_gram38_run0_eq

private def box12117_11_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_11_gram38_run0 0 0 5 9 (-92663385251509) false).map Grid.toRows)
private def box12117_11_gram38_left : Option (Grid 12) := box12117_11_gram38_leftRows.map Grid.ofRows
private theorem box12117_11_gram38_left_eq : splitChild? row12117Orientation.signs box12117_11_gram38_run0 0 0 5 9 (-92663385251509) false = box12117_11_gram38_left := by decide +kernel

private def box12117_11_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_11_gram38_run0 0 0 5 9 (-92663385251509) true).map Grid.toRows)
private def box12117_11_gram38_right : Option (Grid 12) := box12117_11_gram38_rightRows.map Grid.ofRows
private theorem box12117_11_gram38_right_eq : splitChild? row12117Orientation.signs box12117_11_gram38_run0 0 0 5 9 (-92663385251509) true = box12117_11_gram38_right := by decide +kernel

private def box12117_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_11_gram38_left.bind (run row12117Orientation.signs 32 0x3120217661a4619491746152519891a45174a197519791a4a19791a4a19791a451a4a19791a4a19791a4a19791a45497a197a7b572b575b974b97596a9b5b495))).map Grid.toRows)
private def box12117_11_gram39_run0 : Option (Grid 12) := box12117_11_gram39_run0Rows.map Grid.ofRows
private theorem box12117_11_gram39_run0_eq : (box12117_11_gram38_left.bind (run row12117Orientation.signs 32 0x3120217661a4619491746152519891a45174a197519791a4a19791a4a19791a451a4a19791a4a19791a4a19791a45497a197a7b572b575b974b97596a9b5b495)) = box12117_11_gram39_run0 := by decide +kernel

private theorem box12117_11_gram39_run : box12117_11_gram38_left.bind (run row12117Orientation.signs 32 0x3120217661a4619491746152519891a45174a197519791a4a19791a4a19791a451a4a19791a4a19791a4a19791a45497a197a7b572b575b974b97596a9b5b495) = box12117_11_gram39_run0 :=
  box12117_11_gram39_run0_eq

def box12117_11_gram39 : Tree 12 := .close 32 0x3120217661a4619491746152519891a45174a197519791a4a19791a4a19791a451a4a19791a4a19791a4a19791a45497a197a7b572b575b974b97596a9b5b495
private theorem box12117_11_gram39_checked : box12117_11_gram39.checkToFrom row12117Orientation.signs (fun _ => false) box12117_11_gram38_left = true :=
  Tree.checkToFrom_close_eq box12117_11_gram39_run (by decide +kernel)

private def box12117_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_11_gram38_right.bind (run row12117Orientation.signs 6 0xb1979175517375b953b87596))).map Grid.toRows)
private def box12117_11_gram40_run0 : Option (Grid 12) := box12117_11_gram40_run0Rows.map Grid.ofRows
private theorem box12117_11_gram40_run0_eq : (box12117_11_gram38_right.bind (run row12117Orientation.signs 6 0xb1979175517375b953b87596)) = box12117_11_gram40_run0 := by decide +kernel

private theorem box12117_11_gram40_run : box12117_11_gram38_right.bind (run row12117Orientation.signs 6 0xb1979175517375b953b87596) = box12117_11_gram40_run0 :=
  box12117_11_gram40_run0_eq

private def box12117_11_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_11_gram40_run0 0 0 5 11 (-59448323424492) false).map Grid.toRows)
private def box12117_11_gram40_left : Option (Grid 12) := box12117_11_gram40_leftRows.map Grid.ofRows
private theorem box12117_11_gram40_left_eq : splitChild? row12117Orientation.signs box12117_11_gram40_run0 0 0 5 11 (-59448323424492) false = box12117_11_gram40_left := by decide +kernel

private def box12117_11_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_11_gram40_run0 0 0 5 11 (-59448323424492) true).map Grid.toRows)
private def box12117_11_gram40_right : Option (Grid 12) := box12117_11_gram40_rightRows.map Grid.ofRows
private theorem box12117_11_gram40_right_eq : splitChild? row12117Orientation.signs box12117_11_gram40_run0 0 0 5 11 (-59448323424492) true = box12117_11_gram40_right := by decide +kernel

private def box12117_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_11_gram40_left.bind (run row12117Orientation.signs 8 0xa197a9b591a4a194a197a976a9b5a7b5))).map Grid.toRows)
private def box12117_11_gram41_run0 : Option (Grid 12) := box12117_11_gram41_run0Rows.map Grid.ofRows
private theorem box12117_11_gram41_run0_eq : (box12117_11_gram40_left.bind (run row12117Orientation.signs 8 0xa197a9b591a4a194a197a976a9b5a7b5)) = box12117_11_gram41_run0 := by decide +kernel

private theorem box12117_11_gram41_run : box12117_11_gram40_left.bind (run row12117Orientation.signs 8 0xa197a9b591a4a194a197a976a9b5a7b5) = box12117_11_gram41_run0 :=
  box12117_11_gram41_run0_eq

def box12117_11_gram41 : Tree 12 := .close 8 0xa197a9b591a4a194a197a976a9b5a7b5
private theorem box12117_11_gram41_checked : box12117_11_gram41.checkToFrom row12117Orientation.signs (fun _ => false) box12117_11_gram40_left = true :=
  Tree.checkToFrom_close_eq box12117_11_gram41_run (by decide +kernel)

private def box12117_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_11_gram40_right.bind (run row12117Orientation.signs 11 0xb197b1759175b1a491a451a4a19475b9a197a9b5a7b5))).map Grid.toRows)
private def box12117_11_gram42_run0 : Option (Grid 12) := box12117_11_gram42_run0Rows.map Grid.ofRows
private theorem box12117_11_gram42_run0_eq : (box12117_11_gram40_right.bind (run row12117Orientation.signs 11 0xb197b1759175b1a491a451a4a19475b9a197a9b5a7b5)) = box12117_11_gram42_run0 := by decide +kernel

private theorem box12117_11_gram42_run : box12117_11_gram40_right.bind (run row12117Orientation.signs 11 0xb197b1759175b1a491a451a4a19475b9a197a9b5a7b5) = box12117_11_gram42_run0 :=
  box12117_11_gram42_run0_eq

def box12117_11_gram42 : Tree 12 := .close 11 0xb197b1759175b1a491a451a4a19475b9a197a9b5a7b5
private theorem box12117_11_gram42_checked : box12117_11_gram42.checkToFrom row12117Orientation.signs (fun _ => false) box12117_11_gram40_right = true :=
  Tree.checkToFrom_close_eq box12117_11_gram42_run (by decide +kernel)

def box12117_11_gram40 : Tree 12 := .split 6 0xb1979175517375b953b87596 5 11 (-59448323424492) box12117_11_gram41 box12117_11_gram42
private theorem box12117_11_gram40_checked : box12117_11_gram40.checkToFrom row12117Orientation.signs (fun _ => false) box12117_11_gram38_right = true :=
  Tree.checkToFrom_split_eq box12117_11_gram40_run box12117_11_gram40_left_eq box12117_11_gram40_right_eq box12117_11_gram41_checked box12117_11_gram42_checked

def box12117_11_gram38 : Tree 12 := .split 2 0x65b9b495 5 9 (-92663385251509) box12117_11_gram39 box12117_11_gram40
private theorem box12117_11_gram38_checked : box12117_11_gram38.checkToFrom row12117Orientation.signs (fun _ => false) box12117_11_gram37_left = true :=
  Tree.checkToFrom_split_eq box12117_11_gram38_run box12117_11_gram38_left_eq box12117_11_gram38_right_eq box12117_11_gram39_checked box12117_11_gram40_checked

private def box12117_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_11_gram37_right.bind (run row12117Orientation.signs 11 0x429692b5927672b5729575b974a67596928565b982b5))).map Grid.toRows)
private def box12117_11_gram43_run0 : Option (Grid 12) := box12117_11_gram43_run0Rows.map Grid.ofRows
private theorem box12117_11_gram43_run0_eq : (box12117_11_gram37_right.bind (run row12117Orientation.signs 11 0x429692b5927672b5729575b974a67596928565b982b5)) = box12117_11_gram43_run0 := by decide +kernel

private theorem box12117_11_gram43_run : box12117_11_gram37_right.bind (run row12117Orientation.signs 11 0x429692b5927672b5729575b974a67596928565b982b5) = box12117_11_gram43_run0 :=
  box12117_11_gram43_run0_eq

private def box12117_11_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_11_gram43_run0 0 0 5 9 (-92663385251509) false).map Grid.toRows)
private def box12117_11_gram43_left : Option (Grid 12) := box12117_11_gram43_leftRows.map Grid.ofRows
private theorem box12117_11_gram43_left_eq : splitChild? row12117Orientation.signs box12117_11_gram43_run0 0 0 5 9 (-92663385251509) false = box12117_11_gram43_left := by decide +kernel

private def box12117_11_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_11_gram43_run0 0 0 5 9 (-92663385251509) true).map Grid.toRows)
private def box12117_11_gram43_right : Option (Grid 12) := box12117_11_gram43_rightRows.map Grid.ofRows
private theorem box12117_11_gram43_right_eq : splitChild? row12117Orientation.signs box12117_11_gram43_run0 0 0 5 9 (-92663385251509) true = box12117_11_gram43_right := by decide +kernel

private def box12117_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_11_gram43_left.bind (run row12117Orientation.signs 20 0x754151b75197b1a451a4a194b197a197917591a45497a1975173a7b975b974b9b4a953b8a796a9b5))).map Grid.toRows)
private def box12117_11_gram44_run0 : Option (Grid 12) := box12117_11_gram44_run0Rows.map Grid.ofRows
private theorem box12117_11_gram44_run0_eq : (box12117_11_gram43_left.bind (run row12117Orientation.signs 20 0x754151b75197b1a451a4a194b197a197917591a45497a1975173a7b975b974b9b4a953b8a796a9b5)) = box12117_11_gram44_run0 := by decide +kernel

private theorem box12117_11_gram44_run : box12117_11_gram43_left.bind (run row12117Orientation.signs 20 0x754151b75197b1a451a4a194b197a197917591a45497a1975173a7b975b974b9b4a953b8a796a9b5) = box12117_11_gram44_run0 :=
  box12117_11_gram44_run0_eq

def box12117_11_gram44 : Tree 12 := .close 20 0x754151b75197b1a451a4a194b197a197917591a45497a1975173a7b975b974b9b4a953b8a796a9b5
private theorem box12117_11_gram44_checked : box12117_11_gram44.checkToFrom row12117Orientation.signs (fun _ => false) box12117_11_gram43_left = true :=
  Tree.checkToFrom_close_eq box12117_11_gram44_run (by decide +kernel)

private def box12117_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_11_gram43_right.bind (run row12117Orientation.signs 32 0x604260324271407174514251705140517541753172312130321042b951972197927672959175517353b250626052603221305120321075b965b954b9b4a921977296a9b592b5))).map Grid.toRows)
private def box12117_11_gram45_run0 : Option (Grid 12) := box12117_11_gram45_run0Rows.map Grid.ofRows
private theorem box12117_11_gram45_run0_eq : (box12117_11_gram43_right.bind (run row12117Orientation.signs 32 0x604260324271407174514251705140517541753172312130321042b951972197927672959175517353b250626052603221305120321075b965b954b9b4a921977296a9b592b5)) = box12117_11_gram45_run0 := by decide +kernel

private def box12117_11_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_11_gram45_run0.bind (run row12117Orientation.signs 3 0x604260324271))).map Grid.toRows)
private def box12117_11_gram45_run32 : Option (Grid 12) := box12117_11_gram45_run32Rows.map Grid.ofRows
private theorem box12117_11_gram45_run32_eq : (box12117_11_gram45_run0.bind (run row12117Orientation.signs 3 0x604260324271)) = box12117_11_gram45_run32 := by decide +kernel

private theorem box12117_11_gram45_run : box12117_11_gram43_right.bind (run row12117Orientation.signs 35 0x604260324271407174514251705140517541753172312130321042b951972197927672959175517353b250626052603221305120321075b965b954b9b4a921977296a9b592b5) = box12117_11_gram45_run32 :=
  run_from_eq row12117Orientation.signs 32 3 0x604260324271407174514251705140517541753172312130321042b951972197927672959175517353b250626052603221305120321075b965b954b9b4a921977296a9b592b5 box12117_11_gram45_run0_eq (box12117_11_gram45_run32_eq)

def box12117_11_gram45 : Tree 12 := .close 35 0x604260324271407174514251705140517541753172312130321042b951972197927672959175517353b250626052603221305120321075b965b954b9b4a921977296a9b592b5
private theorem box12117_11_gram45_checked : box12117_11_gram45.checkToFrom row12117Orientation.signs (fun _ => false) box12117_11_gram43_right = true :=
  Tree.checkToFrom_close_eq box12117_11_gram45_run (by decide +kernel)

def box12117_11_gram43 : Tree 12 := .split 11 0x429692b5927672b5729575b974a67596928565b982b5 5 9 (-92663385251509) box12117_11_gram44 box12117_11_gram45
private theorem box12117_11_gram43_checked : box12117_11_gram43.checkToFrom row12117Orientation.signs (fun _ => false) box12117_11_gram37_right = true :=
  Tree.checkToFrom_split_eq box12117_11_gram43_run box12117_11_gram43_left_eq box12117_11_gram43_right_eq box12117_11_gram44_checked box12117_11_gram45_checked

def box12117_11_gram37 : Tree 12 := .split 0 0x0 5 11 (-48130872418027) box12117_11_gram38 box12117_11_gram43
private theorem box12117_11_gram37_checked : box12117_11_gram37.checkToFrom row12117Orientation.signs (fun _ => false) box12117_11_gram36_left = true :=
  Tree.checkToFrom_split_eq box12117_11_gram37_run box12117_11_gram37_left_eq box12117_11_gram37_right_eq box12117_11_gram38_checked box12117_11_gram43_checked

private def box12117_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_11_gram36_right.bind (run row12117Orientation.signs 32 0x75417431432142b9b4a88497549751972197b27692767295719574914391957193719341723121305120321021977195917551b2213051203210219792767295b175b1a4a164517353b261322130321075b9619721979587927687957295917521305120321075b921979587429692b587957295b197927672959175517375b9759665b975989285))).map Grid.toRows)
private def box12117_11_gram46_run0 : Option (Grid 12) := box12117_11_gram46_run0Rows.map Grid.ofRows
private theorem box12117_11_gram46_run0_eq : (box12117_11_gram36_right.bind (run row12117Orientation.signs 32 0x75417431432142b9b4a88497549751972197b27692767295719574914391957193719341723121305120321021977195917551b2213051203210219792767295b175b1a4a164517353b261322130321075b9619721979587927687957295917521305120321075b921979587429692b587957295b197927672959175517375b9759665b975989285)) = box12117_11_gram46_run0 := by decide +kernel

private def box12117_11_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_11_gram46_run0.bind (run row12117Orientation.signs 32 0x75417431432142b9b4a88497549751972197b27692767295719574914391957193719341723121305120321021977195917551b2213051203210219792767295b175b1a4a1645173))).map Grid.toRows)
private def box12117_11_gram46_run32 : Option (Grid 12) := box12117_11_gram46_run32Rows.map Grid.ofRows
private theorem box12117_11_gram46_run32_eq : (box12117_11_gram46_run0.bind (run row12117Orientation.signs 32 0x75417431432142b9b4a88497549751972197b27692767295719574914391957193719341723121305120321021977195917551b2213051203210219792767295b175b1a4a1645173)) = box12117_11_gram46_run32 := by decide +kernel

private def box12117_11_gram46_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_11_gram46_run32.bind (run row12117Orientation.signs 4 0x75417431432142b9))).map Grid.toRows)
private def box12117_11_gram46_run64 : Option (Grid 12) := box12117_11_gram46_run64Rows.map Grid.ofRows
private theorem box12117_11_gram46_run64_eq : (box12117_11_gram46_run32.bind (run row12117Orientation.signs 4 0x75417431432142b9)) = box12117_11_gram46_run64 := by decide +kernel

private theorem box12117_11_gram46_run : box12117_11_gram36_right.bind (run row12117Orientation.signs 68 0x75417431432142b9b4a88497549751972197b27692767295719574914391957193719341723121305120321021977195917551b2213051203210219792767295b175b1a4a164517353b261322130321075b9619721979587927687957295917521305120321075b921979587429692b587957295b197927672959175517375b9759665b975989285) = box12117_11_gram46_run64 :=
  run_from_eq row12117Orientation.signs 32 36 0x75417431432142b9b4a88497549751972197b27692767295719574914391957193719341723121305120321021977195917551b2213051203210219792767295b175b1a4a164517353b261322130321075b9619721979587927687957295917521305120321075b921979587429692b587957295b197927672959175517375b9759665b975989285 box12117_11_gram46_run0_eq (run_from_eq row12117Orientation.signs 32 4 0x75417431432142b9b4a88497549751972197b27692767295719574914391957193719341723121305120321021977195917551b2213051203210219792767295b175b1a4a1645173 box12117_11_gram46_run32_eq (box12117_11_gram46_run64_eq))

def box12117_11_gram46 : Tree 12 := .close 68 0x75417431432142b9b4a88497549751972197b27692767295719574914391957193719341723121305120321021977195917551b2213051203210219792767295b175b1a4a164517353b261322130321075b9619721979587927687957295917521305120321075b921979587429692b587957295b197927672959175517375b9759665b975989285
private theorem box12117_11_gram46_checked : box12117_11_gram46.checkToFrom row12117Orientation.signs (fun _ => false) box12117_11_gram36_right = true :=
  Tree.checkToFrom_close_eq box12117_11_gram46_run (by decide +kernel)

def box12117_11_gram36 : Tree 12 := .split 1 0x82b5 5 9 (-70274246969372) box12117_11_gram37 box12117_11_gram46
private theorem box12117_11_gram36_checked : box12117_11_gram36.checkToFrom row12117Orientation.signs (fun _ => false) box12117_11_gram12_right = true :=
  Tree.checkToFrom_split_eq box12117_11_gram36_run box12117_11_gram36_left_eq box12117_11_gram36_right_eq box12117_11_gram37_checked box12117_11_gram46_checked

def box12117_11_gram12 : Tree 12 := .split 0 0x0 5 11 (-70765774430956) box12117_11_gram13 box12117_11_gram36
private theorem box12117_11_gram12_checked : box12117_11_gram12.checkToFrom row12117Orientation.signs (fun _ => false) box12117_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box12117_11_gram12_run box12117_11_gram12_left_eq box12117_11_gram12_right_eq box12117_11_gram13_checked box12117_11_gram36_checked

def box12117_11_gram4 : Tree 12 := .split 0 0x0 5 9 (-115052523533645) box12117_11_gram5 box12117_11_gram12
private theorem box12117_11_gram4_checked : box12117_11_gram4.checkToFrom row12117Orientation.signs (fun _ => false) box12117_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box12117_11_gram4_run box12117_11_gram4_left_eq box12117_11_gram4_right_eq box12117_11_gram5_checked box12117_11_gram12_checked

def box12117_11_gram0 : Tree 12 := .split 19 0x21303210213032108173213087b33210a7b863b76197b3877496a964b0834031213051203210 5 11 (-116035578456813) box12117_11_gram1 box12117_11_gram4
private theorem box12117_11_gram0_checked : box12117_11_gram0.checkToFrom row12117Orientation.signs (fun _ => false) box12117_11_start = true :=
  Tree.checkToFrom_split_eq box12117_11_gram0_run box12117_11_gram0_left_eq box12117_11_gram0_right_eq box12117_11_gram1_checked box12117_11_gram4_checked

def box12117_11 : CoherenceTree 12 := .box box12117_11_gram0

theorem box12117_11_checked : box12117_11.withAngles row12117Pattern row12117Orientation.signs row12117Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12117Pattern) (s := row12117Orientation.signs) (cuts := row12117Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box12117_11_gram0)
    box12117_11_start_eq box12117_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
