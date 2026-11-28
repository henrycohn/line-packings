module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12117Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12117Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12117 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12117_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12117Pattern row12117Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box12117_10_start : Option (Grid 12) := box12117_10_startRows.map Grid.ofRows
private theorem box12117_10_start_eq : (some (angleStart row12117Pattern row12117Cuts (207482242207841, 207851678114774))) = box12117_10_start := by decide +kernel

private def box12117_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_10_start.bind (run row12117Orientation.signs 15 0x81732130321063b774a687b3a7b86197b3877496a96487b3b08340312130))).map Grid.toRows)
private def box12117_10_gram0_run0 : Option (Grid 12) := box12117_10_gram0_run0Rows.map Grid.ofRows
private theorem box12117_10_gram0_run0_eq : (box12117_10_start.bind (run row12117Orientation.signs 15 0x81732130321063b774a687b3a7b86197b3877496a96487b3b08340312130)) = box12117_10_gram0_run0 := by decide +kernel

private theorem box12117_10_gram0_run : box12117_10_start.bind (run row12117Orientation.signs 15 0x81732130321063b774a687b3a7b86197b3877496a96487b3b08340312130) = box12117_10_gram0_run0 :=
  box12117_10_gram0_run0_eq

private def box12117_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_10_gram0_run0 0 0 5 11 (-115718660397455) false).map Grid.toRows)
private def box12117_10_gram0_left : Option (Grid 12) := box12117_10_gram0_leftRows.map Grid.ofRows
private theorem box12117_10_gram0_left_eq : splitChild? row12117Orientation.signs box12117_10_gram0_run0 0 0 5 11 (-115718660397455) false = box12117_10_gram0_left := by decide +kernel

private def box12117_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_10_gram0_run0 0 0 5 11 (-115718660397455) true).map Grid.toRows)
private def box12117_10_gram0_right : Option (Grid 12) := box12117_10_gram0_rightRows.map Grid.ofRows
private theorem box12117_10_gram0_right_eq : splitChild? row12117Orientation.signs box12117_10_gram0_run0 0 0 5 11 (-115718660397455) true = box12117_10_gram0_right := by decide +kernel

private def box12117_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_10_gram0_left.bind (run row12117Orientation.signs 17 0x82b587b3a7b875b872b8b5a8b387a8b582b554ba87b995b853b8b5a8a8b5b8a5b495))).map Grid.toRows)
private def box12117_10_gram1_run0 : Option (Grid 12) := box12117_10_gram1_run0Rows.map Grid.ofRows
private theorem box12117_10_gram1_run0_eq : (box12117_10_gram0_left.bind (run row12117Orientation.signs 17 0x82b587b3a7b875b872b8b5a8b387a8b582b554ba87b995b853b8b5a8a8b5b8a5b495)) = box12117_10_gram1_run0 := by decide +kernel

private theorem box12117_10_gram1_run : box12117_10_gram0_left.bind (run row12117Orientation.signs 17 0x82b587b3a7b875b872b8b5a8b387a8b582b554ba87b995b853b8b5a8a8b5b8a5b495) = box12117_10_gram1_run0 :=
  box12117_10_gram1_run0_eq

private def box12117_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_10_gram1_run0 0 0 5 9 (-60862812239601) false).map Grid.toRows)
private def box12117_10_gram1_left : Option (Grid 12) := box12117_10_gram1_leftRows.map Grid.ofRows
private theorem box12117_10_gram1_left_eq : splitChild? row12117Orientation.signs box12117_10_gram1_run0 0 0 5 9 (-60862812239601) false = box12117_10_gram1_left := by decide +kernel

private def box12117_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_10_gram1_run0 0 0 5 9 (-60862812239601) true).map Grid.toRows)
private def box12117_10_gram1_right : Option (Grid 12) := box12117_10_gram1_rightRows.map Grid.ofRows
private theorem box12117_10_gram1_right_eq : splitChild? row12117Orientation.signs box12117_10_gram1_run0 0 0 5 9 (-60862812239601) true = box12117_10_gram1_right := by decide +kernel

private def box12117_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_10_gram1_left.bind (run row12117Orientation.signs 29 0xb0855064b05460544031431050b8b5a843a6a8b5b054403154baa3b850b8b5a843a6a8b5a3b8b5a8a8b563b7b596b37265b9729692b5b4953285))).map Grid.toRows)
private def box12117_10_gram2_run0 : Option (Grid 12) := box12117_10_gram2_run0Rows.map Grid.ofRows
private theorem box12117_10_gram2_run0_eq : (box12117_10_gram1_left.bind (run row12117Orientation.signs 29 0xb0855064b05460544031431050b8b5a843a6a8b5b054403154baa3b850b8b5a843a6a8b5a3b8b5a8a8b563b7b596b37265b9729692b5b4953285)) = box12117_10_gram2_run0 := by decide +kernel

private theorem box12117_10_gram2_run : box12117_10_gram1_left.bind (run row12117Orientation.signs 29 0xb0855064b05460544031431050b8b5a843a6a8b5b054403154baa3b850b8b5a843a6a8b5a3b8b5a8a8b563b7b596b37265b9729692b5b4953285) = box12117_10_gram2_run0 :=
  box12117_10_gram2_run0_eq

def box12117_10_gram2 : Tree 12 := .close 29 0xb0855064b05460544031431050b8b5a843a6a8b5b054403154baa3b850b8b5a843a6a8b5a3b8b5a8a8b563b7b596b37265b9729692b5b4953285
private theorem box12117_10_gram2_checked : box12117_10_gram2.checkToFrom row12117Orientation.signs (fun _ => false) box12117_10_gram1_left = true :=
  Tree.checkToFrom_close_eq box12117_10_gram2_run (by decide +kernel)

private def box12117_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_10_gram1_right.bind (run row12117Orientation.signs 2 0x65b97596))).map Grid.toRows)
private def box12117_10_gram3_run0 : Option (Grid 12) := box12117_10_gram3_run0Rows.map Grid.ofRows
private theorem box12117_10_gram3_run0_eq : (box12117_10_gram1_right.bind (run row12117Orientation.signs 2 0x65b97596)) = box12117_10_gram3_run0 := by decide +kernel

private theorem box12117_10_gram3_run : box12117_10_gram1_right.bind (run row12117Orientation.signs 2 0x65b97596) = box12117_10_gram3_run0 :=
  box12117_10_gram3_run0_eq

private def box12117_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_10_gram3_run0 0 0 5 11 (-138193081557341) false).map Grid.toRows)
private def box12117_10_gram3_left : Option (Grid 12) := box12117_10_gram3_leftRows.map Grid.ofRows
private theorem box12117_10_gram3_left_eq : splitChild? row12117Orientation.signs box12117_10_gram3_run0 0 0 5 11 (-138193081557341) false = box12117_10_gram3_left := by decide +kernel

private def box12117_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_10_gram3_run0 0 0 5 11 (-138193081557341) true).map Grid.toRows)
private def box12117_10_gram3_right : Option (Grid 12) := box12117_10_gram3_rightRows.map Grid.ofRows
private theorem box12117_10_gram3_right_eq : splitChild? row12117Orientation.signs box12117_10_gram3_run0 0 0 5 11 (-138193081557341) true = box12117_10_gram3_right := by decide +kernel

private def box12117_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_10_gram3_left.bind (run row12117Orientation.signs 1 0xb8a5))).map Grid.toRows)
private def box12117_10_gram4_run0 : Option (Grid 12) := box12117_10_gram4_run0Rows.map Grid.ofRows
private theorem box12117_10_gram4_run0_eq : (box12117_10_gram3_left.bind (run row12117Orientation.signs 1 0xb8a5)) = box12117_10_gram4_run0 := by decide +kernel

private theorem box12117_10_gram4_run : box12117_10_gram3_left.bind (run row12117Orientation.signs 1 0xb8a5) = box12117_10_gram4_run0 :=
  box12117_10_gram4_run0_eq

def box12117_10_gram4 : Tree 12 := .close 1 0xb8a5
private theorem box12117_10_gram4_checked : box12117_10_gram4.checkToFrom row12117Orientation.signs (fun _ => false) box12117_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box12117_10_gram4_run (by decide +kernel)

private def box12117_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_10_gram3_right.bind (run row12117Orientation.signs 32 0x6031632121306120321061a46194605421534051a197519791a451a4a197a187a8b5a7b5a98591a451322130a9b850b8b5a8a187a8b5a7b5a9853285b5a8a8b582b5))).map Grid.toRows)
private def box12117_10_gram5_run0 : Option (Grid 12) := box12117_10_gram5_run0Rows.map Grid.ofRows
private theorem box12117_10_gram5_run0_eq : (box12117_10_gram3_right.bind (run row12117Orientation.signs 32 0x6031632121306120321061a46194605421534051a197519791a451a4a197a187a8b5a7b5a98591a451322130a9b850b8b5a8a187a8b5a7b5a9853285b5a8a8b582b5)) = box12117_10_gram5_run0 := by decide +kernel

private def box12117_10_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_10_gram5_run0.bind (run row12117Orientation.signs 1 0x6031))).map Grid.toRows)
private def box12117_10_gram5_run32 : Option (Grid 12) := box12117_10_gram5_run32Rows.map Grid.ofRows
private theorem box12117_10_gram5_run32_eq : (box12117_10_gram5_run0.bind (run row12117Orientation.signs 1 0x6031)) = box12117_10_gram5_run32 := by decide +kernel

private theorem box12117_10_gram5_run : box12117_10_gram3_right.bind (run row12117Orientation.signs 33 0x6031632121306120321061a46194605421534051a197519791a451a4a197a187a8b5a7b5a98591a451322130a9b850b8b5a8a187a8b5a7b5a9853285b5a8a8b582b5) = box12117_10_gram5_run32 :=
  run_from_eq row12117Orientation.signs 32 1 0x6031632121306120321061a46194605421534051a197519791a451a4a197a187a8b5a7b5a98591a451322130a9b850b8b5a8a187a8b5a7b5a9853285b5a8a8b582b5 box12117_10_gram5_run0_eq (box12117_10_gram5_run32_eq)

def box12117_10_gram5 : Tree 12 := .close 33 0x6031632121306120321061a46194605421534051a197519791a451a4a197a187a8b5a7b5a98591a451322130a9b850b8b5a8a187a8b5a7b5a9853285b5a8a8b582b5
private theorem box12117_10_gram5_checked : box12117_10_gram5.checkToFrom row12117Orientation.signs (fun _ => false) box12117_10_gram3_right = true :=
  Tree.checkToFrom_close_eq box12117_10_gram5_run (by decide +kernel)

def box12117_10_gram3 : Tree 12 := .split 2 0x65b97596 5 11 (-138193081557341) box12117_10_gram4 box12117_10_gram5
private theorem box12117_10_gram3_checked : box12117_10_gram3.checkToFrom row12117Orientation.signs (fun _ => false) box12117_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box12117_10_gram3_run box12117_10_gram3_left_eq box12117_10_gram3_right_eq box12117_10_gram4_checked box12117_10_gram5_checked

def box12117_10_gram1 : Tree 12 := .split 17 0x82b587b3a7b875b872b8b5a8b387a8b582b554ba87b995b853b8b5a8a8b5b8a5b495 5 9 (-60862812239601) box12117_10_gram2 box12117_10_gram3
private theorem box12117_10_gram1_checked : box12117_10_gram1.checkToFrom row12117Orientation.signs (fun _ => false) box12117_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box12117_10_gram1_run box12117_10_gram1_left_eq box12117_10_gram1_right_eq box12117_10_gram2_checked box12117_10_gram3_checked

private theorem box12117_10_gram6_run : box12117_10_gram0_right.bind (run row12117Orientation.signs 0 0x0) = box12117_10_gram0_right :=
  run_from_zero row12117Orientation.signs 0 box12117_10_gram0_right

private def box12117_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_10_gram0_right 0 0 5 9 (-114965182942013) false).map Grid.toRows)
private def box12117_10_gram6_left : Option (Grid 12) := box12117_10_gram6_leftRows.map Grid.ofRows
private theorem box12117_10_gram6_left_eq : splitChild? row12117Orientation.signs box12117_10_gram0_right 0 0 5 9 (-114965182942013) false = box12117_10_gram6_left := by decide +kernel

private def box12117_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_10_gram0_right 0 0 5 9 (-114965182942013) true).map Grid.toRows)
private def box12117_10_gram6_right : Option (Grid 12) := box12117_10_gram6_rightRows.map Grid.ofRows
private theorem box12117_10_gram6_right_eq : splitChild? row12117Orientation.signs box12117_10_gram0_right 0 0 5 9 (-114965182942013) true = box12117_10_gram6_right := by decide +kernel

private theorem box12117_10_gram7_run : box12117_10_gram6_left.bind (run row12117Orientation.signs 0 0x0) = box12117_10_gram6_left :=
  run_from_zero row12117Orientation.signs 0 box12117_10_gram6_left

private def box12117_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_10_gram6_left 0 0 5 11 (-70062189630853) false).map Grid.toRows)
private def box12117_10_gram7_left : Option (Grid 12) := box12117_10_gram7_leftRows.map Grid.ofRows
private theorem box12117_10_gram7_left_eq : splitChild? row12117Orientation.signs box12117_10_gram6_left 0 0 5 11 (-70062189630853) false = box12117_10_gram7_left := by decide +kernel

private def box12117_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_10_gram6_left 0 0 5 11 (-70062189630853) true).map Grid.toRows)
private def box12117_10_gram7_right : Option (Grid 12) := box12117_10_gram7_rightRows.map Grid.ofRows
private theorem box12117_10_gram7_right_eq : splitChild? row12117Orientation.signs box12117_10_gram6_left 0 0 5 11 (-70062189630853) true = box12117_10_gram7_right := by decide +kernel

private def box12117_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_10_gram7_left.bind (run row12117Orientation.signs 10 0x3120219772969174725454ba75b974b992b5b495))).map Grid.toRows)
private def box12117_10_gram8_run0 : Option (Grid 12) := box12117_10_gram8_run0Rows.map Grid.ofRows
private theorem box12117_10_gram8_run0_eq : (box12117_10_gram7_left.bind (run row12117Orientation.signs 10 0x3120219772969174725454ba75b974b992b5b495)) = box12117_10_gram8_run0 := by decide +kernel

private theorem box12117_10_gram8_run : box12117_10_gram7_left.bind (run row12117Orientation.signs 10 0x3120219772969174725454ba75b974b992b5b495) = box12117_10_gram8_run0 :=
  box12117_10_gram8_run0_eq

def box12117_10_gram8 : Tree 12 := .close 10 0x3120219772969174725454ba75b974b992b5b495
private theorem box12117_10_gram8_checked : box12117_10_gram8.checkToFrom row12117Orientation.signs (fun _ => false) box12117_10_gram7_left = true :=
  Tree.checkToFrom_close_eq box12117_10_gram8_run (by decide +kernel)

private theorem box12117_10_gram9_run : box12117_10_gram7_right.bind (run row12117Orientation.signs 0 0x0) = box12117_10_gram7_right :=
  run_from_zero row12117Orientation.signs 0 box12117_10_gram7_right

private def box12117_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_10_gram7_right 0 0 5 9 (-157998328848716) false).map Grid.toRows)
private def box12117_10_gram9_left : Option (Grid 12) := box12117_10_gram9_leftRows.map Grid.ofRows
private theorem box12117_10_gram9_left_eq : splitChild? row12117Orientation.signs box12117_10_gram7_right 0 0 5 9 (-157998328848716) false = box12117_10_gram9_left := by decide +kernel

private def box12117_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_10_gram7_right 0 0 5 9 (-157998328848716) true).map Grid.toRows)
private def box12117_10_gram9_right : Option (Grid 12) := box12117_10_gram9_rightRows.map Grid.ofRows
private theorem box12117_10_gram9_right_eq : splitChild? row12117Orientation.signs box12117_10_gram7_right 0 0 5 9 (-157998328848716) true = box12117_10_gram9_right := by decide +kernel

private def box12117_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_10_gram9_left.bind (run row12117Orientation.signs 1 0xa095))).map Grid.toRows)
private def box12117_10_gram10_run0 : Option (Grid 12) := box12117_10_gram10_run0Rows.map Grid.ofRows
private theorem box12117_10_gram10_run0_eq : (box12117_10_gram9_left.bind (run row12117Orientation.signs 1 0xa095)) = box12117_10_gram10_run0 := by decide +kernel

private theorem box12117_10_gram10_run : box12117_10_gram9_left.bind (run row12117Orientation.signs 1 0xa095) = box12117_10_gram10_run0 :=
  box12117_10_gram10_run0_eq

def box12117_10_gram10 : Tree 12 := .close 1 0xa095
private theorem box12117_10_gram10_checked : box12117_10_gram10.checkToFrom row12117Orientation.signs (fun _ => false) box12117_10_gram9_left = true :=
  Tree.checkToFrom_close_eq box12117_10_gram10_run (by decide +kernel)

private theorem box12117_10_gram11_run : box12117_10_gram9_right.bind (run row12117Orientation.signs 0 0x0) = box12117_10_gram9_right :=
  run_from_zero row12117Orientation.signs 0 box12117_10_gram9_right

private def box12117_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_10_gram9_right 0 0 5 11 (-47233954247552) false).map Grid.toRows)
private def box12117_10_gram11_left : Option (Grid 12) := box12117_10_gram11_leftRows.map Grid.ofRows
private theorem box12117_10_gram11_left_eq : splitChild? row12117Orientation.signs box12117_10_gram9_right 0 0 5 11 (-47233954247552) false = box12117_10_gram11_left := by decide +kernel

private def box12117_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_10_gram9_right 0 0 5 11 (-47233954247552) true).map Grid.toRows)
private def box12117_10_gram11_right : Option (Grid 12) := box12117_10_gram11_rightRows.map Grid.ofRows
private theorem box12117_10_gram11_right_eq : splitChild? row12117Orientation.signs box12117_10_gram9_right 0 0 5 11 (-47233954247552) true = box12117_10_gram11_right := by decide +kernel

private def box12117_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_10_gram11_left.bind (run row12117Orientation.signs 17 0x631061a463716031a19761a461949174a19791a4a197a964a7b974b964b9a9b5b495))).map Grid.toRows)
private def box12117_10_gram12_run0 : Option (Grid 12) := box12117_10_gram12_run0Rows.map Grid.ofRows
private theorem box12117_10_gram12_run0_eq : (box12117_10_gram11_left.bind (run row12117Orientation.signs 17 0x631061a463716031a19761a461949174a19791a4a197a964a7b974b964b9a9b5b495)) = box12117_10_gram12_run0 := by decide +kernel

private theorem box12117_10_gram12_run : box12117_10_gram11_left.bind (run row12117Orientation.signs 17 0x631061a463716031a19761a461949174a19791a4a197a964a7b974b964b9a9b5b495) = box12117_10_gram12_run0 :=
  box12117_10_gram12_run0_eq

def box12117_10_gram12 : Tree 12 := .close 17 0x631061a463716031a19761a461949174a19791a4a197a964a7b974b964b9a9b5b495
private theorem box12117_10_gram12_checked : box12117_10_gram12.checkToFrom row12117Orientation.signs (fun _ => false) box12117_10_gram11_left = true :=
  Tree.checkToFrom_close_eq box12117_10_gram12_run (by decide +kernel)

private def box12117_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_10_gram11_right.bind (run row12117Orientation.signs 17 0x631061a463716031a19761a46194917474b964b9b4a9a19791a4a197a7b9a796a9b5))).map Grid.toRows)
private def box12117_10_gram13_run0 : Option (Grid 12) := box12117_10_gram13_run0Rows.map Grid.ofRows
private theorem box12117_10_gram13_run0_eq : (box12117_10_gram11_right.bind (run row12117Orientation.signs 17 0x631061a463716031a19761a46194917474b964b9b4a9a19791a4a197a7b9a796a9b5)) = box12117_10_gram13_run0 := by decide +kernel

private theorem box12117_10_gram13_run : box12117_10_gram11_right.bind (run row12117Orientation.signs 17 0x631061a463716031a19761a46194917474b964b9b4a9a19791a4a197a7b9a796a9b5) = box12117_10_gram13_run0 :=
  box12117_10_gram13_run0_eq

def box12117_10_gram13 : Tree 12 := .close 17 0x631061a463716031a19761a46194917474b964b9b4a9a19791a4a197a7b9a796a9b5
private theorem box12117_10_gram13_checked : box12117_10_gram13.checkToFrom row12117Orientation.signs (fun _ => false) box12117_10_gram11_right = true :=
  Tree.checkToFrom_close_eq box12117_10_gram13_run (by decide +kernel)

def box12117_10_gram11 : Tree 12 := .split 0 0x0 5 11 (-47233954247552) box12117_10_gram12 box12117_10_gram13
private theorem box12117_10_gram11_checked : box12117_10_gram11.checkToFrom row12117Orientation.signs (fun _ => false) box12117_10_gram9_right = true :=
  Tree.checkToFrom_split_eq box12117_10_gram11_run box12117_10_gram11_left_eq box12117_10_gram11_right_eq box12117_10_gram12_checked box12117_10_gram13_checked

def box12117_10_gram9 : Tree 12 := .split 0 0x0 5 9 (-157998328848716) box12117_10_gram10 box12117_10_gram11
private theorem box12117_10_gram9_checked : box12117_10_gram9.checkToFrom row12117Orientation.signs (fun _ => false) box12117_10_gram7_right = true :=
  Tree.checkToFrom_split_eq box12117_10_gram9_run box12117_10_gram9_left_eq box12117_10_gram9_right_eq box12117_10_gram10_checked box12117_10_gram11_checked

def box12117_10_gram7 : Tree 12 := .split 0 0x0 5 11 (-70062189630853) box12117_10_gram8 box12117_10_gram9
private theorem box12117_10_gram7_checked : box12117_10_gram7.checkToFrom row12117Orientation.signs (fun _ => false) box12117_10_gram6_left = true :=
  Tree.checkToFrom_split_eq box12117_10_gram7_run box12117_10_gram7_left_eq box12117_10_gram7_right_eq box12117_10_gram8_checked box12117_10_gram9_checked

private theorem box12117_10_gram14_run : box12117_10_gram6_right.bind (run row12117Orientation.signs 0 0x0) = box12117_10_gram6_right :=
  run_from_zero row12117Orientation.signs 0 box12117_10_gram6_right

private def box12117_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_10_gram6_right 0 0 5 11 (-70062189630853) false).map Grid.toRows)
private def box12117_10_gram14_left : Option (Grid 12) := box12117_10_gram14_leftRows.map Grid.ofRows
private theorem box12117_10_gram14_left_eq : splitChild? row12117Orientation.signs box12117_10_gram6_right 0 0 5 11 (-70062189630853) false = box12117_10_gram14_left := by decide +kernel

private def box12117_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_10_gram6_right 0 0 5 11 (-70062189630853) true).map Grid.toRows)
private def box12117_10_gram14_right : Option (Grid 12) := box12117_10_gram14_rightRows.map Grid.ofRows
private theorem box12117_10_gram14_right_eq : splitChild? row12117Orientation.signs box12117_10_gram6_right 0 0 5 11 (-70062189630853) true = box12117_10_gram14_right := by decide +kernel

private def box12117_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_10_gram14_left.bind (run row12117Orientation.signs 1 0x53b8))).map Grid.toRows)
private def box12117_10_gram15_run0 : Option (Grid 12) := box12117_10_gram15_run0Rows.map Grid.ofRows
private theorem box12117_10_gram15_run0_eq : (box12117_10_gram14_left.bind (run row12117Orientation.signs 1 0x53b8)) = box12117_10_gram15_run0 := by decide +kernel

private theorem box12117_10_gram15_run : box12117_10_gram14_left.bind (run row12117Orientation.signs 1 0x53b8) = box12117_10_gram15_run0 :=
  box12117_10_gram15_run0_eq

private def box12117_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_10_gram15_run0 0 0 5 9 (-69685450903132) false).map Grid.toRows)
private def box12117_10_gram15_left : Option (Grid 12) := box12117_10_gram15_leftRows.map Grid.ofRows
private theorem box12117_10_gram15_left_eq : splitChild? row12117Orientation.signs box12117_10_gram15_run0 0 0 5 9 (-69685450903132) false = box12117_10_gram15_left := by decide +kernel

private def box12117_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_10_gram15_run0 0 0 5 9 (-69685450903132) true).map Grid.toRows)
private def box12117_10_gram15_right : Option (Grid 12) := box12117_10_gram15_rightRows.map Grid.ofRows
private theorem box12117_10_gram15_right_eq : splitChild? row12117Orientation.signs box12117_10_gram15_run0 0 0 5 9 (-69685450903132) true = box12117_10_gram15_right := by decide +kernel

private theorem box12117_10_gram16_run : box12117_10_gram15_left.bind (run row12117Orientation.signs 0 0x0) = box12117_10_gram15_left :=
  run_from_zero row12117Orientation.signs 0 box12117_10_gram15_left

private def box12117_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_10_gram15_left 0 0 5 11 (-92890425014154) false).map Grid.toRows)
private def box12117_10_gram16_left : Option (Grid 12) := box12117_10_gram16_leftRows.map Grid.ofRows
private theorem box12117_10_gram16_left_eq : splitChild? row12117Orientation.signs box12117_10_gram15_left 0 0 5 11 (-92890425014154) false = box12117_10_gram16_left := by decide +kernel

private def box12117_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_10_gram15_left 0 0 5 11 (-92890425014154) true).map Grid.toRows)
private def box12117_10_gram16_right : Option (Grid 12) := box12117_10_gram16_rightRows.map Grid.ofRows
private theorem box12117_10_gram16_right_eq : splitChild? row12117Orientation.signs box12117_10_gram15_left 0 0 5 11 (-92890425014154) true = box12117_10_gram16_right := by decide +kernel

private def box12117_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_10_gram16_left.bind (run row12117Orientation.signs 7 0x728554ba75b974b992b582b5b495))).map Grid.toRows)
private def box12117_10_gram17_run0 : Option (Grid 12) := box12117_10_gram17_run0Rows.map Grid.ofRows
private theorem box12117_10_gram17_run0_eq : (box12117_10_gram16_left.bind (run row12117Orientation.signs 7 0x728554ba75b974b992b582b5b495)) = box12117_10_gram17_run0 := by decide +kernel

private theorem box12117_10_gram17_run : box12117_10_gram16_left.bind (run row12117Orientation.signs 7 0x728554ba75b974b992b582b5b495) = box12117_10_gram17_run0 :=
  box12117_10_gram17_run0_eq

private def box12117_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_10_gram17_run0 0 0 5 9 (-92325316922573) false).map Grid.toRows)
private def box12117_10_gram17_left : Option (Grid 12) := box12117_10_gram17_leftRows.map Grid.ofRows
private theorem box12117_10_gram17_left_eq : splitChild? row12117Orientation.signs box12117_10_gram17_run0 0 0 5 9 (-92325316922573) false = box12117_10_gram17_left := by decide +kernel

private def box12117_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_10_gram17_run0 0 0 5 9 (-92325316922573) true).map Grid.toRows)
private def box12117_10_gram17_right : Option (Grid 12) := box12117_10_gram17_rightRows.map Grid.ofRows
private theorem box12117_10_gram17_right_eq : splitChild? row12117Orientation.signs box12117_10_gram17_run0 0 0 5 9 (-92325316922573) true = box12117_10_gram17_right := by decide +kernel

private def box12117_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_10_gram17_left.bind (run row12117Orientation.signs 7 0x31202197917474b9729692b5b495))).map Grid.toRows)
private def box12117_10_gram18_run0 : Option (Grid 12) := box12117_10_gram18_run0Rows.map Grid.ofRows
private theorem box12117_10_gram18_run0_eq : (box12117_10_gram17_left.bind (run row12117Orientation.signs 7 0x31202197917474b9729692b5b495)) = box12117_10_gram18_run0 := by decide +kernel

private theorem box12117_10_gram18_run : box12117_10_gram17_left.bind (run row12117Orientation.signs 7 0x31202197917474b9729692b5b495) = box12117_10_gram18_run0 :=
  box12117_10_gram18_run0_eq

def box12117_10_gram18 : Tree 12 := .close 7 0x31202197917474b9729692b5b495
private theorem box12117_10_gram18_checked : box12117_10_gram18.checkToFrom row12117Orientation.signs (fun _ => false) box12117_10_gram17_left = true :=
  Tree.checkToFrom_close_eq box12117_10_gram18_run (by decide +kernel)

private def box12117_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_10_gram17_right.bind (run row12117Orientation.signs 4 0x7296728575b97596))).map Grid.toRows)
private def box12117_10_gram19_run0 : Option (Grid 12) := box12117_10_gram19_run0Rows.map Grid.ofRows
private theorem box12117_10_gram19_run0_eq : (box12117_10_gram17_right.bind (run row12117Orientation.signs 4 0x7296728575b97596)) = box12117_10_gram19_run0 := by decide +kernel

private theorem box12117_10_gram19_run : box12117_10_gram17_right.bind (run row12117Orientation.signs 4 0x7296728575b97596) = box12117_10_gram19_run0 :=
  box12117_10_gram19_run0_eq

private def box12117_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_10_gram19_run0 0 0 5 11 (-104304542705805) false).map Grid.toRows)
private def box12117_10_gram19_left : Option (Grid 12) := box12117_10_gram19_leftRows.map Grid.ofRows
private theorem box12117_10_gram19_left_eq : splitChild? row12117Orientation.signs box12117_10_gram19_run0 0 0 5 11 (-104304542705805) false = box12117_10_gram19_left := by decide +kernel

private def box12117_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_10_gram19_run0 0 0 5 11 (-104304542705805) true).map Grid.toRows)
private def box12117_10_gram19_right : Option (Grid 12) := box12117_10_gram19_rightRows.map Grid.ofRows
private theorem box12117_10_gram19_right_eq : splitChild? row12117Orientation.signs box12117_10_gram19_run0 0 0 5 11 (-104304542705805) true = box12117_10_gram19_right := by decide +kernel

private def box12117_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_10_gram19_left.bind (run row12117Orientation.signs 30 0x6031632121306120321063b7219761a461949174b3722130a197a7b591a4605454ba75b965b974b932b850b8a1977296a9b5a7b592b582b5b8a5b495))).map Grid.toRows)
private def box12117_10_gram20_run0 : Option (Grid 12) := box12117_10_gram20_run0Rows.map Grid.ofRows
private theorem box12117_10_gram20_run0_eq : (box12117_10_gram19_left.bind (run row12117Orientation.signs 30 0x6031632121306120321063b7219761a461949174b3722130a197a7b591a4605454ba75b965b974b932b850b8a1977296a9b5a7b592b582b5b8a5b495)) = box12117_10_gram20_run0 := by decide +kernel

private theorem box12117_10_gram20_run : box12117_10_gram19_left.bind (run row12117Orientation.signs 30 0x6031632121306120321063b7219761a461949174b3722130a197a7b591a4605454ba75b965b974b932b850b8a1977296a9b5a7b592b582b5b8a5b495) = box12117_10_gram20_run0 :=
  box12117_10_gram20_run0_eq

def box12117_10_gram20 : Tree 12 := .close 30 0x6031632121306120321063b7219761a461949174b3722130a197a7b591a4605454ba75b965b974b932b850b8a1977296a9b5a7b592b582b5b8a5b495
private theorem box12117_10_gram20_checked : box12117_10_gram20.checkToFrom row12117Orientation.signs (fun _ => false) box12117_10_gram19_left = true :=
  Tree.checkToFrom_close_eq box12117_10_gram20_run (by decide +kernel)

private def box12117_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_10_gram19_right.bind (run row12117Orientation.signs 32 0x715451b2749272b19271427172617451425121304210321051ba519821b7b1975197b1769176b1a461a46194a19791a4a19791a451a42130a197a7b5328075b9a9b5))).map Grid.toRows)
private def box12117_10_gram21_run0 : Option (Grid 12) := box12117_10_gram21_run0Rows.map Grid.ofRows
private theorem box12117_10_gram21_run0_eq : (box12117_10_gram19_right.bind (run row12117Orientation.signs 32 0x715451b2749272b19271427172617451425121304210321051ba519821b7b1975197b1769176b1a461a46194a19791a4a19791a451a42130a197a7b5328075b9a9b5)) = box12117_10_gram21_run0 := by decide +kernel

private def box12117_10_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_10_gram21_run0.bind (run row12117Orientation.signs 1 0x7154))).map Grid.toRows)
private def box12117_10_gram21_run32 : Option (Grid 12) := box12117_10_gram21_run32Rows.map Grid.ofRows
private theorem box12117_10_gram21_run32_eq : (box12117_10_gram21_run0.bind (run row12117Orientation.signs 1 0x7154)) = box12117_10_gram21_run32 := by decide +kernel

private theorem box12117_10_gram21_run : box12117_10_gram19_right.bind (run row12117Orientation.signs 33 0x715451b2749272b19271427172617451425121304210321051ba519821b7b1975197b1769176b1a461a46194a19791a4a19791a451a42130a197a7b5328075b9a9b5) = box12117_10_gram21_run32 :=
  run_from_eq row12117Orientation.signs 32 1 0x715451b2749272b19271427172617451425121304210321051ba519821b7b1975197b1769176b1a461a46194a19791a4a19791a451a42130a197a7b5328075b9a9b5 box12117_10_gram21_run0_eq (box12117_10_gram21_run32_eq)

def box12117_10_gram21 : Tree 12 := .close 33 0x715451b2749272b19271427172617451425121304210321051ba519821b7b1975197b1769176b1a461a46194a19791a4a19791a451a42130a197a7b5328075b9a9b5
private theorem box12117_10_gram21_checked : box12117_10_gram21.checkToFrom row12117Orientation.signs (fun _ => false) box12117_10_gram19_right = true :=
  Tree.checkToFrom_close_eq box12117_10_gram21_run (by decide +kernel)

def box12117_10_gram19 : Tree 12 := .split 4 0x7296728575b97596 5 11 (-104304542705805) box12117_10_gram20 box12117_10_gram21
private theorem box12117_10_gram19_checked : box12117_10_gram19.checkToFrom row12117Orientation.signs (fun _ => false) box12117_10_gram17_right = true :=
  Tree.checkToFrom_split_eq box12117_10_gram19_run box12117_10_gram19_left_eq box12117_10_gram19_right_eq box12117_10_gram20_checked box12117_10_gram21_checked

def box12117_10_gram17 : Tree 12 := .split 7 0x728554ba75b974b992b582b5b495 5 9 (-92325316922573) box12117_10_gram18 box12117_10_gram19
private theorem box12117_10_gram17_checked : box12117_10_gram17.checkToFrom row12117Orientation.signs (fun _ => false) box12117_10_gram16_left = true :=
  Tree.checkToFrom_split_eq box12117_10_gram17_run box12117_10_gram17_left_eq box12117_10_gram17_right_eq box12117_10_gram18_checked box12117_10_gram19_checked

private theorem box12117_10_gram22_run : box12117_10_gram16_right.bind (run row12117Orientation.signs 0 0x0) = box12117_10_gram16_right :=
  run_from_zero row12117Orientation.signs 0 box12117_10_gram16_right

private def box12117_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_10_gram16_right 0 0 5 9 (-92325316922573) false).map Grid.toRows)
private def box12117_10_gram22_left : Option (Grid 12) := box12117_10_gram22_leftRows.map Grid.ofRows
private theorem box12117_10_gram22_left_eq : splitChild? row12117Orientation.signs box12117_10_gram16_right 0 0 5 9 (-92325316922573) false = box12117_10_gram22_left := by decide +kernel

private def box12117_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_10_gram16_right 0 0 5 9 (-92325316922573) true).map Grid.toRows)
private def box12117_10_gram22_right : Option (Grid 12) := box12117_10_gram22_rightRows.map Grid.ofRows
private theorem box12117_10_gram22_right_eq : splitChild? row12117Orientation.signs box12117_10_gram16_right 0 0 5 9 (-92325316922573) true = box12117_10_gram22_right := by decide +kernel

private def box12117_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_10_gram22_left.bind (run row12117Orientation.signs 32 0x603163212130321063b7b37621b551b4b1a461a463715198b197a1975197b176b1a461a4619451949174a19791a4a19791a4a19791a4a7b9a197a96454baa7b974b964b9a7967596a9b5b495))).map Grid.toRows)
private def box12117_10_gram23_run0 : Option (Grid 12) := box12117_10_gram23_run0Rows.map Grid.ofRows
private theorem box12117_10_gram23_run0_eq : (box12117_10_gram22_left.bind (run row12117Orientation.signs 32 0x603163212130321063b7b37621b551b4b1a461a463715198b197a1975197b176b1a461a4619451949174a19791a4a19791a4a19791a4a7b9a197a96454baa7b974b964b9a7967596a9b5b495)) = box12117_10_gram23_run0 := by decide +kernel

private def box12117_10_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_10_gram23_run0.bind (run row12117Orientation.signs 6 0x603163212130321063b7b376))).map Grid.toRows)
private def box12117_10_gram23_run32 : Option (Grid 12) := box12117_10_gram23_run32Rows.map Grid.ofRows
private theorem box12117_10_gram23_run32_eq : (box12117_10_gram23_run0.bind (run row12117Orientation.signs 6 0x603163212130321063b7b376)) = box12117_10_gram23_run32 := by decide +kernel

private theorem box12117_10_gram23_run : box12117_10_gram22_left.bind (run row12117Orientation.signs 38 0x603163212130321063b7b37621b551b4b1a461a463715198b197a1975197b176b1a461a4619451949174a19791a4a19791a4a19791a4a7b9a197a96454baa7b974b964b9a7967596a9b5b495) = box12117_10_gram23_run32 :=
  run_from_eq row12117Orientation.signs 32 6 0x603163212130321063b7b37621b551b4b1a461a463715198b197a1975197b176b1a461a4619451949174a19791a4a19791a4a19791a4a7b9a197a96454baa7b974b964b9a7967596a9b5b495 box12117_10_gram23_run0_eq (box12117_10_gram23_run32_eq)

def box12117_10_gram23 : Tree 12 := .close 38 0x603163212130321063b7b37621b551b4b1a461a463715198b197a1975197b176b1a461a4619451949174a19791a4a19791a4a19791a4a7b9a197a96454baa7b974b964b9a7967596a9b5b495
private theorem box12117_10_gram23_checked : box12117_10_gram23.checkToFrom row12117Orientation.signs (fun _ => false) box12117_10_gram22_left = true :=
  Tree.checkToFrom_close_eq box12117_10_gram23_run (by decide +kernel)

private def box12117_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_10_gram22_right.bind (run row12117Orientation.signs 2 0x75b97596))).map Grid.toRows)
private def box12117_10_gram24_run0 : Option (Grid 12) := box12117_10_gram24_run0Rows.map Grid.ofRows
private theorem box12117_10_gram24_run0_eq : (box12117_10_gram22_right.bind (run row12117Orientation.signs 2 0x75b97596)) = box12117_10_gram24_run0 := by decide +kernel

private theorem box12117_10_gram24_run : box12117_10_gram22_right.bind (run row12117Orientation.signs 2 0x75b97596) = box12117_10_gram24_run0 :=
  box12117_10_gram24_run0_eq

private def box12117_10_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_10_gram24_run0 0 0 5 11 (-81476307322504) false).map Grid.toRows)
private def box12117_10_gram24_left : Option (Grid 12) := box12117_10_gram24_leftRows.map Grid.ofRows
private theorem box12117_10_gram24_left_eq : splitChild? row12117Orientation.signs box12117_10_gram24_run0 0 0 5 11 (-81476307322504) false = box12117_10_gram24_left := by decide +kernel

private def box12117_10_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_10_gram24_run0 0 0 5 11 (-81476307322504) true).map Grid.toRows)
private def box12117_10_gram24_right : Option (Grid 12) := box12117_10_gram24_rightRows.map Grid.ofRows
private theorem box12117_10_gram24_right_eq : splitChild? row12117Orientation.signs box12117_10_gram24_run0 0 0 5 11 (-81476307322504) true = box12117_10_gram24_right := by decide +kernel

private def box12117_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_10_gram24_left.bind (run row12117Orientation.signs 32 0x75415421213032105198519742b542a521a591a451744251a1975197a976a7b5a2b591a451a4517354ba75b974b953b8a2b8a197a9b5a8b5a7b582b5b895b495))).map Grid.toRows)
private def box12117_10_gram25_run0 : Option (Grid 12) := box12117_10_gram25_run0Rows.map Grid.ofRows
private theorem box12117_10_gram25_run0_eq : (box12117_10_gram24_left.bind (run row12117Orientation.signs 32 0x75415421213032105198519742b542a521a591a451744251a1975197a976a7b5a2b591a451a4517354ba75b974b953b8a2b8a197a9b5a8b5a7b582b5b895b495)) = box12117_10_gram25_run0 := by decide +kernel

private theorem box12117_10_gram25_run : box12117_10_gram24_left.bind (run row12117Orientation.signs 32 0x75415421213032105198519742b542a521a591a451744251a1975197a976a7b5a2b591a451a4517354ba75b974b953b8a2b8a197a9b5a8b5a7b582b5b895b495) = box12117_10_gram25_run0 :=
  box12117_10_gram25_run0_eq

def box12117_10_gram25 : Tree 12 := .close 32 0x75415421213032105198519742b542a521a591a451744251a1975197a976a7b5a2b591a451a4517354ba75b974b953b8a2b8a197a9b5a8b5a7b582b5b895b495
private theorem box12117_10_gram25_checked : box12117_10_gram25.checkToFrom row12117Orientation.signs (fun _ => false) box12117_10_gram24_left = true :=
  Tree.checkToFrom_close_eq box12117_10_gram25_run (by decide +kernel)

private def box12117_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_10_gram24_right.bind (run row12117Orientation.signs 19 0x316561a4a1946152a1975197a976a7b5917591a451a4517375b965b953b8a197a9b5a7b5b895))).map Grid.toRows)
private def box12117_10_gram26_run0 : Option (Grid 12) := box12117_10_gram26_run0Rows.map Grid.ofRows
private theorem box12117_10_gram26_run0_eq : (box12117_10_gram24_right.bind (run row12117Orientation.signs 19 0x316561a4a1946152a1975197a976a7b5917591a451a4517375b965b953b8a197a9b5a7b5b895)) = box12117_10_gram26_run0 := by decide +kernel

private theorem box12117_10_gram26_run : box12117_10_gram24_right.bind (run row12117Orientation.signs 19 0x316561a4a1946152a1975197a976a7b5917591a451a4517375b965b953b8a197a9b5a7b5b895) = box12117_10_gram26_run0 :=
  box12117_10_gram26_run0_eq

def box12117_10_gram26 : Tree 12 := .close 19 0x316561a4a1946152a1975197a976a7b5917591a451a4517375b965b953b8a197a9b5a7b5b895
private theorem box12117_10_gram26_checked : box12117_10_gram26.checkToFrom row12117Orientation.signs (fun _ => false) box12117_10_gram24_right = true :=
  Tree.checkToFrom_close_eq box12117_10_gram26_run (by decide +kernel)

def box12117_10_gram24 : Tree 12 := .split 2 0x75b97596 5 11 (-81476307322504) box12117_10_gram25 box12117_10_gram26
private theorem box12117_10_gram24_checked : box12117_10_gram24.checkToFrom row12117Orientation.signs (fun _ => false) box12117_10_gram22_right = true :=
  Tree.checkToFrom_split_eq box12117_10_gram24_run box12117_10_gram24_left_eq box12117_10_gram24_right_eq box12117_10_gram25_checked box12117_10_gram26_checked

def box12117_10_gram22 : Tree 12 := .split 0 0x0 5 9 (-92325316922573) box12117_10_gram23 box12117_10_gram24
private theorem box12117_10_gram22_checked : box12117_10_gram22.checkToFrom row12117Orientation.signs (fun _ => false) box12117_10_gram16_right = true :=
  Tree.checkToFrom_split_eq box12117_10_gram22_run box12117_10_gram22_left_eq box12117_10_gram22_right_eq box12117_10_gram23_checked box12117_10_gram24_checked

def box12117_10_gram16 : Tree 12 := .split 0 0x0 5 11 (-92890425014154) box12117_10_gram17 box12117_10_gram22
private theorem box12117_10_gram16_checked : box12117_10_gram16.checkToFrom row12117Orientation.signs (fun _ => false) box12117_10_gram15_left = true :=
  Tree.checkToFrom_split_eq box12117_10_gram16_run box12117_10_gram16_left_eq box12117_10_gram16_right_eq box12117_10_gram17_checked box12117_10_gram22_checked

private def box12117_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_10_gram15_right.bind (run row12117Orientation.signs 1 0x7596))).map Grid.toRows)
private def box12117_10_gram27_run0 : Option (Grid 12) := box12117_10_gram27_run0Rows.map Grid.ofRows
private theorem box12117_10_gram27_run0_eq : (box12117_10_gram15_right.bind (run row12117Orientation.signs 1 0x7596)) = box12117_10_gram27_run0 := by decide +kernel

private theorem box12117_10_gram27_run : box12117_10_gram15_right.bind (run row12117Orientation.signs 1 0x7596) = box12117_10_gram27_run0 :=
  box12117_10_gram27_run0_eq

private def box12117_10_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_10_gram27_run0 0 0 5 11 (-92890425014154) false).map Grid.toRows)
private def box12117_10_gram27_left : Option (Grid 12) := box12117_10_gram27_leftRows.map Grid.ofRows
private theorem box12117_10_gram27_left_eq : splitChild? row12117Orientation.signs box12117_10_gram27_run0 0 0 5 11 (-92890425014154) false = box12117_10_gram27_left := by decide +kernel

private def box12117_10_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_10_gram27_run0 0 0 5 11 (-92890425014154) true).map Grid.toRows)
private def box12117_10_gram27_right : Option (Grid 12) := box12117_10_gram27_rightRows.map Grid.ofRows
private theorem box12117_10_gram27_right_eq : splitChild? row12117Orientation.signs box12117_10_gram27_run0 0 0 5 11 (-92890425014154) true = box12117_10_gram27_right := by decide +kernel

private def box12117_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_10_gram27_left.bind (run row12117Orientation.signs 2 0x53b8a8b5))).map Grid.toRows)
private def box12117_10_gram28_run0 : Option (Grid 12) := box12117_10_gram28_run0Rows.map Grid.ofRows
private theorem box12117_10_gram28_run0_eq : (box12117_10_gram27_left.bind (run row12117Orientation.signs 2 0x53b8a8b5)) = box12117_10_gram28_run0 := by decide +kernel

private theorem box12117_10_gram28_run : box12117_10_gram27_left.bind (run row12117Orientation.signs 2 0x53b8a8b5) = box12117_10_gram28_run0 :=
  box12117_10_gram28_run0_eq

private def box12117_10_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_10_gram28_run0 0 0 5 9 (-47045584883691) false).map Grid.toRows)
private def box12117_10_gram28_left : Option (Grid 12) := box12117_10_gram28_leftRows.map Grid.ofRows
private theorem box12117_10_gram28_left_eq : splitChild? row12117Orientation.signs box12117_10_gram28_run0 0 0 5 9 (-47045584883691) false = box12117_10_gram28_left := by decide +kernel

private def box12117_10_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_10_gram28_run0 0 0 5 9 (-47045584883691) true).map Grid.toRows)
private def box12117_10_gram28_right : Option (Grid 12) := box12117_10_gram28_rightRows.map Grid.ofRows
private theorem box12117_10_gram28_right_eq : splitChild? row12117Orientation.signs box12117_10_gram28_run0 0 0 5 9 (-47045584883691) true = box12117_10_gram28_right := by decide +kernel

private def box12117_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_10_gram28_left.bind (run row12117Orientation.signs 3 0x54ba75b9b495))).map Grid.toRows)
private def box12117_10_gram29_run0 : Option (Grid 12) := box12117_10_gram29_run0Rows.map Grid.ofRows
private theorem box12117_10_gram29_run0_eq : (box12117_10_gram28_left.bind (run row12117Orientation.signs 3 0x54ba75b9b495)) = box12117_10_gram29_run0 := by decide +kernel

private theorem box12117_10_gram29_run : box12117_10_gram28_left.bind (run row12117Orientation.signs 3 0x54ba75b9b495) = box12117_10_gram29_run0 :=
  box12117_10_gram29_run0_eq

private def box12117_10_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_10_gram29_run0 0 0 5 11 (-104304542705805) false).map Grid.toRows)
private def box12117_10_gram29_left : Option (Grid 12) := box12117_10_gram29_leftRows.map Grid.ofRows
private theorem box12117_10_gram29_left_eq : splitChild? row12117Orientation.signs box12117_10_gram29_run0 0 0 5 11 (-104304542705805) false = box12117_10_gram29_left := by decide +kernel

private def box12117_10_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_10_gram29_run0 0 0 5 11 (-104304542705805) true).map Grid.toRows)
private def box12117_10_gram29_right : Option (Grid 12) := box12117_10_gram29_rightRows.map Grid.ofRows
private theorem box12117_10_gram29_right_eq : splitChild? row12117Orientation.signs box12117_10_gram29_run0 0 0 5 11 (-104304542705805) true = box12117_10_gram29_right := by decide +kernel

private def box12117_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_10_gram29_left.bind (run row12117Orientation.signs 11 0x5198519791a4a197a9b591a4a187a976a8b5a7b5b8a5))).map Grid.toRows)
private def box12117_10_gram30_run0 : Option (Grid 12) := box12117_10_gram30_run0Rows.map Grid.ofRows
private theorem box12117_10_gram30_run0_eq : (box12117_10_gram29_left.bind (run row12117Orientation.signs 11 0x5198519791a4a197a9b591a4a187a976a8b5a7b5b8a5)) = box12117_10_gram30_run0 := by decide +kernel

private theorem box12117_10_gram30_run : box12117_10_gram29_left.bind (run row12117Orientation.signs 11 0x5198519791a4a197a9b591a4a187a976a8b5a7b5b8a5) = box12117_10_gram30_run0 :=
  box12117_10_gram30_run0_eq

def box12117_10_gram30 : Tree 12 := .close 11 0x5198519791a4a197a9b591a4a187a976a8b5a7b5b8a5
private theorem box12117_10_gram30_checked : box12117_10_gram30.checkToFrom row12117Orientation.signs (fun _ => false) box12117_10_gram29_left = true :=
  Tree.checkToFrom_close_eq box12117_10_gram30_run (by decide +kernel)

private def box12117_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_10_gram29_right.bind (run row12117Orientation.signs 16 0x917591a451a4a194a197a187a9b5a7b587b59175a9645183517375b964b9b495))).map Grid.toRows)
private def box12117_10_gram31_run0 : Option (Grid 12) := box12117_10_gram31_run0Rows.map Grid.ofRows
private theorem box12117_10_gram31_run0_eq : (box12117_10_gram29_right.bind (run row12117Orientation.signs 16 0x917591a451a4a194a197a187a9b5a7b587b59175a9645183517375b964b9b495)) = box12117_10_gram31_run0 := by decide +kernel

private theorem box12117_10_gram31_run : box12117_10_gram29_right.bind (run row12117Orientation.signs 16 0x917591a451a4a194a197a187a9b5a7b587b59175a9645183517375b964b9b495) = box12117_10_gram31_run0 :=
  box12117_10_gram31_run0_eq

def box12117_10_gram31 : Tree 12 := .close 16 0x917591a451a4a194a197a187a9b5a7b587b59175a9645183517375b964b9b495
private theorem box12117_10_gram31_checked : box12117_10_gram31.checkToFrom row12117Orientation.signs (fun _ => false) box12117_10_gram29_right = true :=
  Tree.checkToFrom_close_eq box12117_10_gram31_run (by decide +kernel)

def box12117_10_gram29 : Tree 12 := .split 3 0x54ba75b9b495 5 11 (-104304542705805) box12117_10_gram30 box12117_10_gram31
private theorem box12117_10_gram29_checked : box12117_10_gram29.checkToFrom row12117Orientation.signs (fun _ => false) box12117_10_gram28_left = true :=
  Tree.checkToFrom_split_eq box12117_10_gram29_run box12117_10_gram29_left_eq box12117_10_gram29_right_eq box12117_10_gram30_checked box12117_10_gram31_checked

private def box12117_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_10_gram28_right.bind (run row12117Orientation.signs 13 0xa197a9b5a97591a4a194a187a976a7b5879591755183517375b9))).map Grid.toRows)
private def box12117_10_gram32_run0 : Option (Grid 12) := box12117_10_gram32_run0Rows.map Grid.ofRows
private theorem box12117_10_gram32_run0_eq : (box12117_10_gram28_right.bind (run row12117Orientation.signs 13 0xa197a9b5a97591a4a194a187a976a7b5879591755183517375b9)) = box12117_10_gram32_run0 := by decide +kernel

private theorem box12117_10_gram32_run : box12117_10_gram28_right.bind (run row12117Orientation.signs 13 0xa197a9b5a97591a4a194a187a976a7b5879591755183517375b9) = box12117_10_gram32_run0 :=
  box12117_10_gram32_run0_eq

def box12117_10_gram32 : Tree 12 := .close 13 0xa197a9b5a97591a4a194a187a976a7b5879591755183517375b9
private theorem box12117_10_gram32_checked : box12117_10_gram32.checkToFrom row12117Orientation.signs (fun _ => false) box12117_10_gram28_right = true :=
  Tree.checkToFrom_close_eq box12117_10_gram32_run (by decide +kernel)

def box12117_10_gram28 : Tree 12 := .split 2 0x53b8a8b5 5 9 (-47045584883691) box12117_10_gram29 box12117_10_gram32
private theorem box12117_10_gram28_checked : box12117_10_gram28.checkToFrom row12117Orientation.signs (fun _ => false) box12117_10_gram27_left = true :=
  Tree.checkToFrom_split_eq box12117_10_gram28_run box12117_10_gram28_left_eq box12117_10_gram28_right_eq box12117_10_gram29_checked box12117_10_gram32_checked

private def box12117_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_10_gram27_right.bind (run row12117Orientation.signs 5 0x5183a7b5517375b9a8b5))).map Grid.toRows)
private def box12117_10_gram33_run0 : Option (Grid 12) := box12117_10_gram33_run0Rows.map Grid.ofRows
private theorem box12117_10_gram33_run0_eq : (box12117_10_gram27_right.bind (run row12117Orientation.signs 5 0x5183a7b5517375b9a8b5)) = box12117_10_gram33_run0 := by decide +kernel

private theorem box12117_10_gram33_run : box12117_10_gram27_right.bind (run row12117Orientation.signs 5 0x5183a7b5517375b9a8b5) = box12117_10_gram33_run0 :=
  box12117_10_gram33_run0_eq

private def box12117_10_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_10_gram33_run0 0 0 5 9 (-47045584883691) false).map Grid.toRows)
private def box12117_10_gram33_left : Option (Grid 12) := box12117_10_gram33_leftRows.map Grid.ofRows
private theorem box12117_10_gram33_left_eq : splitChild? row12117Orientation.signs box12117_10_gram33_run0 0 0 5 9 (-47045584883691) false = box12117_10_gram33_left := by decide +kernel

private def box12117_10_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_10_gram33_run0 0 0 5 9 (-47045584883691) true).map Grid.toRows)
private def box12117_10_gram33_right : Option (Grid 12) := box12117_10_gram33_rightRows.map Grid.ofRows
private theorem box12117_10_gram33_right_eq : splitChild? row12117Orientation.signs box12117_10_gram33_run0 0 0 5 9 (-47045584883691) true = box12117_10_gram33_right := by decide +kernel

private def box12117_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_10_gram33_left.bind (run row12117Orientation.signs 29 0x719591a451a4a194a971a194917551b881a7b1a4a194917551b881a7b1a4a194518391a781a7a194a187a976a7b58795917554ba75b9a9b5b495))).map Grid.toRows)
private def box12117_10_gram34_run0 : Option (Grid 12) := box12117_10_gram34_run0Rows.map Grid.ofRows
private theorem box12117_10_gram34_run0_eq : (box12117_10_gram33_left.bind (run row12117Orientation.signs 29 0x719591a451a4a194a971a194917551b881a7b1a4a194917551b881a7b1a4a194518391a781a7a194a187a976a7b58795917554ba75b9a9b5b495)) = box12117_10_gram34_run0 := by decide +kernel

private theorem box12117_10_gram34_run : box12117_10_gram33_left.bind (run row12117Orientation.signs 29 0x719591a451a4a194a971a194917551b881a7b1a4a194917551b881a7b1a4a194518391a781a7a194a187a976a7b58795917554ba75b9a9b5b495) = box12117_10_gram34_run0 :=
  box12117_10_gram34_run0_eq

def box12117_10_gram34 : Tree 12 := .close 29 0x719591a451a4a194a971a194917551b881a7b1a4a194917551b881a7b1a4a194518391a781a7a194a187a976a7b58795917554ba75b9a9b5b495
private theorem box12117_10_gram34_checked : box12117_10_gram34.checkToFrom row12117Orientation.signs (fun _ => false) box12117_10_gram33_left = true :=
  Tree.checkToFrom_close_eq box12117_10_gram34_run (by decide +kernel)

private def box12117_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_10_gram33_right.bind (run row12117Orientation.signs 12 0xa197a987a187a9b5a7b58795a975a19475b97598a9859175))).map Grid.toRows)
private def box12117_10_gram35_run0 : Option (Grid 12) := box12117_10_gram35_run0Rows.map Grid.ofRows
private theorem box12117_10_gram35_run0_eq : (box12117_10_gram33_right.bind (run row12117Orientation.signs 12 0xa197a987a187a9b5a7b58795a975a19475b97598a9859175)) = box12117_10_gram35_run0 := by decide +kernel

private theorem box12117_10_gram35_run : box12117_10_gram33_right.bind (run row12117Orientation.signs 12 0xa197a987a187a9b5a7b58795a975a19475b97598a9859175) = box12117_10_gram35_run0 :=
  box12117_10_gram35_run0_eq

def box12117_10_gram35 : Tree 12 := .close 12 0xa197a987a187a9b5a7b58795a975a19475b97598a9859175
private theorem box12117_10_gram35_checked : box12117_10_gram35.checkToFrom row12117Orientation.signs (fun _ => false) box12117_10_gram33_right = true :=
  Tree.checkToFrom_close_eq box12117_10_gram35_run (by decide +kernel)

def box12117_10_gram33 : Tree 12 := .split 5 0x5183a7b5517375b9a8b5 5 9 (-47045584883691) box12117_10_gram34 box12117_10_gram35
private theorem box12117_10_gram33_checked : box12117_10_gram33.checkToFrom row12117Orientation.signs (fun _ => false) box12117_10_gram27_right = true :=
  Tree.checkToFrom_split_eq box12117_10_gram33_run box12117_10_gram33_left_eq box12117_10_gram33_right_eq box12117_10_gram34_checked box12117_10_gram35_checked

def box12117_10_gram27 : Tree 12 := .split 1 0x7596 5 11 (-92890425014154) box12117_10_gram28 box12117_10_gram33
private theorem box12117_10_gram27_checked : box12117_10_gram27.checkToFrom row12117Orientation.signs (fun _ => false) box12117_10_gram15_right = true :=
  Tree.checkToFrom_split_eq box12117_10_gram27_run box12117_10_gram27_left_eq box12117_10_gram27_right_eq box12117_10_gram28_checked box12117_10_gram33_checked

def box12117_10_gram15 : Tree 12 := .split 1 0x53b8 5 9 (-69685450903132) box12117_10_gram16 box12117_10_gram27
private theorem box12117_10_gram15_checked : box12117_10_gram15.checkToFrom row12117Orientation.signs (fun _ => false) box12117_10_gram14_left = true :=
  Tree.checkToFrom_split_eq box12117_10_gram15_run box12117_10_gram15_left_eq box12117_10_gram15_right_eq box12117_10_gram16_checked box12117_10_gram27_checked

private def box12117_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_10_gram14_right.bind (run row12117Orientation.signs 1 0x82b5))).map Grid.toRows)
private def box12117_10_gram36_run0 : Option (Grid 12) := box12117_10_gram36_run0Rows.map Grid.ofRows
private theorem box12117_10_gram36_run0_eq : (box12117_10_gram14_right.bind (run row12117Orientation.signs 1 0x82b5)) = box12117_10_gram36_run0 := by decide +kernel

private theorem box12117_10_gram36_run : box12117_10_gram14_right.bind (run row12117Orientation.signs 1 0x82b5) = box12117_10_gram36_run0 :=
  box12117_10_gram36_run0_eq

private def box12117_10_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_10_gram36_run0 0 0 5 9 (-69685450903132) false).map Grid.toRows)
private def box12117_10_gram36_left : Option (Grid 12) := box12117_10_gram36_leftRows.map Grid.ofRows
private theorem box12117_10_gram36_left_eq : splitChild? row12117Orientation.signs box12117_10_gram36_run0 0 0 5 9 (-69685450903132) false = box12117_10_gram36_left := by decide +kernel

private def box12117_10_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_10_gram36_run0 0 0 5 9 (-69685450903132) true).map Grid.toRows)
private def box12117_10_gram36_right : Option (Grid 12) := box12117_10_gram36_rightRows.map Grid.ofRows
private theorem box12117_10_gram36_right_eq : splitChild? row12117Orientation.signs box12117_10_gram36_run0 0 0 5 9 (-69685450903132) true = box12117_10_gram36_right := by decide +kernel

private theorem box12117_10_gram37_run : box12117_10_gram36_left.bind (run row12117Orientation.signs 0 0x0) = box12117_10_gram36_left :=
  run_from_zero row12117Orientation.signs 0 box12117_10_gram36_left

private def box12117_10_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_10_gram36_left 0 0 5 11 (-47233954247552) false).map Grid.toRows)
private def box12117_10_gram37_left : Option (Grid 12) := box12117_10_gram37_leftRows.map Grid.ofRows
private theorem box12117_10_gram37_left_eq : splitChild? row12117Orientation.signs box12117_10_gram36_left 0 0 5 11 (-47233954247552) false = box12117_10_gram37_left := by decide +kernel

private def box12117_10_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_10_gram36_left 0 0 5 11 (-47233954247552) true).map Grid.toRows)
private def box12117_10_gram37_right : Option (Grid 12) := box12117_10_gram37_rightRows.map Grid.ofRows
private theorem box12117_10_gram37_right_eq : splitChild? row12117Orientation.signs box12117_10_gram36_left 0 0 5 11 (-47233954247552) true = box12117_10_gram37_right := by decide +kernel

private def box12117_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_10_gram37_left.bind (run row12117Orientation.signs 1 0x65b9))).map Grid.toRows)
private def box12117_10_gram38_run0 : Option (Grid 12) := box12117_10_gram38_run0Rows.map Grid.ofRows
private theorem box12117_10_gram38_run0_eq : (box12117_10_gram37_left.bind (run row12117Orientation.signs 1 0x65b9)) = box12117_10_gram38_run0 := by decide +kernel

private theorem box12117_10_gram38_run : box12117_10_gram37_left.bind (run row12117Orientation.signs 1 0x65b9) = box12117_10_gram38_run0 :=
  box12117_10_gram38_run0_eq

private def box12117_10_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_10_gram38_run0 0 0 5 9 (-92325316922573) false).map Grid.toRows)
private def box12117_10_gram38_left : Option (Grid 12) := box12117_10_gram38_leftRows.map Grid.ofRows
private theorem box12117_10_gram38_left_eq : splitChild? row12117Orientation.signs box12117_10_gram38_run0 0 0 5 9 (-92325316922573) false = box12117_10_gram38_left := by decide +kernel

private def box12117_10_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_10_gram38_run0 0 0 5 9 (-92325316922573) true).map Grid.toRows)
private def box12117_10_gram38_right : Option (Grid 12) := box12117_10_gram38_rightRows.map Grid.ofRows
private theorem box12117_10_gram38_right_eq : splitChild? row12117Orientation.signs box12117_10_gram38_run0 0 0 5 9 (-92325316922573) true = box12117_10_gram38_right := by decide +kernel

private def box12117_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_10_gram38_left.bind (run row12117Orientation.signs 24 0x61a4619461525198a19791a45174a197519791a4a19791a451a4a19791a45497a197a7b575b965b974b97596a9b5b495))).map Grid.toRows)
private def box12117_10_gram39_run0 : Option (Grid 12) := box12117_10_gram39_run0Rows.map Grid.ofRows
private theorem box12117_10_gram39_run0_eq : (box12117_10_gram38_left.bind (run row12117Orientation.signs 24 0x61a4619461525198a19791a45174a197519791a4a19791a451a4a19791a45497a197a7b575b965b974b97596a9b5b495)) = box12117_10_gram39_run0 := by decide +kernel

private theorem box12117_10_gram39_run : box12117_10_gram38_left.bind (run row12117Orientation.signs 24 0x61a4619461525198a19791a45174a197519791a4a19791a451a4a19791a45497a197a7b575b965b974b97596a9b5b495) = box12117_10_gram39_run0 :=
  box12117_10_gram39_run0_eq

def box12117_10_gram39 : Tree 12 := .close 24 0x61a4619461525198a19791a45174a197519791a4a19791a451a4a19791a45497a197a7b575b965b974b97596a9b5b495
private theorem box12117_10_gram39_checked : box12117_10_gram39.checkToFrom row12117Orientation.signs (fun _ => false) box12117_10_gram38_left = true :=
  Tree.checkToFrom_close_eq box12117_10_gram39_run (by decide +kernel)

private def box12117_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_10_gram38_right.bind (run row12117Orientation.signs 6 0x91755120517375b953b87596))).map Grid.toRows)
private def box12117_10_gram40_run0 : Option (Grid 12) := box12117_10_gram40_run0Rows.map Grid.ofRows
private theorem box12117_10_gram40_run0_eq : (box12117_10_gram38_right.bind (run row12117Orientation.signs 6 0x91755120517375b953b87596)) = box12117_10_gram40_run0 := by decide +kernel

private theorem box12117_10_gram40_run : box12117_10_gram38_right.bind (run row12117Orientation.signs 6 0x91755120517375b953b87596) = box12117_10_gram40_run0 :=
  box12117_10_gram40_run0_eq

private def box12117_10_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_10_gram40_run0 0 0 5 11 (-58648071939203) false).map Grid.toRows)
private def box12117_10_gram40_left : Option (Grid 12) := box12117_10_gram40_leftRows.map Grid.ofRows
private theorem box12117_10_gram40_left_eq : splitChild? row12117Orientation.signs box12117_10_gram40_run0 0 0 5 11 (-58648071939203) false = box12117_10_gram40_left := by decide +kernel

private def box12117_10_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_10_gram40_run0 0 0 5 11 (-58648071939203) true).map Grid.toRows)
private def box12117_10_gram40_right : Option (Grid 12) := box12117_10_gram40_rightRows.map Grid.ofRows
private theorem box12117_10_gram40_right_eq : splitChild? row12117Orientation.signs box12117_10_gram40_run0 0 0 5 11 (-58648071939203) true = box12117_10_gram40_right := by decide +kernel

private def box12117_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_10_gram40_left.bind (run row12117Orientation.signs 7 0xa19791a4a194a197a976a9b5a7b5))).map Grid.toRows)
private def box12117_10_gram41_run0 : Option (Grid 12) := box12117_10_gram41_run0Rows.map Grid.ofRows
private theorem box12117_10_gram41_run0_eq : (box12117_10_gram40_left.bind (run row12117Orientation.signs 7 0xa19791a4a194a197a976a9b5a7b5)) = box12117_10_gram41_run0 := by decide +kernel

private theorem box12117_10_gram41_run : box12117_10_gram40_left.bind (run row12117Orientation.signs 7 0xa19791a4a194a197a976a9b5a7b5) = box12117_10_gram41_run0 :=
  box12117_10_gram41_run0_eq

def box12117_10_gram41 : Tree 12 := .close 7 0xa19791a4a194a197a976a9b5a7b5
private theorem box12117_10_gram41_checked : box12117_10_gram41.checkToFrom row12117Orientation.signs (fun _ => false) box12117_10_gram40_left = true :=
  Tree.checkToFrom_close_eq box12117_10_gram41_run (by decide +kernel)

private def box12117_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_10_gram40_right.bind (run row12117Orientation.signs 10 0xa197a7b591a4a19475b991a7a197a9b5a7b5a194))).map Grid.toRows)
private def box12117_10_gram42_run0 : Option (Grid 12) := box12117_10_gram42_run0Rows.map Grid.ofRows
private theorem box12117_10_gram42_run0_eq : (box12117_10_gram40_right.bind (run row12117Orientation.signs 10 0xa197a7b591a4a19475b991a7a197a9b5a7b5a194)) = box12117_10_gram42_run0 := by decide +kernel

private theorem box12117_10_gram42_run : box12117_10_gram40_right.bind (run row12117Orientation.signs 10 0xa197a7b591a4a19475b991a7a197a9b5a7b5a194) = box12117_10_gram42_run0 :=
  box12117_10_gram42_run0_eq

def box12117_10_gram42 : Tree 12 := .close 10 0xa197a7b591a4a19475b991a7a197a9b5a7b5a194
private theorem box12117_10_gram42_checked : box12117_10_gram42.checkToFrom row12117Orientation.signs (fun _ => false) box12117_10_gram40_right = true :=
  Tree.checkToFrom_close_eq box12117_10_gram42_run (by decide +kernel)

def box12117_10_gram40 : Tree 12 := .split 6 0x91755120517375b953b87596 5 11 (-58648071939203) box12117_10_gram41 box12117_10_gram42
private theorem box12117_10_gram40_checked : box12117_10_gram40.checkToFrom row12117Orientation.signs (fun _ => false) box12117_10_gram38_right = true :=
  Tree.checkToFrom_split_eq box12117_10_gram40_run box12117_10_gram40_left_eq box12117_10_gram40_right_eq box12117_10_gram41_checked box12117_10_gram42_checked

def box12117_10_gram38 : Tree 12 := .split 1 0x65b9 5 9 (-92325316922573) box12117_10_gram39 box12117_10_gram40
private theorem box12117_10_gram38_checked : box12117_10_gram38.checkToFrom row12117Orientation.signs (fun _ => false) box12117_10_gram37_left = true :=
  Tree.checkToFrom_split_eq box12117_10_gram38_run box12117_10_gram38_left_eq box12117_10_gram38_right_eq box12117_10_gram39_checked box12117_10_gram40_checked

private def box12117_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_10_gram37_right.bind (run row12117Orientation.signs 10 0x429692b5927672b5729575b99285756465b982b5))).map Grid.toRows)
private def box12117_10_gram43_run0 : Option (Grid 12) := box12117_10_gram43_run0Rows.map Grid.ofRows
private theorem box12117_10_gram43_run0_eq : (box12117_10_gram37_right.bind (run row12117Orientation.signs 10 0x429692b5927672b5729575b99285756465b982b5)) = box12117_10_gram43_run0 := by decide +kernel

private theorem box12117_10_gram43_run : box12117_10_gram37_right.bind (run row12117Orientation.signs 10 0x429692b5927672b5729575b99285756465b982b5) = box12117_10_gram43_run0 :=
  box12117_10_gram43_run0_eq

private def box12117_10_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_10_gram43_run0 0 0 5 9 (-92325316922573) false).map Grid.toRows)
private def box12117_10_gram43_left : Option (Grid 12) := box12117_10_gram43_leftRows.map Grid.ofRows
private theorem box12117_10_gram43_left_eq : splitChild? row12117Orientation.signs box12117_10_gram43_run0 0 0 5 9 (-92325316922573) false = box12117_10_gram43_left := by decide +kernel

private def box12117_10_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_10_gram43_run0 0 0 5 9 (-92325316922573) true).map Grid.toRows)
private def box12117_10_gram43_right : Option (Grid 12) := box12117_10_gram43_rightRows.map Grid.ofRows
private theorem box12117_10_gram43_right_eq : splitChild? row12117Orientation.signs box12117_10_gram43_run0 0 0 5 9 (-92325316922573) true = box12117_10_gram43_right := by decide +kernel

private def box12117_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_10_gram43_left.bind (run row12117Orientation.signs 20 0x754151b7b1975197b1a491a451a4a1945497a197917551a45173a7b975b974b9b4a953b8a796a9b5))).map Grid.toRows)
private def box12117_10_gram44_run0 : Option (Grid 12) := box12117_10_gram44_run0Rows.map Grid.ofRows
private theorem box12117_10_gram44_run0_eq : (box12117_10_gram43_left.bind (run row12117Orientation.signs 20 0x754151b7b1975197b1a491a451a4a1945497a197917551a45173a7b975b974b9b4a953b8a796a9b5)) = box12117_10_gram44_run0 := by decide +kernel

private theorem box12117_10_gram44_run : box12117_10_gram43_left.bind (run row12117Orientation.signs 20 0x754151b7b1975197b1a491a451a4a1945497a197917551a45173a7b975b974b9b4a953b8a796a9b5) = box12117_10_gram44_run0 :=
  box12117_10_gram44_run0_eq

def box12117_10_gram44 : Tree 12 := .close 20 0x754151b7b1975197b1a491a451a4a1945497a197917551a45173a7b975b974b9b4a953b8a796a9b5
private theorem box12117_10_gram44_checked : box12117_10_gram44.checkToFrom row12117Orientation.signs (fun _ => false) box12117_10_gram43_left = true :=
  Tree.checkToFrom_close_eq box12117_10_gram44_run (by decide +kernel)

private def box12117_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_10_gram43_right.bind (run row12117Orientation.signs 24 0x42717451425172312130321042b951972197927672959175517353b221305120321075b954b9b4a921977296a9b592b5))).map Grid.toRows)
private def box12117_10_gram45_run0 : Option (Grid 12) := box12117_10_gram45_run0Rows.map Grid.ofRows
private theorem box12117_10_gram45_run0_eq : (box12117_10_gram43_right.bind (run row12117Orientation.signs 24 0x42717451425172312130321042b951972197927672959175517353b221305120321075b954b9b4a921977296a9b592b5)) = box12117_10_gram45_run0 := by decide +kernel

private theorem box12117_10_gram45_run : box12117_10_gram43_right.bind (run row12117Orientation.signs 24 0x42717451425172312130321042b951972197927672959175517353b221305120321075b954b9b4a921977296a9b592b5) = box12117_10_gram45_run0 :=
  box12117_10_gram45_run0_eq

def box12117_10_gram45 : Tree 12 := .close 24 0x42717451425172312130321042b951972197927672959175517353b221305120321075b954b9b4a921977296a9b592b5
private theorem box12117_10_gram45_checked : box12117_10_gram45.checkToFrom row12117Orientation.signs (fun _ => false) box12117_10_gram43_right = true :=
  Tree.checkToFrom_close_eq box12117_10_gram45_run (by decide +kernel)

def box12117_10_gram43 : Tree 12 := .split 10 0x429692b5927672b5729575b99285756465b982b5 5 9 (-92325316922573) box12117_10_gram44 box12117_10_gram45
private theorem box12117_10_gram43_checked : box12117_10_gram43.checkToFrom row12117Orientation.signs (fun _ => false) box12117_10_gram37_right = true :=
  Tree.checkToFrom_split_eq box12117_10_gram43_run box12117_10_gram43_left_eq box12117_10_gram43_right_eq box12117_10_gram44_checked box12117_10_gram45_checked

def box12117_10_gram37 : Tree 12 := .split 0 0x0 5 11 (-47233954247552) box12117_10_gram38 box12117_10_gram43
private theorem box12117_10_gram37_checked : box12117_10_gram37.checkToFrom row12117Orientation.signs (fun _ => false) box12117_10_gram36_left = true :=
  Tree.checkToFrom_split_eq box12117_10_gram37_run box12117_10_gram37_left_eq box12117_10_gram37_right_eq box12117_10_gram38_checked box12117_10_gram43_checked

private def box12117_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_10_gram36_right.bind (run row12117Orientation.signs 32 0xa471a751745175315497519795877195a16453b251b2613221305120321075b96197219772959175b1a4a164517353b2b13261322130512032102197958792b587957295a194b1976197927672959175517375b9759665b975989285))).map Grid.toRows)
private def box12117_10_gram46_run0 : Option (Grid 12) := box12117_10_gram46_run0Rows.map Grid.ofRows
private theorem box12117_10_gram46_run0_eq : (box12117_10_gram36_right.bind (run row12117Orientation.signs 32 0xa471a751745175315497519795877195a16453b251b2613221305120321075b96197219772959175b1a4a164517353b2b13261322130512032102197958792b587957295a194b1976197927672959175517375b9759665b975989285)) = box12117_10_gram46_run0 := by decide +kernel

private def box12117_10_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_10_gram46_run0.bind (run row12117Orientation.signs 14 0xa471a751745175315497519795877195a16453b251b2613221305120))).map Grid.toRows)
private def box12117_10_gram46_run32 : Option (Grid 12) := box12117_10_gram46_run32Rows.map Grid.ofRows
private theorem box12117_10_gram46_run32_eq : (box12117_10_gram46_run0.bind (run row12117Orientation.signs 14 0xa471a751745175315497519795877195a16453b251b2613221305120)) = box12117_10_gram46_run32 := by decide +kernel

private theorem box12117_10_gram46_run : box12117_10_gram36_right.bind (run row12117Orientation.signs 46 0xa471a751745175315497519795877195a16453b251b2613221305120321075b96197219772959175b1a4a164517353b2b13261322130512032102197958792b587957295a194b1976197927672959175517375b9759665b975989285) = box12117_10_gram46_run32 :=
  run_from_eq row12117Orientation.signs 32 14 0xa471a751745175315497519795877195a16453b251b2613221305120321075b96197219772959175b1a4a164517353b2b13261322130512032102197958792b587957295a194b1976197927672959175517375b9759665b975989285 box12117_10_gram46_run0_eq (box12117_10_gram46_run32_eq)

def box12117_10_gram46 : Tree 12 := .close 46 0xa471a751745175315497519795877195a16453b251b2613221305120321075b96197219772959175b1a4a164517353b2b13261322130512032102197958792b587957295a194b1976197927672959175517375b9759665b975989285
private theorem box12117_10_gram46_checked : box12117_10_gram46.checkToFrom row12117Orientation.signs (fun _ => false) box12117_10_gram36_right = true :=
  Tree.checkToFrom_close_eq box12117_10_gram46_run (by decide +kernel)

def box12117_10_gram36 : Tree 12 := .split 1 0x82b5 5 9 (-69685450903132) box12117_10_gram37 box12117_10_gram46
private theorem box12117_10_gram36_checked : box12117_10_gram36.checkToFrom row12117Orientation.signs (fun _ => false) box12117_10_gram14_right = true :=
  Tree.checkToFrom_split_eq box12117_10_gram36_run box12117_10_gram36_left_eq box12117_10_gram36_right_eq box12117_10_gram37_checked box12117_10_gram46_checked

def box12117_10_gram14 : Tree 12 := .split 0 0x0 5 11 (-70062189630853) box12117_10_gram15 box12117_10_gram36
private theorem box12117_10_gram14_checked : box12117_10_gram14.checkToFrom row12117Orientation.signs (fun _ => false) box12117_10_gram6_right = true :=
  Tree.checkToFrom_split_eq box12117_10_gram14_run box12117_10_gram14_left_eq box12117_10_gram14_right_eq box12117_10_gram15_checked box12117_10_gram36_checked

def box12117_10_gram6 : Tree 12 := .split 0 0x0 5 9 (-114965182942013) box12117_10_gram7 box12117_10_gram14
private theorem box12117_10_gram6_checked : box12117_10_gram6.checkToFrom row12117Orientation.signs (fun _ => false) box12117_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box12117_10_gram6_run box12117_10_gram6_left_eq box12117_10_gram6_right_eq box12117_10_gram7_checked box12117_10_gram14_checked

def box12117_10_gram0 : Tree 12 := .split 15 0x81732130321063b774a687b3a7b86197b3877496a96487b3b08340312130 5 11 (-115718660397455) box12117_10_gram1 box12117_10_gram6
private theorem box12117_10_gram0_checked : box12117_10_gram0.checkToFrom row12117Orientation.signs (fun _ => false) box12117_10_start = true :=
  Tree.checkToFrom_split_eq box12117_10_gram0_run box12117_10_gram0_left_eq box12117_10_gram0_right_eq box12117_10_gram1_checked box12117_10_gram6_checked

def box12117_10 : CoherenceTree 12 := .box box12117_10_gram0

theorem box12117_10_checked : box12117_10.withAngles row12117Pattern row12117Orientation.signs row12117Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12117Pattern) (s := row12117Orientation.signs) (cuts := row12117Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box12117_10_gram0)
    box12117_10_start_eq box12117_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
