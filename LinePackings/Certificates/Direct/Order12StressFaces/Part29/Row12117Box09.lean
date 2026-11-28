module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12117Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12117Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12117 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12117_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12117Pattern row12117Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box12117_9_start : Option (Grid 12) := box12117_9_startRows.map Grid.ofRows
private theorem box12117_9_start_eq : (some (angleStart row12117Pattern row12117Cuts (207112806300908, 207482242207841))) = box12117_9_start := by decide +kernel

private def box12117_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_9_start.bind (run row12117Orientation.signs 18 0x213032102130817374a687b33210a7b853b863b7b387b4a67496a96487b3b08340312130))).map Grid.toRows)
private def box12117_9_gram0_run0 : Option (Grid 12) := box12117_9_gram0_run0Rows.map Grid.ofRows
private theorem box12117_9_gram0_run0_eq : (box12117_9_start.bind (run row12117Orientation.signs 18 0x213032102130817374a687b33210a7b853b863b7b387b4a67496a96487b3b08340312130)) = box12117_9_gram0_run0 := by decide +kernel

private theorem box12117_9_gram0_run : box12117_9_start.bind (run row12117Orientation.signs 18 0x213032102130817374a687b33210a7b853b863b7b387b4a67496a96487b3b08340312130) = box12117_9_gram0_run0 :=
  box12117_9_gram0_run0_eq

private def box12117_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_9_gram0_run0 0 0 5 11 (-115389914178890) false).map Grid.toRows)
private def box12117_9_gram0_left : Option (Grid 12) := box12117_9_gram0_leftRows.map Grid.ofRows
private theorem box12117_9_gram0_left_eq : splitChild? row12117Orientation.signs box12117_9_gram0_run0 0 0 5 11 (-115389914178890) false = box12117_9_gram0_left := by decide +kernel

private def box12117_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_9_gram0_run0 0 0 5 11 (-115389914178890) true).map Grid.toRows)
private def box12117_9_gram0_right : Option (Grid 12) := box12117_9_gram0_rightRows.map Grid.ofRows
private theorem box12117_9_gram0_right_eq : splitChild? row12117Orientation.signs box12117_9_gram0_run0 0 0 5 11 (-115389914178890) true = box12117_9_gram0_right := by decide +kernel

private def box12117_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_9_gram0_left.bind (run row12117Orientation.signs 10 0x87b372b8b38782b587b995b853b8b5a8a8b5b8a5))).map Grid.toRows)
private def box12117_9_gram1_run0 : Option (Grid 12) := box12117_9_gram1_run0Rows.map Grid.ofRows
private theorem box12117_9_gram1_run0_eq : (box12117_9_gram0_left.bind (run row12117Orientation.signs 10 0x87b372b8b38782b587b995b853b8b5a8a8b5b8a5)) = box12117_9_gram1_run0 := by decide +kernel

private theorem box12117_9_gram1_run : box12117_9_gram0_left.bind (run row12117Orientation.signs 10 0x87b372b8b38782b587b995b853b8b5a8a8b5b8a5) = box12117_9_gram1_run0 :=
  box12117_9_gram1_run0_eq

private def box12117_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_9_gram1_run0 0 0 5 9 (-61550305373588) false).map Grid.toRows)
private def box12117_9_gram1_left : Option (Grid 12) := box12117_9_gram1_leftRows.map Grid.ofRows
private theorem box12117_9_gram1_left_eq : splitChild? row12117Orientation.signs box12117_9_gram1_run0 0 0 5 9 (-61550305373588) false = box12117_9_gram1_left := by decide +kernel

private def box12117_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_9_gram1_run0 0 0 5 9 (-61550305373588) true).map Grid.toRows)
private def box12117_9_gram1_right : Option (Grid 12) := box12117_9_gram1_rightRows.map Grid.ofRows
private theorem box12117_9_gram1_right_eq : splitChild? row12117Orientation.signs box12117_9_gram1_run0 0 0 5 9 (-61550305373588) true = box12117_9_gram1_right := by decide +kernel

private def box12117_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_9_gram1_left.bind (run row12117Orientation.signs 32 0x431040b990b843a6b085a36490645064b054605440314310a3b843a6a8b5403154baa3b8b5a863b743a6a8b5b372a3b832b850b8b5a8a8b582b563b7b596b37265b9729692b5b4953285))).map Grid.toRows)
private def box12117_9_gram2_run0 : Option (Grid 12) := box12117_9_gram2_run0Rows.map Grid.ofRows
private theorem box12117_9_gram2_run0_eq : (box12117_9_gram1_left.bind (run row12117Orientation.signs 32 0x431040b990b843a6b085a36490645064b054605440314310a3b843a6a8b5403154baa3b8b5a863b743a6a8b5b372a3b832b850b8b5a8a8b582b563b7b596b37265b9729692b5b4953285)) = box12117_9_gram2_run0 := by decide +kernel

private def box12117_9_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_9_gram2_run0.bind (run row12117Orientation.signs 5 0x431040b990b843a6b085))).map Grid.toRows)
private def box12117_9_gram2_run32 : Option (Grid 12) := box12117_9_gram2_run32Rows.map Grid.ofRows
private theorem box12117_9_gram2_run32_eq : (box12117_9_gram2_run0.bind (run row12117Orientation.signs 5 0x431040b990b843a6b085)) = box12117_9_gram2_run32 := by decide +kernel

private theorem box12117_9_gram2_run : box12117_9_gram1_left.bind (run row12117Orientation.signs 37 0x431040b990b843a6b085a36490645064b054605440314310a3b843a6a8b5403154baa3b8b5a863b743a6a8b5b372a3b832b850b8b5a8a8b582b563b7b596b37265b9729692b5b4953285) = box12117_9_gram2_run32 :=
  run_from_eq row12117Orientation.signs 32 5 0x431040b990b843a6b085a36490645064b054605440314310a3b843a6a8b5403154baa3b8b5a863b743a6a8b5b372a3b832b850b8b5a8a8b582b563b7b596b37265b9729692b5b4953285 box12117_9_gram2_run0_eq (box12117_9_gram2_run32_eq)

def box12117_9_gram2 : Tree 12 := .close 37 0x431040b990b843a6b085a36490645064b054605440314310a3b843a6a8b5403154baa3b8b5a863b743a6a8b5b372a3b832b850b8b5a8a8b582b563b7b596b37265b9729692b5b4953285
private theorem box12117_9_gram2_checked : box12117_9_gram2.checkToFrom row12117Orientation.signs (fun _ => false) box12117_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box12117_9_gram2_run (by decide +kernel)

private def box12117_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_9_gram1_right.bind (run row12117Orientation.signs 3 0x75b9a7b87596))).map Grid.toRows)
private def box12117_9_gram3_run0 : Option (Grid 12) := box12117_9_gram3_run0Rows.map Grid.ofRows
private theorem box12117_9_gram3_run0_eq : (box12117_9_gram1_right.bind (run row12117Orientation.signs 3 0x75b9a7b87596)) = box12117_9_gram3_run0 := by decide +kernel

private theorem box12117_9_gram3_run : box12117_9_gram1_right.bind (run row12117Orientation.signs 3 0x75b9a7b87596) = box12117_9_gram3_run0 :=
  box12117_9_gram3_run0_eq

private def box12117_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_9_gram3_run0 0 0 5 11 (-138823036579557) false).map Grid.toRows)
private def box12117_9_gram3_left : Option (Grid 12) := box12117_9_gram3_leftRows.map Grid.ofRows
private theorem box12117_9_gram3_left_eq : splitChild? row12117Orientation.signs box12117_9_gram3_run0 0 0 5 11 (-138823036579557) false = box12117_9_gram3_left := by decide +kernel

private def box12117_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_9_gram3_run0 0 0 5 11 (-138823036579557) true).map Grid.toRows)
private def box12117_9_gram3_right : Option (Grid 12) := box12117_9_gram3_rightRows.map Grid.ofRows
private theorem box12117_9_gram3_right_eq : splitChild? row12117Orientation.signs box12117_9_gram3_run0 0 0 5 11 (-138823036579557) true = box12117_9_gram3_right := by decide +kernel

private def box12117_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_9_gram3_left.bind (run row12117Orientation.signs 1 0xb8a5))).map Grid.toRows)
private def box12117_9_gram4_run0 : Option (Grid 12) := box12117_9_gram4_run0Rows.map Grid.ofRows
private theorem box12117_9_gram4_run0_eq : (box12117_9_gram3_left.bind (run row12117Orientation.signs 1 0xb8a5)) = box12117_9_gram4_run0 := by decide +kernel

private theorem box12117_9_gram4_run : box12117_9_gram3_left.bind (run row12117Orientation.signs 1 0xb8a5) = box12117_9_gram4_run0 :=
  box12117_9_gram4_run0_eq

def box12117_9_gram4 : Tree 12 := .close 1 0xb8a5
private theorem box12117_9_gram4_checked : box12117_9_gram4.checkToFrom row12117Orientation.signs (fun _ => false) box12117_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box12117_9_gram4_run (by decide +kernel)

private def box12117_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_9_gram3_right.bind (run row12117Orientation.signs 32 0x51ba5198b1975197b1769176b1a461a46194a197619791a451a4a19791a4a985a187a8b5a7b5a9b8b5a8a8b5b5a8a8b5b5a8a8b5b5a8a8b5b5a8a8b5b5a8a8b5b5a8a8b5))).map Grid.toRows)
private def box12117_9_gram5_run0 : Option (Grid 12) := box12117_9_gram5_run0Rows.map Grid.ofRows
private theorem box12117_9_gram5_run0_eq : (box12117_9_gram3_right.bind (run row12117Orientation.signs 32 0x51ba5198b1975197b1769176b1a461a46194a197619791a451a4a19791a4a985a187a8b5a7b5a9b8b5a8a8b5b5a8a8b5b5a8a8b5b5a8a8b5b5a8a8b5b5a8a8b5b5a8a8b5)) = box12117_9_gram5_run0 := by decide +kernel

private def box12117_9_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_9_gram5_run0.bind (run row12117Orientation.signs 2 0x51ba5198))).map Grid.toRows)
private def box12117_9_gram5_run32 : Option (Grid 12) := box12117_9_gram5_run32Rows.map Grid.ofRows
private theorem box12117_9_gram5_run32_eq : (box12117_9_gram5_run0.bind (run row12117Orientation.signs 2 0x51ba5198)) = box12117_9_gram5_run32 := by decide +kernel

private theorem box12117_9_gram5_run : box12117_9_gram3_right.bind (run row12117Orientation.signs 34 0x51ba5198b1975197b1769176b1a461a46194a197619791a451a4a19791a4a985a187a8b5a7b5a9b8b5a8a8b5b5a8a8b5b5a8a8b5b5a8a8b5b5a8a8b5b5a8a8b5b5a8a8b5) = box12117_9_gram5_run32 :=
  run_from_eq row12117Orientation.signs 32 2 0x51ba5198b1975197b1769176b1a461a46194a197619791a451a4a19791a4a985a187a8b5a7b5a9b8b5a8a8b5b5a8a8b5b5a8a8b5b5a8a8b5b5a8a8b5b5a8a8b5b5a8a8b5 box12117_9_gram5_run0_eq (box12117_9_gram5_run32_eq)

def box12117_9_gram5 : Tree 12 := .close 34 0x51ba5198b1975197b1769176b1a461a46194a197619791a451a4a19791a4a985a187a8b5a7b5a9b8b5a8a8b5b5a8a8b5b5a8a8b5b5a8a8b5b5a8a8b5b5a8a8b5b5a8a8b5
private theorem box12117_9_gram5_checked : box12117_9_gram5.checkToFrom row12117Orientation.signs (fun _ => false) box12117_9_gram3_right = true :=
  Tree.checkToFrom_close_eq box12117_9_gram5_run (by decide +kernel)

def box12117_9_gram3 : Tree 12 := .split 3 0x75b9a7b87596 5 11 (-138823036579557) box12117_9_gram4 box12117_9_gram5
private theorem box12117_9_gram3_checked : box12117_9_gram3.checkToFrom row12117Orientation.signs (fun _ => false) box12117_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box12117_9_gram3_run box12117_9_gram3_left_eq box12117_9_gram3_right_eq box12117_9_gram4_checked box12117_9_gram5_checked

def box12117_9_gram1 : Tree 12 := .split 10 0x87b372b8b38782b587b995b853b8b5a8a8b5b8a5 5 9 (-61550305373588) box12117_9_gram2 box12117_9_gram3
private theorem box12117_9_gram1_checked : box12117_9_gram1.checkToFrom row12117Orientation.signs (fun _ => false) box12117_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box12117_9_gram1_run box12117_9_gram1_left_eq box12117_9_gram1_right_eq box12117_9_gram2_checked box12117_9_gram3_checked

private theorem box12117_9_gram6_run : box12117_9_gram0_right.bind (run row12117Orientation.signs 0 0x0) = box12117_9_gram0_right :=
  run_from_zero row12117Orientation.signs 0 box12117_9_gram0_right

private def box12117_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_9_gram0_right 0 0 5 9 (-114872357371954) false).map Grid.toRows)
private def box12117_9_gram6_left : Option (Grid 12) := box12117_9_gram6_leftRows.map Grid.ofRows
private theorem box12117_9_gram6_left_eq : splitChild? row12117Orientation.signs box12117_9_gram0_right 0 0 5 9 (-114872357371954) false = box12117_9_gram6_left := by decide +kernel

private def box12117_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_9_gram0_right 0 0 5 9 (-114872357371954) true).map Grid.toRows)
private def box12117_9_gram6_right : Option (Grid 12) := box12117_9_gram6_rightRows.map Grid.ofRows
private theorem box12117_9_gram6_right_eq : splitChild? row12117Orientation.signs box12117_9_gram0_right 0 0 5 9 (-114872357371954) true = box12117_9_gram6_right := by decide +kernel

private theorem box12117_9_gram7_run : box12117_9_gram6_left.bind (run row12117Orientation.signs 0 0x0) = box12117_9_gram6_left :=
  run_from_zero row12117Orientation.signs 0 box12117_9_gram6_left

private def box12117_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_9_gram6_left 0 0 5 11 (-69353660520402) false).map Grid.toRows)
private def box12117_9_gram7_left : Option (Grid 12) := box12117_9_gram7_leftRows.map Grid.ofRows
private theorem box12117_9_gram7_left_eq : splitChild? row12117Orientation.signs box12117_9_gram6_left 0 0 5 11 (-69353660520402) false = box12117_9_gram7_left := by decide +kernel

private def box12117_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_9_gram6_left 0 0 5 11 (-69353660520402) true).map Grid.toRows)
private def box12117_9_gram7_right : Option (Grid 12) := box12117_9_gram7_rightRows.map Grid.ofRows
private theorem box12117_9_gram7_right_eq : splitChild? row12117Orientation.signs box12117_9_gram6_left 0 0 5 11 (-69353660520402) true = box12117_9_gram7_right := by decide +kernel

private def box12117_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_9_gram7_left.bind (run row12117Orientation.signs 10 0x3120219772969174725454ba75b974b992b5b495))).map Grid.toRows)
private def box12117_9_gram8_run0 : Option (Grid 12) := box12117_9_gram8_run0Rows.map Grid.ofRows
private theorem box12117_9_gram8_run0_eq : (box12117_9_gram7_left.bind (run row12117Orientation.signs 10 0x3120219772969174725454ba75b974b992b5b495)) = box12117_9_gram8_run0 := by decide +kernel

private theorem box12117_9_gram8_run : box12117_9_gram7_left.bind (run row12117Orientation.signs 10 0x3120219772969174725454ba75b974b992b5b495) = box12117_9_gram8_run0 :=
  box12117_9_gram8_run0_eq

def box12117_9_gram8 : Tree 12 := .close 10 0x3120219772969174725454ba75b974b992b5b495
private theorem box12117_9_gram8_checked : box12117_9_gram8.checkToFrom row12117Orientation.signs (fun _ => false) box12117_9_gram7_left = true :=
  Tree.checkToFrom_close_eq box12117_9_gram8_run (by decide +kernel)

private theorem box12117_9_gram9_run : box12117_9_gram7_right.bind (run row12117Orientation.signs 0 0x0) = box12117_9_gram7_right :=
  run_from_zero row12117Orientation.signs 0 box12117_9_gram7_right

private def box12117_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_9_gram7_right 0 0 5 9 (-160649832626974) false).map Grid.toRows)
private def box12117_9_gram9_left : Option (Grid 12) := box12117_9_gram9_leftRows.map Grid.ofRows
private theorem box12117_9_gram9_left_eq : splitChild? row12117Orientation.signs box12117_9_gram7_right 0 0 5 9 (-160649832626974) false = box12117_9_gram9_left := by decide +kernel

private def box12117_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_9_gram7_right 0 0 5 9 (-160649832626974) true).map Grid.toRows)
private def box12117_9_gram9_right : Option (Grid 12) := box12117_9_gram9_rightRows.map Grid.ofRows
private theorem box12117_9_gram9_right_eq : splitChild? row12117Orientation.signs box12117_9_gram7_right 0 0 5 9 (-160649832626974) true = box12117_9_gram9_right := by decide +kernel

private def box12117_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_9_gram9_left.bind (run row12117Orientation.signs 1 0xa095))).map Grid.toRows)
private def box12117_9_gram10_run0 : Option (Grid 12) := box12117_9_gram10_run0Rows.map Grid.ofRows
private theorem box12117_9_gram10_run0_eq : (box12117_9_gram9_left.bind (run row12117Orientation.signs 1 0xa095)) = box12117_9_gram10_run0 := by decide +kernel

private theorem box12117_9_gram10_run : box12117_9_gram9_left.bind (run row12117Orientation.signs 1 0xa095) = box12117_9_gram10_run0 :=
  box12117_9_gram10_run0_eq

def box12117_9_gram10 : Tree 12 := .close 1 0xa095
private theorem box12117_9_gram10_checked : box12117_9_gram10.checkToFrom row12117Orientation.signs (fun _ => false) box12117_9_gram9_left = true :=
  Tree.checkToFrom_close_eq box12117_9_gram10_run (by decide +kernel)

private def box12117_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_9_gram9_right.bind (run row12117Orientation.signs 1 0x75b9))).map Grid.toRows)
private def box12117_9_gram11_run0 : Option (Grid 12) := box12117_9_gram11_run0Rows.map Grid.ofRows
private theorem box12117_9_gram11_run0_eq : (box12117_9_gram9_right.bind (run row12117Orientation.signs 1 0x75b9)) = box12117_9_gram11_run0 := by decide +kernel

private theorem box12117_9_gram11_run : box12117_9_gram9_right.bind (run row12117Orientation.signs 1 0x75b9) = box12117_9_gram11_run0 :=
  box12117_9_gram11_run0_eq

private def box12117_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_9_gram11_run0 0 0 5 11 (-46335533691158) false).map Grid.toRows)
private def box12117_9_gram11_left : Option (Grid 12) := box12117_9_gram11_leftRows.map Grid.ofRows
private theorem box12117_9_gram11_left_eq : splitChild? row12117Orientation.signs box12117_9_gram11_run0 0 0 5 11 (-46335533691158) false = box12117_9_gram11_left := by decide +kernel

private def box12117_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_9_gram11_run0 0 0 5 11 (-46335533691158) true).map Grid.toRows)
private def box12117_9_gram11_right : Option (Grid 12) := box12117_9_gram11_rightRows.map Grid.ofRows
private theorem box12117_9_gram11_right_eq : splitChild? row12117Orientation.signs box12117_9_gram11_run0 0 0 5 11 (-46335533691158) true = box12117_9_gram11_right := by decide +kernel

private def box12117_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_9_gram11_left.bind (run row12117Orientation.signs 27 0x621021b5b1a461a4517460315198a197b176b1a461a47594619451949174a197619791a4a197a96454baa7b974b964b9a796a9b5b495))).map Grid.toRows)
private def box12117_9_gram12_run0 : Option (Grid 12) := box12117_9_gram12_run0Rows.map Grid.ofRows
private theorem box12117_9_gram12_run0_eq : (box12117_9_gram11_left.bind (run row12117Orientation.signs 27 0x621021b5b1a461a4517460315198a197b176b1a461a47594619451949174a197619791a4a197a96454baa7b974b964b9a796a9b5b495)) = box12117_9_gram12_run0 := by decide +kernel

private theorem box12117_9_gram12_run : box12117_9_gram11_left.bind (run row12117Orientation.signs 27 0x621021b5b1a461a4517460315198a197b176b1a461a47594619451949174a197619791a4a197a96454baa7b974b964b9a796a9b5b495) = box12117_9_gram12_run0 :=
  box12117_9_gram12_run0_eq

def box12117_9_gram12 : Tree 12 := .close 27 0x621021b5b1a461a4517460315198a197b176b1a461a47594619451949174a197619791a4a197a96454baa7b974b964b9a796a9b5b495
private theorem box12117_9_gram12_checked : box12117_9_gram12.checkToFrom row12117Orientation.signs (fun _ => false) box12117_9_gram11_left = true :=
  Tree.checkToFrom_close_eq box12117_9_gram12_run (by decide +kernel)

private def box12117_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_9_gram11_right.bind (run row12117Orientation.signs 32 0x21b5b1a45174518353b281b22130321075baa7b921b85497a1975197b176b1a461a4619451949174a96475baa7b974b964b9b4a9a197619791a4a197a964a7b964b9b4a9a796a9b582b5))).map Grid.toRows)
private def box12117_9_gram13_run0 : Option (Grid 12) := box12117_9_gram13_run0Rows.map Grid.ofRows
private theorem box12117_9_gram13_run0_eq : (box12117_9_gram11_right.bind (run row12117Orientation.signs 32 0x21b5b1a45174518353b281b22130321075baa7b921b85497a1975197b176b1a461a4619451949174a96475baa7b974b964b9b4a9a197619791a4a197a964a7b964b9b4a9a796a9b582b5)) = box12117_9_gram13_run0 := by decide +kernel

private def box12117_9_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_9_gram13_run0.bind (run row12117Orientation.signs 5 0x21b5b1a45174518353b2))).map Grid.toRows)
private def box12117_9_gram13_run32 : Option (Grid 12) := box12117_9_gram13_run32Rows.map Grid.ofRows
private theorem box12117_9_gram13_run32_eq : (box12117_9_gram13_run0.bind (run row12117Orientation.signs 5 0x21b5b1a45174518353b2)) = box12117_9_gram13_run32 := by decide +kernel

private theorem box12117_9_gram13_run : box12117_9_gram11_right.bind (run row12117Orientation.signs 37 0x21b5b1a45174518353b281b22130321075baa7b921b85497a1975197b176b1a461a4619451949174a96475baa7b974b964b9b4a9a197619791a4a197a964a7b964b9b4a9a796a9b582b5) = box12117_9_gram13_run32 :=
  run_from_eq row12117Orientation.signs 32 5 0x21b5b1a45174518353b281b22130321075baa7b921b85497a1975197b176b1a461a4619451949174a96475baa7b974b964b9b4a9a197619791a4a197a964a7b964b9b4a9a796a9b582b5 box12117_9_gram13_run0_eq (box12117_9_gram13_run32_eq)

def box12117_9_gram13 : Tree 12 := .close 37 0x21b5b1a45174518353b281b22130321075baa7b921b85497a1975197b176b1a461a4619451949174a96475baa7b974b964b9b4a9a197619791a4a197a964a7b964b9b4a9a796a9b582b5
private theorem box12117_9_gram13_checked : box12117_9_gram13.checkToFrom row12117Orientation.signs (fun _ => false) box12117_9_gram11_right = true :=
  Tree.checkToFrom_close_eq box12117_9_gram13_run (by decide +kernel)

def box12117_9_gram11 : Tree 12 := .split 1 0x75b9 5 11 (-46335533691158) box12117_9_gram12 box12117_9_gram13
private theorem box12117_9_gram11_checked : box12117_9_gram11.checkToFrom row12117Orientation.signs (fun _ => false) box12117_9_gram9_right = true :=
  Tree.checkToFrom_split_eq box12117_9_gram11_run box12117_9_gram11_left_eq box12117_9_gram11_right_eq box12117_9_gram12_checked box12117_9_gram13_checked

def box12117_9_gram9 : Tree 12 := .split 0 0x0 5 9 (-160649832626974) box12117_9_gram10 box12117_9_gram11
private theorem box12117_9_gram9_checked : box12117_9_gram9.checkToFrom row12117Orientation.signs (fun _ => false) box12117_9_gram7_right = true :=
  Tree.checkToFrom_split_eq box12117_9_gram9_run box12117_9_gram9_left_eq box12117_9_gram9_right_eq box12117_9_gram10_checked box12117_9_gram11_checked

def box12117_9_gram7 : Tree 12 := .split 0 0x0 5 11 (-69353660520402) box12117_9_gram8 box12117_9_gram9
private theorem box12117_9_gram7_checked : box12117_9_gram7.checkToFrom row12117Orientation.signs (fun _ => false) box12117_9_gram6_left = true :=
  Tree.checkToFrom_split_eq box12117_9_gram7_run box12117_9_gram7_left_eq box12117_9_gram7_right_eq box12117_9_gram8_checked box12117_9_gram9_checked

private theorem box12117_9_gram14_run : box12117_9_gram6_right.bind (run row12117Orientation.signs 0 0x0) = box12117_9_gram6_right :=
  run_from_zero row12117Orientation.signs 0 box12117_9_gram6_right

private def box12117_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_9_gram6_right 0 0 5 11 (-69353660520402) false).map Grid.toRows)
private def box12117_9_gram14_left : Option (Grid 12) := box12117_9_gram14_leftRows.map Grid.ofRows
private theorem box12117_9_gram14_left_eq : splitChild? row12117Orientation.signs box12117_9_gram6_right 0 0 5 11 (-69353660520402) false = box12117_9_gram14_left := by decide +kernel

private def box12117_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_9_gram6_right 0 0 5 11 (-69353660520402) true).map Grid.toRows)
private def box12117_9_gram14_right : Option (Grid 12) := box12117_9_gram14_rightRows.map Grid.ofRows
private theorem box12117_9_gram14_right_eq : splitChild? row12117Orientation.signs box12117_9_gram6_right 0 0 5 11 (-69353660520402) true = box12117_9_gram14_right := by decide +kernel

private def box12117_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_9_gram14_left.bind (run row12117Orientation.signs 2 0x75b853b8))).map Grid.toRows)
private def box12117_9_gram15_run0 : Option (Grid 12) := box12117_9_gram15_run0Rows.map Grid.ofRows
private theorem box12117_9_gram15_run0_eq : (box12117_9_gram14_left.bind (run row12117Orientation.signs 2 0x75b853b8)) = box12117_9_gram15_run0 := by decide +kernel

private theorem box12117_9_gram15_run : box12117_9_gram14_left.bind (run row12117Orientation.signs 2 0x75b853b8) = box12117_9_gram15_run0 :=
  box12117_9_gram15_run0_eq

private def box12117_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_9_gram15_run0 0 0 5 9 (-69094882116934) false).map Grid.toRows)
private def box12117_9_gram15_left : Option (Grid 12) := box12117_9_gram15_leftRows.map Grid.ofRows
private theorem box12117_9_gram15_left_eq : splitChild? row12117Orientation.signs box12117_9_gram15_run0 0 0 5 9 (-69094882116934) false = box12117_9_gram15_left := by decide +kernel

private def box12117_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_9_gram15_run0 0 0 5 9 (-69094882116934) true).map Grid.toRows)
private def box12117_9_gram15_right : Option (Grid 12) := box12117_9_gram15_rightRows.map Grid.ofRows
private theorem box12117_9_gram15_right_eq : splitChild? row12117Orientation.signs box12117_9_gram15_run0 0 0 5 9 (-69094882116934) true = box12117_9_gram15_right := by decide +kernel

private def box12117_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_9_gram15_left.bind (run row12117Orientation.signs 2 0x54bab495))).map Grid.toRows)
private def box12117_9_gram16_run0 : Option (Grid 12) := box12117_9_gram16_run0Rows.map Grid.ofRows
private theorem box12117_9_gram16_run0_eq : (box12117_9_gram15_left.bind (run row12117Orientation.signs 2 0x54bab495)) = box12117_9_gram16_run0 := by decide +kernel

private theorem box12117_9_gram16_run : box12117_9_gram15_left.bind (run row12117Orientation.signs 2 0x54bab495) = box12117_9_gram16_run0 :=
  box12117_9_gram16_run0_eq

private def box12117_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_9_gram16_run0 0 0 5 11 (-92371787349646) false).map Grid.toRows)
private def box12117_9_gram16_left : Option (Grid 12) := box12117_9_gram16_leftRows.map Grid.ofRows
private theorem box12117_9_gram16_left_eq : splitChild? row12117Orientation.signs box12117_9_gram16_run0 0 0 5 11 (-92371787349646) false = box12117_9_gram16_left := by decide +kernel

private def box12117_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_9_gram16_run0 0 0 5 11 (-92371787349646) true).map Grid.toRows)
private def box12117_9_gram16_right : Option (Grid 12) := box12117_9_gram16_rightRows.map Grid.ofRows
private theorem box12117_9_gram16_right_eq : splitChild? row12117Orientation.signs box12117_9_gram16_run0 0 0 5 11 (-92371787349646) true = box12117_9_gram16_right := by decide +kernel

private def box12117_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_9_gram16_left.bind (run row12117Orientation.signs 6 0x728575b974b992b582b5b495))).map Grid.toRows)
private def box12117_9_gram17_run0 : Option (Grid 12) := box12117_9_gram17_run0Rows.map Grid.ofRows
private theorem box12117_9_gram17_run0_eq : (box12117_9_gram16_left.bind (run row12117Orientation.signs 6 0x728575b974b992b582b5b495)) = box12117_9_gram17_run0 := by decide +kernel

private theorem box12117_9_gram17_run : box12117_9_gram16_left.bind (run row12117Orientation.signs 6 0x728575b974b992b582b5b495) = box12117_9_gram17_run0 :=
  box12117_9_gram17_run0_eq

private def box12117_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_9_gram17_run0 0 0 5 9 (-91983619744444) false).map Grid.toRows)
private def box12117_9_gram17_left : Option (Grid 12) := box12117_9_gram17_leftRows.map Grid.ofRows
private theorem box12117_9_gram17_left_eq : splitChild? row12117Orientation.signs box12117_9_gram17_run0 0 0 5 9 (-91983619744444) false = box12117_9_gram17_left := by decide +kernel

private def box12117_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_9_gram17_run0 0 0 5 9 (-91983619744444) true).map Grid.toRows)
private def box12117_9_gram17_right : Option (Grid 12) := box12117_9_gram17_rightRows.map Grid.ofRows
private theorem box12117_9_gram17_right_eq : splitChild? row12117Orientation.signs box12117_9_gram17_run0 0 0 5 9 (-91983619744444) true = box12117_9_gram17_right := by decide +kernel

private def box12117_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_9_gram17_left.bind (run row12117Orientation.signs 7 0x31202197917474b9729692b5b495))).map Grid.toRows)
private def box12117_9_gram18_run0 : Option (Grid 12) := box12117_9_gram18_run0Rows.map Grid.ofRows
private theorem box12117_9_gram18_run0_eq : (box12117_9_gram17_left.bind (run row12117Orientation.signs 7 0x31202197917474b9729692b5b495)) = box12117_9_gram18_run0 := by decide +kernel

private theorem box12117_9_gram18_run : box12117_9_gram17_left.bind (run row12117Orientation.signs 7 0x31202197917474b9729692b5b495) = box12117_9_gram18_run0 :=
  box12117_9_gram18_run0_eq

def box12117_9_gram18 : Tree 12 := .close 7 0x31202197917474b9729692b5b495
private theorem box12117_9_gram18_checked : box12117_9_gram18.checkToFrom row12117Orientation.signs (fun _ => false) box12117_9_gram17_left = true :=
  Tree.checkToFrom_close_eq box12117_9_gram18_run (by decide +kernel)

private def box12117_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_9_gram17_right.bind (run row12117Orientation.signs 2 0x75b97596))).map Grid.toRows)
private def box12117_9_gram19_run0 : Option (Grid 12) := box12117_9_gram19_run0Rows.map Grid.ofRows
private theorem box12117_9_gram19_run0_eq : (box12117_9_gram17_right.bind (run row12117Orientation.signs 2 0x75b97596)) = box12117_9_gram19_run0 := by decide +kernel

private theorem box12117_9_gram19_run : box12117_9_gram17_right.bind (run row12117Orientation.signs 2 0x75b97596) = box12117_9_gram19_run0 :=
  box12117_9_gram19_run0_eq

private def box12117_9_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_9_gram19_run0 0 0 5 11 (-103880850764268) false).map Grid.toRows)
private def box12117_9_gram19_left : Option (Grid 12) := box12117_9_gram19_leftRows.map Grid.ofRows
private theorem box12117_9_gram19_left_eq : splitChild? row12117Orientation.signs box12117_9_gram19_run0 0 0 5 11 (-103880850764268) false = box12117_9_gram19_left := by decide +kernel

private def box12117_9_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_9_gram19_run0 0 0 5 11 (-103880850764268) true).map Grid.toRows)
private def box12117_9_gram19_right : Option (Grid 12) := box12117_9_gram19_rightRows.map Grid.ofRows
private theorem box12117_9_gram19_right_eq : splitChild? row12117Orientation.signs box12117_9_gram19_run0 0 0 5 11 (-103880850764268) true = box12117_9_gram19_right := by decide +kernel

private def box12117_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_9_gram19_left.bind (run row12117Orientation.signs 28 0x60316321213061203210219761a461949174a197a7b591a4a964605454ba75b965b974b964b950b8a1977296a9b5a7b592b572b5b8a5b495))).map Grid.toRows)
private def box12117_9_gram20_run0 : Option (Grid 12) := box12117_9_gram20_run0Rows.map Grid.ofRows
private theorem box12117_9_gram20_run0_eq : (box12117_9_gram19_left.bind (run row12117Orientation.signs 28 0x60316321213061203210219761a461949174a197a7b591a4a964605454ba75b965b974b964b950b8a1977296a9b5a7b592b572b5b8a5b495)) = box12117_9_gram20_run0 := by decide +kernel

private theorem box12117_9_gram20_run : box12117_9_gram19_left.bind (run row12117Orientation.signs 28 0x60316321213061203210219761a461949174a197a7b591a4a964605454ba75b965b974b964b950b8a1977296a9b5a7b592b572b5b8a5b495) = box12117_9_gram20_run0 :=
  box12117_9_gram20_run0_eq

def box12117_9_gram20 : Tree 12 := .close 28 0x60316321213061203210219761a461949174a197a7b591a4a964605454ba75b965b974b964b950b8a1977296a9b5a7b592b572b5b8a5b495
private theorem box12117_9_gram20_checked : box12117_9_gram20.checkToFrom row12117Orientation.signs (fun _ => false) box12117_9_gram19_left = true :=
  Tree.checkToFrom_close_eq box12117_9_gram20_run (by decide +kernel)

private def box12117_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_9_gram19_right.bind (run row12117Orientation.signs 21 0x615221303210519821b751979176b1a461a461949174a19791a451a4a197a7b575b965b97296a9b572b5))).map Grid.toRows)
private def box12117_9_gram21_run0 : Option (Grid 12) := box12117_9_gram21_run0Rows.map Grid.ofRows
private theorem box12117_9_gram21_run0_eq : (box12117_9_gram19_right.bind (run row12117Orientation.signs 21 0x615221303210519821b751979176b1a461a461949174a19791a451a4a197a7b575b965b97296a9b572b5)) = box12117_9_gram21_run0 := by decide +kernel

private theorem box12117_9_gram21_run : box12117_9_gram19_right.bind (run row12117Orientation.signs 21 0x615221303210519821b751979176b1a461a461949174a19791a451a4a197a7b575b965b97296a9b572b5) = box12117_9_gram21_run0 :=
  box12117_9_gram21_run0_eq

def box12117_9_gram21 : Tree 12 := .close 21 0x615221303210519821b751979176b1a461a461949174a19791a451a4a197a7b575b965b97296a9b572b5
private theorem box12117_9_gram21_checked : box12117_9_gram21.checkToFrom row12117Orientation.signs (fun _ => false) box12117_9_gram19_right = true :=
  Tree.checkToFrom_close_eq box12117_9_gram21_run (by decide +kernel)

def box12117_9_gram19 : Tree 12 := .split 2 0x75b97596 5 11 (-103880850764268) box12117_9_gram20 box12117_9_gram21
private theorem box12117_9_gram19_checked : box12117_9_gram19.checkToFrom row12117Orientation.signs (fun _ => false) box12117_9_gram17_right = true :=
  Tree.checkToFrom_split_eq box12117_9_gram19_run box12117_9_gram19_left_eq box12117_9_gram19_right_eq box12117_9_gram20_checked box12117_9_gram21_checked

def box12117_9_gram17 : Tree 12 := .split 6 0x728575b974b992b582b5b495 5 9 (-91983619744444) box12117_9_gram18 box12117_9_gram19
private theorem box12117_9_gram17_checked : box12117_9_gram17.checkToFrom row12117Orientation.signs (fun _ => false) box12117_9_gram16_left = true :=
  Tree.checkToFrom_split_eq box12117_9_gram17_run box12117_9_gram17_left_eq box12117_9_gram17_right_eq box12117_9_gram18_checked box12117_9_gram19_checked

private theorem box12117_9_gram22_run : box12117_9_gram16_right.bind (run row12117Orientation.signs 0 0x0) = box12117_9_gram16_right :=
  run_from_zero row12117Orientation.signs 0 box12117_9_gram16_right

private def box12117_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_9_gram16_right 0 0 5 9 (-91983619744444) false).map Grid.toRows)
private def box12117_9_gram22_left : Option (Grid 12) := box12117_9_gram22_leftRows.map Grid.ofRows
private theorem box12117_9_gram22_left_eq : splitChild? row12117Orientation.signs box12117_9_gram16_right 0 0 5 9 (-91983619744444) false = box12117_9_gram22_left := by decide +kernel

private def box12117_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_9_gram16_right 0 0 5 9 (-91983619744444) true).map Grid.toRows)
private def box12117_9_gram22_right : Option (Grid 12) := box12117_9_gram22_rightRows.map Grid.ofRows
private theorem box12117_9_gram22_right_eq : splitChild? row12117Orientation.signs box12117_9_gram16_right 0 0 5 9 (-91983619744444) true = box12117_9_gram22_right := by decide +kernel

private def box12117_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_9_gram22_left.bind (run row12117Orientation.signs 32 0x613232612130321063b721b77296b37672b5b1a461a492b1637175415198b197a1975197b176b1a461a4619451949174a197619791a4a19791a4a197a7b9a796a96454ba74b964b97596a9b5b495))).map Grid.toRows)
private def box12117_9_gram23_run0 : Option (Grid 12) := box12117_9_gram23_run0Rows.map Grid.ofRows
private theorem box12117_9_gram23_run0_eq : (box12117_9_gram22_left.bind (run row12117Orientation.signs 32 0x613232612130321063b721b77296b37672b5b1a461a492b1637175415198b197a1975197b176b1a461a4619451949174a197619791a4a19791a4a197a7b9a796a96454ba74b964b97596a9b5b495)) = box12117_9_gram23_run0 := by decide +kernel

private def box12117_9_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_9_gram23_run0.bind (run row12117Orientation.signs 7 0x613232612130321063b721b77296))).map Grid.toRows)
private def box12117_9_gram23_run32 : Option (Grid 12) := box12117_9_gram23_run32Rows.map Grid.ofRows
private theorem box12117_9_gram23_run32_eq : (box12117_9_gram23_run0.bind (run row12117Orientation.signs 7 0x613232612130321063b721b77296)) = box12117_9_gram23_run32 := by decide +kernel

private theorem box12117_9_gram23_run : box12117_9_gram22_left.bind (run row12117Orientation.signs 39 0x613232612130321063b721b77296b37672b5b1a461a492b1637175415198b197a1975197b176b1a461a4619451949174a197619791a4a19791a4a197a7b9a796a96454ba74b964b97596a9b5b495) = box12117_9_gram23_run32 :=
  run_from_eq row12117Orientation.signs 32 7 0x613232612130321063b721b77296b37672b5b1a461a492b1637175415198b197a1975197b176b1a461a4619451949174a197619791a4a19791a4a197a7b9a796a96454ba74b964b97596a9b5b495 box12117_9_gram23_run0_eq (box12117_9_gram23_run32_eq)

def box12117_9_gram23 : Tree 12 := .close 39 0x613232612130321063b721b77296b37672b5b1a461a492b1637175415198b197a1975197b176b1a461a4619451949174a197619791a4a19791a4a197a7b9a796a96454ba74b964b97596a9b5b495
private theorem box12117_9_gram23_checked : box12117_9_gram23.checkToFrom row12117Orientation.signs (fun _ => false) box12117_9_gram22_left = true :=
  Tree.checkToFrom_close_eq box12117_9_gram23_run (by decide +kernel)

private def box12117_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_9_gram22_right.bind (run row12117Orientation.signs 3 0x749575b97596))).map Grid.toRows)
private def box12117_9_gram24_run0 : Option (Grid 12) := box12117_9_gram24_run0Rows.map Grid.ofRows
private theorem box12117_9_gram24_run0_eq : (box12117_9_gram22_right.bind (run row12117Orientation.signs 3 0x749575b97596)) = box12117_9_gram24_run0 := by decide +kernel

private theorem box12117_9_gram24_run : box12117_9_gram22_right.bind (run row12117Orientation.signs 3 0x749575b97596) = box12117_9_gram24_run0 :=
  box12117_9_gram24_run0_eq

private def box12117_9_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_9_gram24_run0 0 0 5 11 (-80862723935024) false).map Grid.toRows)
private def box12117_9_gram24_left : Option (Grid 12) := box12117_9_gram24_leftRows.map Grid.ofRows
private theorem box12117_9_gram24_left_eq : splitChild? row12117Orientation.signs box12117_9_gram24_run0 0 0 5 11 (-80862723935024) false = box12117_9_gram24_left := by decide +kernel

private def box12117_9_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_9_gram24_run0 0 0 5 11 (-80862723935024) true).map Grid.toRows)
private def box12117_9_gram24_right : Option (Grid 12) := box12117_9_gram24_rightRows.map Grid.ofRows
private theorem box12117_9_gram24_right_eq : splitChild? row12117Orientation.signs box12117_9_gram24_run0 0 0 5 11 (-80862723935024) true = box12117_9_gram24_right := by decide +kernel

private def box12117_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_9_gram24_left.bind (run row12117Orientation.signs 20 0x51ba5197b176a176917661a46194615251b8a1975197a7b5b1a491a451a475b965b9a197a9b5a7b5))).map Grid.toRows)
private def box12117_9_gram25_run0 : Option (Grid 12) := box12117_9_gram25_run0Rows.map Grid.ofRows
private theorem box12117_9_gram25_run0_eq : (box12117_9_gram24_left.bind (run row12117Orientation.signs 20 0x51ba5197b176a176917661a46194615251b8a1975197a7b5b1a491a451a475b965b9a197a9b5a7b5)) = box12117_9_gram25_run0 := by decide +kernel

private theorem box12117_9_gram25_run : box12117_9_gram24_left.bind (run row12117Orientation.signs 20 0x51ba5197b176a176917661a46194615251b8a1975197a7b5b1a491a451a475b965b9a197a9b5a7b5) = box12117_9_gram25_run0 :=
  box12117_9_gram25_run0_eq

def box12117_9_gram25 : Tree 12 := .close 20 0x51ba5197b176a176917661a46194615251b8a1975197a7b5b1a491a451a475b965b9a197a9b5a7b5
private theorem box12117_9_gram25_checked : box12117_9_gram25.checkToFrom row12117Orientation.signs (fun _ => false) box12117_9_gram24_left = true :=
  Tree.checkToFrom_close_eq box12117_9_gram25_run (by decide +kernel)

private def box12117_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_9_gram24_right.bind (run row12117Orientation.signs 23 0x5142547142512130321042b95197219742a6927672b5926591a451a4517375b965b9a2b8a197a9b5a8b5a7b582b5))).map Grid.toRows)
private def box12117_9_gram26_run0 : Option (Grid 12) := box12117_9_gram26_run0Rows.map Grid.ofRows
private theorem box12117_9_gram26_run0_eq : (box12117_9_gram24_right.bind (run row12117Orientation.signs 23 0x5142547142512130321042b95197219742a6927672b5926591a451a4517375b965b9a2b8a197a9b5a8b5a7b582b5)) = box12117_9_gram26_run0 := by decide +kernel

private theorem box12117_9_gram26_run : box12117_9_gram24_right.bind (run row12117Orientation.signs 23 0x5142547142512130321042b95197219742a6927672b5926591a451a4517375b965b9a2b8a197a9b5a8b5a7b582b5) = box12117_9_gram26_run0 :=
  box12117_9_gram26_run0_eq

def box12117_9_gram26 : Tree 12 := .close 23 0x5142547142512130321042b95197219742a6927672b5926591a451a4517375b965b9a2b8a197a9b5a8b5a7b582b5
private theorem box12117_9_gram26_checked : box12117_9_gram26.checkToFrom row12117Orientation.signs (fun _ => false) box12117_9_gram24_right = true :=
  Tree.checkToFrom_close_eq box12117_9_gram26_run (by decide +kernel)

def box12117_9_gram24 : Tree 12 := .split 3 0x749575b97596 5 11 (-80862723935024) box12117_9_gram25 box12117_9_gram26
private theorem box12117_9_gram24_checked : box12117_9_gram24.checkToFrom row12117Orientation.signs (fun _ => false) box12117_9_gram22_right = true :=
  Tree.checkToFrom_split_eq box12117_9_gram24_run box12117_9_gram24_left_eq box12117_9_gram24_right_eq box12117_9_gram25_checked box12117_9_gram26_checked

def box12117_9_gram22 : Tree 12 := .split 0 0x0 5 9 (-91983619744444) box12117_9_gram23 box12117_9_gram24
private theorem box12117_9_gram22_checked : box12117_9_gram22.checkToFrom row12117Orientation.signs (fun _ => false) box12117_9_gram16_right = true :=
  Tree.checkToFrom_split_eq box12117_9_gram22_run box12117_9_gram22_left_eq box12117_9_gram22_right_eq box12117_9_gram23_checked box12117_9_gram24_checked

def box12117_9_gram16 : Tree 12 := .split 2 0x54bab495 5 11 (-92371787349646) box12117_9_gram17 box12117_9_gram22
private theorem box12117_9_gram16_checked : box12117_9_gram16.checkToFrom row12117Orientation.signs (fun _ => false) box12117_9_gram15_left = true :=
  Tree.checkToFrom_split_eq box12117_9_gram16_run box12117_9_gram16_left_eq box12117_9_gram16_right_eq box12117_9_gram17_checked box12117_9_gram22_checked

private def box12117_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_9_gram15_right.bind (run row12117Orientation.signs 1 0x7596))).map Grid.toRows)
private def box12117_9_gram27_run0 : Option (Grid 12) := box12117_9_gram27_run0Rows.map Grid.ofRows
private theorem box12117_9_gram27_run0_eq : (box12117_9_gram15_right.bind (run row12117Orientation.signs 1 0x7596)) = box12117_9_gram27_run0 := by decide +kernel

private theorem box12117_9_gram27_run : box12117_9_gram15_right.bind (run row12117Orientation.signs 1 0x7596) = box12117_9_gram27_run0 :=
  box12117_9_gram27_run0_eq

private def box12117_9_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_9_gram27_run0 0 0 5 11 (-92371787349646) false).map Grid.toRows)
private def box12117_9_gram27_left : Option (Grid 12) := box12117_9_gram27_leftRows.map Grid.ofRows
private theorem box12117_9_gram27_left_eq : splitChild? row12117Orientation.signs box12117_9_gram27_run0 0 0 5 11 (-92371787349646) false = box12117_9_gram27_left := by decide +kernel

private def box12117_9_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_9_gram27_run0 0 0 5 11 (-92371787349646) true).map Grid.toRows)
private def box12117_9_gram27_right : Option (Grid 12) := box12117_9_gram27_rightRows.map Grid.ofRows
private theorem box12117_9_gram27_right_eq : splitChild? row12117Orientation.signs box12117_9_gram27_run0 0 0 5 11 (-92371787349646) true = box12117_9_gram27_right := by decide +kernel

private def box12117_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_9_gram27_left.bind (run row12117Orientation.signs 1 0xa8b5))).map Grid.toRows)
private def box12117_9_gram28_run0 : Option (Grid 12) := box12117_9_gram28_run0Rows.map Grid.ofRows
private theorem box12117_9_gram28_run0_eq : (box12117_9_gram27_left.bind (run row12117Orientation.signs 1 0xa8b5)) = box12117_9_gram28_run0 := by decide +kernel

private theorem box12117_9_gram28_run : box12117_9_gram27_left.bind (run row12117Orientation.signs 1 0xa8b5) = box12117_9_gram28_run0 :=
  box12117_9_gram28_run0_eq

private def box12117_9_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_9_gram28_run0 0 0 5 9 (-46206144489424) false).map Grid.toRows)
private def box12117_9_gram28_left : Option (Grid 12) := box12117_9_gram28_leftRows.map Grid.ofRows
private theorem box12117_9_gram28_left_eq : splitChild? row12117Orientation.signs box12117_9_gram28_run0 0 0 5 9 (-46206144489424) false = box12117_9_gram28_left := by decide +kernel

private def box12117_9_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_9_gram28_run0 0 0 5 9 (-46206144489424) true).map Grid.toRows)
private def box12117_9_gram28_right : Option (Grid 12) := box12117_9_gram28_rightRows.map Grid.ofRows
private theorem box12117_9_gram28_right_eq : splitChild? row12117Orientation.signs box12117_9_gram28_run0 0 0 5 9 (-46206144489424) true = box12117_9_gram28_right := by decide +kernel

private def box12117_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_9_gram28_left.bind (run row12117Orientation.signs 1 0x75b9))).map Grid.toRows)
private def box12117_9_gram29_run0 : Option (Grid 12) := box12117_9_gram29_run0Rows.map Grid.ofRows
private theorem box12117_9_gram29_run0_eq : (box12117_9_gram28_left.bind (run row12117Orientation.signs 1 0x75b9)) = box12117_9_gram29_run0 := by decide +kernel

private theorem box12117_9_gram29_run : box12117_9_gram28_left.bind (run row12117Orientation.signs 1 0x75b9) = box12117_9_gram29_run0 :=
  box12117_9_gram29_run0_eq

private def box12117_9_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_9_gram29_run0 0 0 5 11 (-103880850764268) false).map Grid.toRows)
private def box12117_9_gram29_left : Option (Grid 12) := box12117_9_gram29_leftRows.map Grid.ofRows
private theorem box12117_9_gram29_left_eq : splitChild? row12117Orientation.signs box12117_9_gram29_run0 0 0 5 11 (-103880850764268) false = box12117_9_gram29_left := by decide +kernel

private def box12117_9_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_9_gram29_run0 0 0 5 11 (-103880850764268) true).map Grid.toRows)
private def box12117_9_gram29_right : Option (Grid 12) := box12117_9_gram29_rightRows.map Grid.ofRows
private theorem box12117_9_gram29_right_eq : splitChild? row12117Orientation.signs box12117_9_gram29_run0 0 0 5 11 (-103880850764268) true = box12117_9_gram29_right := by decide +kernel

private def box12117_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_9_gram29_left.bind (run row12117Orientation.signs 25 0x61a461946152213064b951b8a1975197b4953285b1a491a451a454ba65b953b8a197a187a976a9b5a8b5a7b582b5b8a5b495))).map Grid.toRows)
private def box12117_9_gram30_run0 : Option (Grid 12) := box12117_9_gram30_run0Rows.map Grid.ofRows
private theorem box12117_9_gram30_run0_eq : (box12117_9_gram29_left.bind (run row12117Orientation.signs 25 0x61a461946152213064b951b8a1975197b4953285b1a491a451a454ba65b953b8a197a187a976a9b5a8b5a7b582b5b8a5b495)) = box12117_9_gram30_run0 := by decide +kernel

private theorem box12117_9_gram30_run : box12117_9_gram29_left.bind (run row12117Orientation.signs 25 0x61a461946152213064b951b8a1975197b4953285b1a491a451a454ba65b953b8a197a187a976a9b5a8b5a7b582b5b8a5b495) = box12117_9_gram30_run0 :=
  box12117_9_gram30_run0_eq

def box12117_9_gram30 : Tree 12 := .close 25 0x61a461946152213064b951b8a1975197b4953285b1a491a451a454ba65b953b8a197a187a976a9b5a8b5a7b582b5b8a5b495
private theorem box12117_9_gram30_checked : box12117_9_gram30.checkToFrom row12117Orientation.signs (fun _ => false) box12117_9_gram29_left = true :=
  Tree.checkToFrom_close_eq box12117_9_gram30_run (by decide +kernel)

private def box12117_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_9_gram29_right.bind (run row12117Orientation.signs 12 0xa194a197a187a9b5a7b5a98591755183517375b953b8a8b5))).map Grid.toRows)
private def box12117_9_gram31_run0 : Option (Grid 12) := box12117_9_gram31_run0Rows.map Grid.ofRows
private theorem box12117_9_gram31_run0_eq : (box12117_9_gram29_right.bind (run row12117Orientation.signs 12 0xa194a197a187a9b5a7b5a98591755183517375b953b8a8b5)) = box12117_9_gram31_run0 := by decide +kernel

private theorem box12117_9_gram31_run : box12117_9_gram29_right.bind (run row12117Orientation.signs 12 0xa194a197a187a9b5a7b5a98591755183517375b953b8a8b5) = box12117_9_gram31_run0 :=
  box12117_9_gram31_run0_eq

def box12117_9_gram31 : Tree 12 := .close 12 0xa194a197a187a9b5a7b5a98591755183517375b953b8a8b5
private theorem box12117_9_gram31_checked : box12117_9_gram31.checkToFrom row12117Orientation.signs (fun _ => false) box12117_9_gram29_right = true :=
  Tree.checkToFrom_close_eq box12117_9_gram31_run (by decide +kernel)

def box12117_9_gram29 : Tree 12 := .split 1 0x75b9 5 11 (-103880850764268) box12117_9_gram30 box12117_9_gram31
private theorem box12117_9_gram29_checked : box12117_9_gram29.checkToFrom row12117Orientation.signs (fun _ => false) box12117_9_gram28_left = true :=
  Tree.checkToFrom_split_eq box12117_9_gram29_run box12117_9_gram29_left_eq box12117_9_gram29_right_eq box12117_9_gram30_checked box12117_9_gram31_checked

private def box12117_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_9_gram28_right.bind (run row12117Orientation.signs 12 0xa197a9b591a4a194a187a976a7b5879591755183517375b9))).map Grid.toRows)
private def box12117_9_gram32_run0 : Option (Grid 12) := box12117_9_gram32_run0Rows.map Grid.ofRows
private theorem box12117_9_gram32_run0_eq : (box12117_9_gram28_right.bind (run row12117Orientation.signs 12 0xa197a9b591a4a194a187a976a7b5879591755183517375b9)) = box12117_9_gram32_run0 := by decide +kernel

private theorem box12117_9_gram32_run : box12117_9_gram28_right.bind (run row12117Orientation.signs 12 0xa197a9b591a4a194a187a976a7b5879591755183517375b9) = box12117_9_gram32_run0 :=
  box12117_9_gram32_run0_eq

def box12117_9_gram32 : Tree 12 := .close 12 0xa197a9b591a4a194a187a976a7b5879591755183517375b9
private theorem box12117_9_gram32_checked : box12117_9_gram32.checkToFrom row12117Orientation.signs (fun _ => false) box12117_9_gram28_right = true :=
  Tree.checkToFrom_close_eq box12117_9_gram32_run (by decide +kernel)

def box12117_9_gram28 : Tree 12 := .split 1 0xa8b5 5 9 (-46206144489424) box12117_9_gram29 box12117_9_gram32
private theorem box12117_9_gram28_checked : box12117_9_gram28.checkToFrom row12117Orientation.signs (fun _ => false) box12117_9_gram27_left = true :=
  Tree.checkToFrom_split_eq box12117_9_gram28_run box12117_9_gram28_left_eq box12117_9_gram28_right_eq box12117_9_gram29_checked box12117_9_gram32_checked

private def box12117_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_9_gram27_right.bind (run row12117Orientation.signs 5 0x8173a7b587b575b9a8b5))).map Grid.toRows)
private def box12117_9_gram33_run0 : Option (Grid 12) := box12117_9_gram33_run0Rows.map Grid.ofRows
private theorem box12117_9_gram33_run0_eq : (box12117_9_gram27_right.bind (run row12117Orientation.signs 5 0x8173a7b587b575b9a8b5)) = box12117_9_gram33_run0 := by decide +kernel

private theorem box12117_9_gram33_run : box12117_9_gram27_right.bind (run row12117Orientation.signs 5 0x8173a7b587b575b9a8b5) = box12117_9_gram33_run0 :=
  box12117_9_gram33_run0_eq

private def box12117_9_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_9_gram33_run0 0 0 5 9 (-46206144489424) false).map Grid.toRows)
private def box12117_9_gram33_left : Option (Grid 12) := box12117_9_gram33_leftRows.map Grid.ofRows
private theorem box12117_9_gram33_left_eq : splitChild? row12117Orientation.signs box12117_9_gram33_run0 0 0 5 9 (-46206144489424) false = box12117_9_gram33_left := by decide +kernel

private def box12117_9_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_9_gram33_run0 0 0 5 9 (-46206144489424) true).map Grid.toRows)
private def box12117_9_gram33_right : Option (Grid 12) := box12117_9_gram33_rightRows.map Grid.ofRows
private theorem box12117_9_gram33_right_eq : splitChild? row12117Orientation.signs box12117_9_gram33_run0 0 0 5 9 (-46206144489424) true = box12117_9_gram33_right := by decide +kernel

private def box12117_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_9_gram33_left.bind (run row12117Orientation.signs 18 0x719591a451a4a194a97191a4a194a187a976a7b5879591755183517354ba75b9a9b5b495))).map Grid.toRows)
private def box12117_9_gram34_run0 : Option (Grid 12) := box12117_9_gram34_run0Rows.map Grid.ofRows
private theorem box12117_9_gram34_run0_eq : (box12117_9_gram33_left.bind (run row12117Orientation.signs 18 0x719591a451a4a194a97191a4a194a187a976a7b5879591755183517354ba75b9a9b5b495)) = box12117_9_gram34_run0 := by decide +kernel

private theorem box12117_9_gram34_run : box12117_9_gram33_left.bind (run row12117Orientation.signs 18 0x719591a451a4a194a97191a4a194a187a976a7b5879591755183517354ba75b9a9b5b495) = box12117_9_gram34_run0 :=
  box12117_9_gram34_run0_eq

def box12117_9_gram34 : Tree 12 := .close 18 0x719591a451a4a194a97191a4a194a187a976a7b5879591755183517354ba75b9a9b5b495
private theorem box12117_9_gram34_checked : box12117_9_gram34.checkToFrom row12117Orientation.signs (fun _ => false) box12117_9_gram33_left = true :=
  Tree.checkToFrom_close_eq box12117_9_gram34_run (by decide +kernel)

private def box12117_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_9_gram33_right.bind (run row12117Orientation.signs 8 0x719591a451a4517375b9a1878795a985))).map Grid.toRows)
private def box12117_9_gram35_run0 : Option (Grid 12) := box12117_9_gram35_run0Rows.map Grid.ofRows
private theorem box12117_9_gram35_run0_eq : (box12117_9_gram33_right.bind (run row12117Orientation.signs 8 0x719591a451a4517375b9a1878795a985)) = box12117_9_gram35_run0 := by decide +kernel

private theorem box12117_9_gram35_run : box12117_9_gram33_right.bind (run row12117Orientation.signs 8 0x719591a451a4517375b9a1878795a985) = box12117_9_gram35_run0 :=
  box12117_9_gram35_run0_eq

def box12117_9_gram35 : Tree 12 := .close 8 0x719591a451a4517375b9a1878795a985
private theorem box12117_9_gram35_checked : box12117_9_gram35.checkToFrom row12117Orientation.signs (fun _ => false) box12117_9_gram33_right = true :=
  Tree.checkToFrom_close_eq box12117_9_gram35_run (by decide +kernel)

def box12117_9_gram33 : Tree 12 := .split 5 0x8173a7b587b575b9a8b5 5 9 (-46206144489424) box12117_9_gram34 box12117_9_gram35
private theorem box12117_9_gram33_checked : box12117_9_gram33.checkToFrom row12117Orientation.signs (fun _ => false) box12117_9_gram27_right = true :=
  Tree.checkToFrom_split_eq box12117_9_gram33_run box12117_9_gram33_left_eq box12117_9_gram33_right_eq box12117_9_gram34_checked box12117_9_gram35_checked

def box12117_9_gram27 : Tree 12 := .split 1 0x7596 5 11 (-92371787349646) box12117_9_gram28 box12117_9_gram33
private theorem box12117_9_gram27_checked : box12117_9_gram27.checkToFrom row12117Orientation.signs (fun _ => false) box12117_9_gram15_right = true :=
  Tree.checkToFrom_split_eq box12117_9_gram27_run box12117_9_gram27_left_eq box12117_9_gram27_right_eq box12117_9_gram28_checked box12117_9_gram33_checked

def box12117_9_gram15 : Tree 12 := .split 2 0x75b853b8 5 9 (-69094882116934) box12117_9_gram16 box12117_9_gram27
private theorem box12117_9_gram15_checked : box12117_9_gram15.checkToFrom row12117Orientation.signs (fun _ => false) box12117_9_gram14_left = true :=
  Tree.checkToFrom_split_eq box12117_9_gram15_run box12117_9_gram15_left_eq box12117_9_gram15_right_eq box12117_9_gram16_checked box12117_9_gram27_checked

private def box12117_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_9_gram14_right.bind (run row12117Orientation.signs 1 0x82b5))).map Grid.toRows)
private def box12117_9_gram36_run0 : Option (Grid 12) := box12117_9_gram36_run0Rows.map Grid.ofRows
private theorem box12117_9_gram36_run0_eq : (box12117_9_gram14_right.bind (run row12117Orientation.signs 1 0x82b5)) = box12117_9_gram36_run0 := by decide +kernel

private theorem box12117_9_gram36_run : box12117_9_gram14_right.bind (run row12117Orientation.signs 1 0x82b5) = box12117_9_gram36_run0 :=
  box12117_9_gram36_run0_eq

private def box12117_9_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_9_gram36_run0 0 0 5 9 (-69094882116934) false).map Grid.toRows)
private def box12117_9_gram36_left : Option (Grid 12) := box12117_9_gram36_leftRows.map Grid.ofRows
private theorem box12117_9_gram36_left_eq : splitChild? row12117Orientation.signs box12117_9_gram36_run0 0 0 5 9 (-69094882116934) false = box12117_9_gram36_left := by decide +kernel

private def box12117_9_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_9_gram36_run0 0 0 5 9 (-69094882116934) true).map Grid.toRows)
private def box12117_9_gram36_right : Option (Grid 12) := box12117_9_gram36_rightRows.map Grid.ofRows
private theorem box12117_9_gram36_right_eq : splitChild? row12117Orientation.signs box12117_9_gram36_run0 0 0 5 9 (-69094882116934) true = box12117_9_gram36_right := by decide +kernel

private def box12117_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_9_gram36_left.bind (run row12117Orientation.signs 2 0x759665b9))).map Grid.toRows)
private def box12117_9_gram37_run0 : Option (Grid 12) := box12117_9_gram37_run0Rows.map Grid.ofRows
private theorem box12117_9_gram37_run0_eq : (box12117_9_gram36_left.bind (run row12117Orientation.signs 2 0x759665b9)) = box12117_9_gram37_run0 := by decide +kernel

private theorem box12117_9_gram37_run : box12117_9_gram36_left.bind (run row12117Orientation.signs 2 0x759665b9) = box12117_9_gram37_run0 :=
  box12117_9_gram37_run0_eq

private def box12117_9_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_9_gram37_run0 0 0 5 11 (-46335533691158) false).map Grid.toRows)
private def box12117_9_gram37_left : Option (Grid 12) := box12117_9_gram37_leftRows.map Grid.ofRows
private theorem box12117_9_gram37_left_eq : splitChild? row12117Orientation.signs box12117_9_gram37_run0 0 0 5 11 (-46335533691158) false = box12117_9_gram37_left := by decide +kernel

private def box12117_9_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_9_gram37_run0 0 0 5 11 (-46335533691158) true).map Grid.toRows)
private def box12117_9_gram37_right : Option (Grid 12) := box12117_9_gram37_rightRows.map Grid.ofRows
private theorem box12117_9_gram37_right_eq : splitChild? row12117Orientation.signs box12117_9_gram37_run0 0 0 5 11 (-46335533691158) true = box12117_9_gram37_right := by decide +kernel

private theorem box12117_9_gram38_run : box12117_9_gram37_left.bind (run row12117Orientation.signs 0 0x0) = box12117_9_gram37_left :=
  run_from_zero row12117Orientation.signs 0 box12117_9_gram37_left

private def box12117_9_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_9_gram37_left 0 0 5 9 (-91983619744444) false).map Grid.toRows)
private def box12117_9_gram38_left : Option (Grid 12) := box12117_9_gram38_leftRows.map Grid.ofRows
private theorem box12117_9_gram38_left_eq : splitChild? row12117Orientation.signs box12117_9_gram37_left 0 0 5 9 (-91983619744444) false = box12117_9_gram38_left := by decide +kernel

private def box12117_9_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_9_gram37_left 0 0 5 9 (-91983619744444) true).map Grid.toRows)
private def box12117_9_gram38_right : Option (Grid 12) := box12117_9_gram38_rightRows.map Grid.ofRows
private theorem box12117_9_gram38_right_eq : splitChild? row12117Orientation.signs box12117_9_gram37_left 0 0 5 9 (-91983619744444) true = box12117_9_gram38_right := by decide +kernel

private def box12117_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_9_gram38_left.bind (run row12117Orientation.signs 20 0x61a461946152519891a45174a197519791a4a19791a451a45497a197a7b575b965b974b9a9b5b495))).map Grid.toRows)
private def box12117_9_gram39_run0 : Option (Grid 12) := box12117_9_gram39_run0Rows.map Grid.ofRows
private theorem box12117_9_gram39_run0_eq : (box12117_9_gram38_left.bind (run row12117Orientation.signs 20 0x61a461946152519891a45174a197519791a4a19791a451a45497a197a7b575b965b974b9a9b5b495)) = box12117_9_gram39_run0 := by decide +kernel

private theorem box12117_9_gram39_run : box12117_9_gram38_left.bind (run row12117Orientation.signs 20 0x61a461946152519891a45174a197519791a4a19791a451a45497a197a7b575b965b974b9a9b5b495) = box12117_9_gram39_run0 :=
  box12117_9_gram39_run0_eq

def box12117_9_gram39 : Tree 12 := .close 20 0x61a461946152519891a45174a197519791a4a19791a451a45497a197a7b575b965b974b9a9b5b495
private theorem box12117_9_gram39_checked : box12117_9_gram39.checkToFrom row12117Orientation.signs (fun _ => false) box12117_9_gram38_left = true :=
  Tree.checkToFrom_close_eq box12117_9_gram39_run (by decide +kernel)

private def box12117_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_9_gram38_right.bind (run row12117Orientation.signs 22 0x61972197927672959175a194213051203210219792767295927672959276729591759265517375b965b953b8))).map Grid.toRows)
private def box12117_9_gram40_run0 : Option (Grid 12) := box12117_9_gram40_run0Rows.map Grid.ofRows
private theorem box12117_9_gram40_run0_eq : (box12117_9_gram38_right.bind (run row12117Orientation.signs 22 0x61972197927672959175a194213051203210219792767295927672959276729591759265517375b965b953b8)) = box12117_9_gram40_run0 := by decide +kernel

private theorem box12117_9_gram40_run : box12117_9_gram38_right.bind (run row12117Orientation.signs 22 0x61972197927672959175a194213051203210219792767295927672959276729591759265517375b965b953b8) = box12117_9_gram40_run0 :=
  box12117_9_gram40_run0_eq

private def box12117_9_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_9_gram40_run0 0 0 5 11 (-57844597105780) false).map Grid.toRows)
private def box12117_9_gram40_left : Option (Grid 12) := box12117_9_gram40_leftRows.map Grid.ofRows
private theorem box12117_9_gram40_left_eq : splitChild? row12117Orientation.signs box12117_9_gram40_run0 0 0 5 11 (-57844597105780) false = box12117_9_gram40_left := by decide +kernel

private def box12117_9_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_9_gram40_run0 0 0 5 11 (-57844597105780) true).map Grid.toRows)
private def box12117_9_gram40_right : Option (Grid 12) := box12117_9_gram40_rightRows.map Grid.ofRows
private theorem box12117_9_gram40_right_eq : splitChild? row12117Orientation.signs box12117_9_gram40_run0 0 0 5 11 (-57844597105780) true = box12117_9_gram40_right := by decide +kernel

private def box12117_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_9_gram40_left.bind (run row12117Orientation.signs 10 0xa971a94191a7a197a976a9b5a7b5a16461323210))).map Grid.toRows)
private def box12117_9_gram41_run0 : Option (Grid 12) := box12117_9_gram41_run0Rows.map Grid.ofRows
private theorem box12117_9_gram41_run0_eq : (box12117_9_gram40_left.bind (run row12117Orientation.signs 10 0xa971a94191a7a197a976a9b5a7b5a16461323210)) = box12117_9_gram41_run0 := by decide +kernel

private theorem box12117_9_gram41_run : box12117_9_gram40_left.bind (run row12117Orientation.signs 10 0xa971a94191a7a197a976a9b5a7b5a16461323210) = box12117_9_gram41_run0 :=
  box12117_9_gram41_run0_eq

def box12117_9_gram41 : Tree 12 := .close 10 0xa971a94191a7a197a976a9b5a7b5a16461323210
private theorem box12117_9_gram41_checked : box12117_9_gram41.checkToFrom row12117Orientation.signs (fun _ => false) box12117_9_gram40_left = true :=
  Tree.checkToFrom_close_eq box12117_9_gram41_run (by decide +kernel)

private def box12117_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_9_gram40_right.bind (run row12117Orientation.signs 15 0x917591a451a4517353b2321075b9a1972197b3877296a9b5a7b587b592b5))).map Grid.toRows)
private def box12117_9_gram42_run0 : Option (Grid 12) := box12117_9_gram42_run0Rows.map Grid.ofRows
private theorem box12117_9_gram42_run0_eq : (box12117_9_gram40_right.bind (run row12117Orientation.signs 15 0x917591a451a4517353b2321075b9a1972197b3877296a9b5a7b587b592b5)) = box12117_9_gram42_run0 := by decide +kernel

private theorem box12117_9_gram42_run : box12117_9_gram40_right.bind (run row12117Orientation.signs 15 0x917591a451a4517353b2321075b9a1972197b3877296a9b5a7b587b592b5) = box12117_9_gram42_run0 :=
  box12117_9_gram42_run0_eq

def box12117_9_gram42 : Tree 12 := .close 15 0x917591a451a4517353b2321075b9a1972197b3877296a9b5a7b587b592b5
private theorem box12117_9_gram42_checked : box12117_9_gram42.checkToFrom row12117Orientation.signs (fun _ => false) box12117_9_gram40_right = true :=
  Tree.checkToFrom_close_eq box12117_9_gram42_run (by decide +kernel)

def box12117_9_gram40 : Tree 12 := .split 22 0x61972197927672959175a194213051203210219792767295927672959276729591759265517375b965b953b8 5 11 (-57844597105780) box12117_9_gram41 box12117_9_gram42
private theorem box12117_9_gram40_checked : box12117_9_gram40.checkToFrom row12117Orientation.signs (fun _ => false) box12117_9_gram38_right = true :=
  Tree.checkToFrom_split_eq box12117_9_gram40_run box12117_9_gram40_left_eq box12117_9_gram40_right_eq box12117_9_gram41_checked box12117_9_gram42_checked

def box12117_9_gram38 : Tree 12 := .split 0 0x0 5 9 (-91983619744444) box12117_9_gram39 box12117_9_gram40
private theorem box12117_9_gram38_checked : box12117_9_gram38.checkToFrom row12117Orientation.signs (fun _ => false) box12117_9_gram37_left = true :=
  Tree.checkToFrom_split_eq box12117_9_gram38_run box12117_9_gram38_left_eq box12117_9_gram38_right_eq box12117_9_gram39_checked box12117_9_gram40_checked

private def box12117_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_9_gram37_right.bind (run row12117Orientation.signs 9 0x9276a7b572b5729575b97596928565b982b5))).map Grid.toRows)
private def box12117_9_gram43_run0 : Option (Grid 12) := box12117_9_gram43_run0Rows.map Grid.ofRows
private theorem box12117_9_gram43_run0_eq : (box12117_9_gram37_right.bind (run row12117Orientation.signs 9 0x9276a7b572b5729575b97596928565b982b5)) = box12117_9_gram43_run0 := by decide +kernel

private theorem box12117_9_gram43_run : box12117_9_gram37_right.bind (run row12117Orientation.signs 9 0x9276a7b572b5729575b97596928565b982b5) = box12117_9_gram43_run0 :=
  box12117_9_gram43_run0_eq

private def box12117_9_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_9_gram43_run0 0 0 5 9 (-91983619744444) false).map Grid.toRows)
private def box12117_9_gram43_left : Option (Grid 12) := box12117_9_gram43_leftRows.map Grid.ofRows
private theorem box12117_9_gram43_left_eq : splitChild? row12117Orientation.signs box12117_9_gram43_run0 0 0 5 9 (-91983619744444) false = box12117_9_gram43_left := by decide +kernel

private def box12117_9_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_9_gram43_run0 0 0 5 9 (-91983619744444) true).map Grid.toRows)
private def box12117_9_gram43_right : Option (Grid 12) := box12117_9_gram43_rightRows.map Grid.ofRows
private theorem box12117_9_gram43_right_eq : splitChild? row12117Orientation.signs box12117_9_gram43_run0 0 0 5 9 (-91983619744444) true = box12117_9_gram43_right := by decide +kernel

private def box12117_9_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_9_gram43_left.bind (run row12117Orientation.signs 27 0xb5212130321051b991b751b751972197b175b1a491a451a4a194b197a19792767295917551a45173a7b975b9b4a953b8a197a9b5b895))).map Grid.toRows)
private def box12117_9_gram44_run0 : Option (Grid 12) := box12117_9_gram44_run0Rows.map Grid.ofRows
private theorem box12117_9_gram44_run0_eq : (box12117_9_gram43_left.bind (run row12117Orientation.signs 27 0xb5212130321051b991b751b751972197b175b1a491a451a4a194b197a19792767295917551a45173a7b975b9b4a953b8a197a9b5b895)) = box12117_9_gram44_run0 := by decide +kernel

private theorem box12117_9_gram44_run : box12117_9_gram43_left.bind (run row12117Orientation.signs 27 0xb5212130321051b991b751b751972197b175b1a491a451a4a194b197a19792767295917551a45173a7b975b9b4a953b8a197a9b5b895) = box12117_9_gram44_run0 :=
  box12117_9_gram44_run0_eq

def box12117_9_gram44 : Tree 12 := .close 27 0xb5212130321051b991b751b751972197b175b1a491a451a4a194b197a19792767295917551a45173a7b975b9b4a953b8a197a9b5b895
private theorem box12117_9_gram44_checked : box12117_9_gram44.checkToFrom row12117Orientation.signs (fun _ => false) box12117_9_gram43_left = true :=
  Tree.checkToFrom_close_eq box12117_9_gram44_run (by decide +kernel)

private def box12117_9_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_9_gram43_right.bind (run row12117Orientation.signs 23 0x732171502130321051972197927672957195517353b2759250626032723121305120321075b965b92197729692b5))).map Grid.toRows)
private def box12117_9_gram45_run0 : Option (Grid 12) := box12117_9_gram45_run0Rows.map Grid.ofRows
private theorem box12117_9_gram45_run0_eq : (box12117_9_gram43_right.bind (run row12117Orientation.signs 23 0x732171502130321051972197927672957195517353b2759250626032723121305120321075b965b92197729692b5)) = box12117_9_gram45_run0 := by decide +kernel

private theorem box12117_9_gram45_run : box12117_9_gram43_right.bind (run row12117Orientation.signs 23 0x732171502130321051972197927672957195517353b2759250626032723121305120321075b965b92197729692b5) = box12117_9_gram45_run0 :=
  box12117_9_gram45_run0_eq

def box12117_9_gram45 : Tree 12 := .close 23 0x732171502130321051972197927672957195517353b2759250626032723121305120321075b965b92197729692b5
private theorem box12117_9_gram45_checked : box12117_9_gram45.checkToFrom row12117Orientation.signs (fun _ => false) box12117_9_gram43_right = true :=
  Tree.checkToFrom_close_eq box12117_9_gram45_run (by decide +kernel)

def box12117_9_gram43 : Tree 12 := .split 9 0x9276a7b572b5729575b97596928565b982b5 5 9 (-91983619744444) box12117_9_gram44 box12117_9_gram45
private theorem box12117_9_gram43_checked : box12117_9_gram43.checkToFrom row12117Orientation.signs (fun _ => false) box12117_9_gram37_right = true :=
  Tree.checkToFrom_split_eq box12117_9_gram43_run box12117_9_gram43_left_eq box12117_9_gram43_right_eq box12117_9_gram44_checked box12117_9_gram45_checked

def box12117_9_gram37 : Tree 12 := .split 2 0x759665b9 5 11 (-46335533691158) box12117_9_gram38 box12117_9_gram43
private theorem box12117_9_gram37_checked : box12117_9_gram37.checkToFrom row12117Orientation.signs (fun _ => false) box12117_9_gram36_left = true :=
  Tree.checkToFrom_split_eq box12117_9_gram37_run box12117_9_gram37_left_eq box12117_9_gram37_right_eq box12117_9_gram38_checked box12117_9_gram43_checked

private def box12117_9_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_9_gram36_right.bind (run row12117Orientation.signs 32 0xa471a7517451753154212130321042b95497519721979587b27672957195a164517353b261325120321075b9619721979587b38792b5879572959175517321305120321075b921979587429692768795729575b9759665b975989285))).map Grid.toRows)
private def box12117_9_gram46_run0 : Option (Grid 12) := box12117_9_gram46_run0Rows.map Grid.ofRows
private theorem box12117_9_gram46_run0_eq : (box12117_9_gram36_right.bind (run row12117Orientation.signs 32 0xa471a7517451753154212130321042b95497519721979587b27672957195a164517353b261325120321075b9619721979587b38792b5879572959175517321305120321075b921979587429692768795729575b9759665b975989285)) = box12117_9_gram46_run0 := by decide +kernel

private def box12117_9_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_9_gram46_run0.bind (run row12117Orientation.signs 14 0xa471a7517451753154212130321042b95497519721979587b2767295))).map Grid.toRows)
private def box12117_9_gram46_run32 : Option (Grid 12) := box12117_9_gram46_run32Rows.map Grid.ofRows
private theorem box12117_9_gram46_run32_eq : (box12117_9_gram46_run0.bind (run row12117Orientation.signs 14 0xa471a7517451753154212130321042b95497519721979587b2767295)) = box12117_9_gram46_run32 := by decide +kernel

private theorem box12117_9_gram46_run : box12117_9_gram36_right.bind (run row12117Orientation.signs 46 0xa471a7517451753154212130321042b95497519721979587b27672957195a164517353b261325120321075b9619721979587b38792b5879572959175517321305120321075b921979587429692768795729575b9759665b975989285) = box12117_9_gram46_run32 :=
  run_from_eq row12117Orientation.signs 32 14 0xa471a7517451753154212130321042b95497519721979587b27672957195a164517353b261325120321075b9619721979587b38792b5879572959175517321305120321075b921979587429692768795729575b9759665b975989285 box12117_9_gram46_run0_eq (box12117_9_gram46_run32_eq)

def box12117_9_gram46 : Tree 12 := .close 46 0xa471a7517451753154212130321042b95497519721979587b27672957195a164517353b261325120321075b9619721979587b38792b5879572959175517321305120321075b921979587429692768795729575b9759665b975989285
private theorem box12117_9_gram46_checked : box12117_9_gram46.checkToFrom row12117Orientation.signs (fun _ => false) box12117_9_gram36_right = true :=
  Tree.checkToFrom_close_eq box12117_9_gram46_run (by decide +kernel)

def box12117_9_gram36 : Tree 12 := .split 1 0x82b5 5 9 (-69094882116934) box12117_9_gram37 box12117_9_gram46
private theorem box12117_9_gram36_checked : box12117_9_gram36.checkToFrom row12117Orientation.signs (fun _ => false) box12117_9_gram14_right = true :=
  Tree.checkToFrom_split_eq box12117_9_gram36_run box12117_9_gram36_left_eq box12117_9_gram36_right_eq box12117_9_gram37_checked box12117_9_gram46_checked

def box12117_9_gram14 : Tree 12 := .split 0 0x0 5 11 (-69353660520402) box12117_9_gram15 box12117_9_gram36
private theorem box12117_9_gram14_checked : box12117_9_gram14.checkToFrom row12117Orientation.signs (fun _ => false) box12117_9_gram6_right = true :=
  Tree.checkToFrom_split_eq box12117_9_gram14_run box12117_9_gram14_left_eq box12117_9_gram14_right_eq box12117_9_gram15_checked box12117_9_gram36_checked

def box12117_9_gram6 : Tree 12 := .split 0 0x0 5 9 (-114872357371954) box12117_9_gram7 box12117_9_gram14
private theorem box12117_9_gram6_checked : box12117_9_gram6.checkToFrom row12117Orientation.signs (fun _ => false) box12117_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box12117_9_gram6_run box12117_9_gram6_left_eq box12117_9_gram6_right_eq box12117_9_gram7_checked box12117_9_gram14_checked

def box12117_9_gram0 : Tree 12 := .split 18 0x213032102130817374a687b33210a7b853b863b7b387b4a67496a96487b3b08340312130 5 11 (-115389914178890) box12117_9_gram1 box12117_9_gram6
private theorem box12117_9_gram0_checked : box12117_9_gram0.checkToFrom row12117Orientation.signs (fun _ => false) box12117_9_start = true :=
  Tree.checkToFrom_split_eq box12117_9_gram0_run box12117_9_gram0_left_eq box12117_9_gram0_right_eq box12117_9_gram1_checked box12117_9_gram6_checked

def box12117_9 : CoherenceTree 12 := .box box12117_9_gram0

theorem box12117_9_checked : box12117_9.withAngles row12117Pattern row12117Orientation.signs row12117Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12117Pattern) (s := row12117Orientation.signs) (cuts := row12117Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box12117_9_gram0)
    box12117_9_start_eq box12117_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
