module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box08.Bounds

/-! # Gram checks for row 30328 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_8_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram93_right.bind (run row30328Orientation.signs 2 0xa1b5ba75))).map Grid.toRows)
private def box30328_8_gram121_run0 : Option (Grid 12) := box30328_8_gram121_run0Rows.map Grid.ofRows
private theorem box30328_8_gram121_run0_eq : (box30328_8_gram93_right.bind (run row30328Orientation.signs 2 0xa1b5ba75)) = box30328_8_gram121_run0 := by decide +kernel

private theorem box30328_8_gram121_run : box30328_8_gram93_right.bind (run row30328Orientation.signs 2 0xa1b5ba75) = box30328_8_gram121_run0 :=
  box30328_8_gram121_run0_eq

private def box30328_8_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram121_run0 0 0 0 5 (135120817922785) false).map Grid.toRows)
private def box30328_8_gram121_left : Option (Grid 12) := box30328_8_gram121_leftRows.map Grid.ofRows
private theorem box30328_8_gram121_left_eq : splitChild? row30328Orientation.signs box30328_8_gram121_run0 0 0 0 5 (135120817922785) false = box30328_8_gram121_left := by decide +kernel

private def box30328_8_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram121_run0 0 0 0 5 (135120817922785) true).map Grid.toRows)
private def box30328_8_gram121_right : Option (Grid 12) := box30328_8_gram121_rightRows.map Grid.ofRows
private theorem box30328_8_gram121_right_eq : splitChild? row30328Orientation.signs box30328_8_gram121_run0 0 0 0 5 (135120817922785) true = box30328_8_gram121_right := by decide +kernel

private def box30328_8_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram121_left.bind (run row30328Orientation.signs 3 0x3120b0522150))).map Grid.toRows)
private def box30328_8_gram122_run0 : Option (Grid 12) := box30328_8_gram122_run0Rows.map Grid.ofRows
private theorem box30328_8_gram122_run0_eq : (box30328_8_gram121_left.bind (run row30328Orientation.signs 3 0x3120b0522150)) = box30328_8_gram122_run0 := by decide +kernel

private theorem box30328_8_gram122_run : box30328_8_gram121_left.bind (run row30328Orientation.signs 3 0x3120b0522150) = box30328_8_gram122_run0 :=
  box30328_8_gram122_run0_eq

private def box30328_8_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram122_run0 0 0 0 7 (88234466724835) false).map Grid.toRows)
private def box30328_8_gram122_left : Option (Grid 12) := box30328_8_gram122_leftRows.map Grid.ofRows
private theorem box30328_8_gram122_left_eq : splitChild? row30328Orientation.signs box30328_8_gram122_run0 0 0 0 7 (88234466724835) false = box30328_8_gram122_left := by decide +kernel

private def box30328_8_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram122_run0 0 0 0 7 (88234466724835) true).map Grid.toRows)
private def box30328_8_gram122_right : Option (Grid 12) := box30328_8_gram122_rightRows.map Grid.ofRows
private theorem box30328_8_gram122_right_eq : splitChild? row30328Orientation.signs box30328_8_gram122_run0 0 0 0 7 (88234466724835) true = box30328_8_gram122_right := by decide +kernel

private theorem box30328_8_gram123_run : box30328_8_gram122_left.bind (run row30328Orientation.signs 0 0x0) = box30328_8_gram122_left :=
  run_from_zero row30328Orientation.signs 0 box30328_8_gram122_left

private def box30328_8_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram122_left 0 0 5 7 (-138080568547050) false).map Grid.toRows)
private def box30328_8_gram123_left : Option (Grid 12) := box30328_8_gram123_leftRows.map Grid.ofRows
private theorem box30328_8_gram123_left_eq : splitChild? row30328Orientation.signs box30328_8_gram122_left 0 0 5 7 (-138080568547050) false = box30328_8_gram123_left := by decide +kernel

private def box30328_8_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram122_left 0 0 5 7 (-138080568547050) true).map Grid.toRows)
private def box30328_8_gram123_right : Option (Grid 12) := box30328_8_gram123_rightRows.map Grid.ofRows
private theorem box30328_8_gram123_right_eq : splitChild? row30328Orientation.signs box30328_8_gram122_left 0 0 5 7 (-138080568547050) true = box30328_8_gram123_right := by decide +kernel

private def box30328_8_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram123_left.bind (run row30328Orientation.signs 13 0x10a5a175a075a0727251a0517150712072b5a1b5b2a571a5ba75))).map Grid.toRows)
private def box30328_8_gram124_run0 : Option (Grid 12) := box30328_8_gram124_run0Rows.map Grid.ofRows
private theorem box30328_8_gram124_run0_eq : (box30328_8_gram123_left.bind (run row30328Orientation.signs 13 0x10a5a175a075a0727251a0517150712072b5a1b5b2a571a5ba75)) = box30328_8_gram124_run0 := by decide +kernel

private theorem box30328_8_gram124_run : box30328_8_gram123_left.bind (run row30328Orientation.signs 13 0x10a5a175a075a0727251a0517150712072b5a1b5b2a571a5ba75) = box30328_8_gram124_run0 :=
  box30328_8_gram124_run0_eq

def box30328_8_gram124 : Tree 12 := .close 13 0x10a5a175a075a0727251a0517150712072b5a1b5b2a571a5ba75
private theorem box30328_8_gram124_checked : box30328_8_gram124.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram123_left = true :=
  Tree.checkToFrom_close_eq box30328_8_gram124_run (by decide +kernel)

private def box30328_8_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram123_right.bind (run row30328Orientation.signs 11 0xa075a0727251a0517150712072b5a1b5b2a571a5ba75))).map Grid.toRows)
private def box30328_8_gram125_run0 : Option (Grid 12) := box30328_8_gram125_run0Rows.map Grid.ofRows
private theorem box30328_8_gram125_run0_eq : (box30328_8_gram123_right.bind (run row30328Orientation.signs 11 0xa075a0727251a0517150712072b5a1b5b2a571a5ba75)) = box30328_8_gram125_run0 := by decide +kernel

private theorem box30328_8_gram125_run : box30328_8_gram123_right.bind (run row30328Orientation.signs 11 0xa075a0727251a0517150712072b5a1b5b2a571a5ba75) = box30328_8_gram125_run0 :=
  box30328_8_gram125_run0_eq

def box30328_8_gram125 : Tree 12 := .close 11 0xa075a0727251a0517150712072b5a1b5b2a571a5ba75
private theorem box30328_8_gram125_checked : box30328_8_gram125.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram123_right = true :=
  Tree.checkToFrom_close_eq box30328_8_gram125_run (by decide +kernel)

def box30328_8_gram123 : Tree 12 := .split 0 0x0 5 7 (-138080568547050) box30328_8_gram124 box30328_8_gram125
private theorem box30328_8_gram123_checked : box30328_8_gram123.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram122_left = true :=
  Tree.checkToFrom_split_eq box30328_8_gram123_run box30328_8_gram123_left_eq box30328_8_gram123_right_eq box30328_8_gram124_checked box30328_8_gram125_checked

private def box30328_8_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram122_right.bind (run row30328Orientation.signs 3 0x7120a0737230))).map Grid.toRows)
private def box30328_8_gram126_run0 : Option (Grid 12) := box30328_8_gram126_run0Rows.map Grid.ofRows
private theorem box30328_8_gram126_run0_eq : (box30328_8_gram122_right.bind (run row30328Orientation.signs 3 0x7120a0737230)) = box30328_8_gram126_run0 := by decide +kernel

private theorem box30328_8_gram126_run : box30328_8_gram122_right.bind (run row30328Orientation.signs 3 0x7120a0737230) = box30328_8_gram126_run0 :=
  box30328_8_gram126_run0_eq

private def box30328_8_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram126_run0 0 0 5 7 (-138080568547050) false).map Grid.toRows)
private def box30328_8_gram126_left : Option (Grid 12) := box30328_8_gram126_leftRows.map Grid.ofRows
private theorem box30328_8_gram126_left_eq : splitChild? row30328Orientation.signs box30328_8_gram126_run0 0 0 5 7 (-138080568547050) false = box30328_8_gram126_left := by decide +kernel

private def box30328_8_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram126_run0 0 0 5 7 (-138080568547050) true).map Grid.toRows)
private def box30328_8_gram126_right : Option (Grid 12) := box30328_8_gram126_rightRows.map Grid.ofRows
private theorem box30328_8_gram126_right_eq : splitChild? row30328Orientation.signs box30328_8_gram126_run0 0 0 5 7 (-138080568547050) true = box30328_8_gram126_right := by decide +kernel

private def box30328_8_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram126_left.bind (run row30328Orientation.signs 32 0x87508730853080b68675876587a380a38073a8536572a3726072b07153207210321053b731b7a2b572b5b1a571a5b275a175b052a051a1b0b3a0a3707120b2107210a0b7b0a772b571a5b052a051a120b210a0b7b0a7b052a051a8b7a1b5b2a5ba75))).map Grid.toRows)
private def box30328_8_gram127_run0 : Option (Grid 12) := box30328_8_gram127_run0Rows.map Grid.ofRows
private theorem box30328_8_gram127_run0_eq : (box30328_8_gram126_left.bind (run row30328Orientation.signs 32 0x87508730853080b68675876587a380a38073a8536572a3726072b07153207210321053b731b7a2b572b5b1a571a5b275a175b052a051a1b0b3a0a3707120b2107210a0b7b0a772b571a5b052a051a120b210a0b7b0a7b052a051a8b7a1b5b2a5ba75)) = box30328_8_gram127_run0 := by decide +kernel

private def box30328_8_gram127_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram127_run0.bind (run row30328Orientation.signs 17 0x87508730853080b68675876587a380a38073a8536572a3726072b071532072103210))).map Grid.toRows)
private def box30328_8_gram127_run32 : Option (Grid 12) := box30328_8_gram127_run32Rows.map Grid.ofRows
private theorem box30328_8_gram127_run32_eq : (box30328_8_gram127_run0.bind (run row30328Orientation.signs 17 0x87508730853080b68675876587a380a38073a8536572a3726072b071532072103210)) = box30328_8_gram127_run32 := by decide +kernel

private theorem box30328_8_gram127_run : box30328_8_gram126_left.bind (run row30328Orientation.signs 49 0x87508730853080b68675876587a380a38073a8536572a3726072b07153207210321053b731b7a2b572b5b1a571a5b275a175b052a051a1b0b3a0a3707120b2107210a0b7b0a772b571a5b052a051a120b210a0b7b0a7b052a051a8b7a1b5b2a5ba75) = box30328_8_gram127_run32 :=
  run_from_eq row30328Orientation.signs 32 17 0x87508730853080b68675876587a380a38073a8536572a3726072b07153207210321053b731b7a2b572b5b1a571a5b275a175b052a051a1b0b3a0a3707120b2107210a0b7b0a772b571a5b052a051a120b210a0b7b0a7b052a051a8b7a1b5b2a5ba75 box30328_8_gram127_run0_eq (box30328_8_gram127_run32_eq)

def box30328_8_gram127 : Tree 12 := .close 49 0x87508730853080b68675876587a380a38073a8536572a3726072b07153207210321053b731b7a2b572b5b1a571a5b275a175b052a051a1b0b3a0a3707120b2107210a0b7b0a772b571a5b052a051a120b210a0b7b0a7b052a051a8b7a1b5b2a5ba75
private theorem box30328_8_gram127_checked : box30328_8_gram127.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram126_left = true :=
  Tree.checkToFrom_close_eq box30328_8_gram127_run (by decide +kernel)

private def box30328_8_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram126_right.bind (run row30328Orientation.signs 9 0xb0a7b075b052a051b210a1b7b0a771a5ba75))).map Grid.toRows)
private def box30328_8_gram128_run0 : Option (Grid 12) := box30328_8_gram128_run0Rows.map Grid.ofRows
private theorem box30328_8_gram128_run0_eq : (box30328_8_gram126_right.bind (run row30328Orientation.signs 9 0xb0a7b075b052a051b210a1b7b0a771a5ba75)) = box30328_8_gram128_run0 := by decide +kernel

private theorem box30328_8_gram128_run : box30328_8_gram126_right.bind (run row30328Orientation.signs 9 0xb0a7b075b052a051b210a1b7b0a771a5ba75) = box30328_8_gram128_run0 :=
  box30328_8_gram128_run0_eq

def box30328_8_gram128 : Tree 12 := .close 9 0xb0a7b075b052a051b210a1b7b0a771a5ba75
private theorem box30328_8_gram128_checked : box30328_8_gram128.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram126_right = true :=
  Tree.checkToFrom_close_eq box30328_8_gram128_run (by decide +kernel)

def box30328_8_gram126 : Tree 12 := .split 3 0x7120a0737230 5 7 (-138080568547050) box30328_8_gram127 box30328_8_gram128
private theorem box30328_8_gram126_checked : box30328_8_gram126.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram122_right = true :=
  Tree.checkToFrom_split_eq box30328_8_gram126_run box30328_8_gram126_left_eq box30328_8_gram126_right_eq box30328_8_gram127_checked box30328_8_gram128_checked

def box30328_8_gram122 : Tree 12 := .split 3 0x3120b0522150 0 7 (88234466724835) box30328_8_gram123 box30328_8_gram126
private theorem box30328_8_gram122_checked : box30328_8_gram122.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram121_left = true :=
  Tree.checkToFrom_split_eq box30328_8_gram122_run box30328_8_gram122_left_eq box30328_8_gram122_right_eq box30328_8_gram123_checked box30328_8_gram126_checked

private theorem box30328_8_gram129_run : box30328_8_gram121_right.bind (run row30328Orientation.signs 0 0x0) = box30328_8_gram121_right :=
  run_from_zero row30328Orientation.signs 0 box30328_8_gram121_right

private def box30328_8_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram121_right 0 0 0 7 (88234466724835) false).map Grid.toRows)
private def box30328_8_gram129_left : Option (Grid 12) := box30328_8_gram129_leftRows.map Grid.ofRows
private theorem box30328_8_gram129_left_eq : splitChild? row30328Orientation.signs box30328_8_gram121_right 0 0 0 7 (88234466724835) false = box30328_8_gram129_left := by decide +kernel

private def box30328_8_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram121_right 0 0 0 7 (88234466724835) true).map Grid.toRows)
private def box30328_8_gram129_right : Option (Grid 12) := box30328_8_gram129_rightRows.map Grid.ofRows
private theorem box30328_8_gram129_right_eq : splitChild? row30328Orientation.signs box30328_8_gram121_right 0 0 0 7 (88234466724835) true = box30328_8_gram129_right := by decide +kernel

private theorem box30328_8_gram130_run : box30328_8_gram129_left.bind (run row30328Orientation.signs 0 0x0) = box30328_8_gram129_left :=
  run_from_zero row30328Orientation.signs 0 box30328_8_gram129_left

private def box30328_8_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram129_left 0 0 5 7 (-138080568547050) false).map Grid.toRows)
private def box30328_8_gram130_left : Option (Grid 12) := box30328_8_gram130_leftRows.map Grid.ofRows
private theorem box30328_8_gram130_left_eq : splitChild? row30328Orientation.signs box30328_8_gram129_left 0 0 5 7 (-138080568547050) false = box30328_8_gram130_left := by decide +kernel

private def box30328_8_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram129_left 0 0 5 7 (-138080568547050) true).map Grid.toRows)
private def box30328_8_gram130_right : Option (Grid 12) := box30328_8_gram130_rightRows.map Grid.ofRows
private theorem box30328_8_gram130_right_eq : splitChild? row30328Orientation.signs box30328_8_gram129_left 0 0 5 7 (-138080568547050) true = box30328_8_gram130_right := by decide +kernel

private def box30328_8_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram130_left.bind (run row30328Orientation.signs 14 0xb0a7b075a075b052a051a1b0b2a0a0b7b0a7b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_8_gram131_run0 : Option (Grid 12) := box30328_8_gram131_run0Rows.map Grid.ofRows
private theorem box30328_8_gram131_run0_eq : (box30328_8_gram130_left.bind (run row30328Orientation.signs 14 0xb0a7b075a075b052a051a1b0b2a0a0b7b0a7b052a051a1b5b2a5ba75)) = box30328_8_gram131_run0 := by decide +kernel

private theorem box30328_8_gram131_run : box30328_8_gram130_left.bind (run row30328Orientation.signs 14 0xb0a7b075a075b052a051a1b0b2a0a0b7b0a7b052a051a1b5b2a5ba75) = box30328_8_gram131_run0 :=
  box30328_8_gram131_run0_eq

def box30328_8_gram131 : Tree 12 := .close 14 0xb0a7b075a075b052a051a1b0b2a0a0b7b0a7b052a051a1b5b2a5ba75
private theorem box30328_8_gram131_checked : box30328_8_gram131.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram130_left = true :=
  Tree.checkToFrom_close_eq box30328_8_gram131_run (by decide +kernel)

private def box30328_8_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram130_right.bind (run row30328Orientation.signs 14 0xa076a6b5a0756052a0516570a1b771a56052712065b772b5b2a5ba75))).map Grid.toRows)
private def box30328_8_gram132_run0 : Option (Grid 12) := box30328_8_gram132_run0Rows.map Grid.ofRows
private theorem box30328_8_gram132_run0_eq : (box30328_8_gram130_right.bind (run row30328Orientation.signs 14 0xa076a6b5a0756052a0516570a1b771a56052712065b772b5b2a5ba75)) = box30328_8_gram132_run0 := by decide +kernel

private theorem box30328_8_gram132_run : box30328_8_gram130_right.bind (run row30328Orientation.signs 14 0xa076a6b5a0756052a0516570a1b771a56052712065b772b5b2a5ba75) = box30328_8_gram132_run0 :=
  box30328_8_gram132_run0_eq

def box30328_8_gram132 : Tree 12 := .close 14 0xa076a6b5a0756052a0516570a1b771a56052712065b772b5b2a5ba75
private theorem box30328_8_gram132_checked : box30328_8_gram132.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram130_right = true :=
  Tree.checkToFrom_close_eq box30328_8_gram132_run (by decide +kernel)

def box30328_8_gram130 : Tree 12 := .split 0 0x0 5 7 (-138080568547050) box30328_8_gram131 box30328_8_gram132
private theorem box30328_8_gram130_checked : box30328_8_gram130.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram129_left = true :=
  Tree.checkToFrom_split_eq box30328_8_gram130_run box30328_8_gram130_left_eq box30328_8_gram130_right_eq box30328_8_gram131_checked box30328_8_gram132_checked

private def box30328_8_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram129_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_8_gram133_run0 : Option (Grid 12) := box30328_8_gram133_run0Rows.map Grid.ofRows
private theorem box30328_8_gram133_run0_eq : (box30328_8_gram129_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_8_gram133_run0 := by decide +kernel

private theorem box30328_8_gram133_run : box30328_8_gram129_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_8_gram133_run0 :=
  box30328_8_gram133_run0_eq

private def box30328_8_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram133_run0 0 0 5 7 (-138080568547050) false).map Grid.toRows)
private def box30328_8_gram133_left : Option (Grid 12) := box30328_8_gram133_leftRows.map Grid.ofRows
private theorem box30328_8_gram133_left_eq : splitChild? row30328Orientation.signs box30328_8_gram133_run0 0 0 5 7 (-138080568547050) false = box30328_8_gram133_left := by decide +kernel

private def box30328_8_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram133_run0 0 0 5 7 (-138080568547050) true).map Grid.toRows)
private def box30328_8_gram133_right : Option (Grid 12) := box30328_8_gram133_rightRows.map Grid.ofRows
private theorem box30328_8_gram133_right_eq : splitChild? row30328Orientation.signs box30328_8_gram133_run0 0 0 5 7 (-138080568547050) true = box30328_8_gram133_right := by decide +kernel

private def box30328_8_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram133_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75))).map Grid.toRows)
private def box30328_8_gram134_run0 : Option (Grid 12) := box30328_8_gram134_run0Rows.map Grid.ofRows
private theorem box30328_8_gram134_run0_eq : (box30328_8_gram133_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75)) = box30328_8_gram134_run0 := by decide +kernel

private theorem box30328_8_gram134_run : box30328_8_gram133_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75) = box30328_8_gram134_run0 :=
  box30328_8_gram134_run0_eq

private def box30328_8_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram134_run0 0 0 0 5 (146842405722272) false).map Grid.toRows)
private def box30328_8_gram134_left : Option (Grid 12) := box30328_8_gram134_leftRows.map Grid.ofRows
private theorem box30328_8_gram134_left_eq : splitChild? row30328Orientation.signs box30328_8_gram134_run0 0 0 0 5 (146842405722272) false = box30328_8_gram134_left := by decide +kernel

private def box30328_8_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram134_run0 0 0 0 5 (146842405722272) true).map Grid.toRows)
private def box30328_8_gram134_right : Option (Grid 12) := box30328_8_gram134_rightRows.map Grid.ofRows
private theorem box30328_8_gram134_right_eq : splitChild? row30328Orientation.signs box30328_8_gram134_run0 0 0 0 5 (146842405722272) true = box30328_8_gram134_right := by decide +kernel

private def box30328_8_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram134_left.bind (run row30328Orientation.signs 32 0x826386538253538285726372537287327632653272a032a063b882b6a2b58675b27587b382a3a8738273a8536572a3725372a07272a032a0b370b310531031b7a0b7b0a7a2b572b571a5b275a372b052a051b3a0b2a072a032a0a370a1207120a0b7b0a772b5b052a051a1b0b2a0a0b7b0a7b052a0512150))).map Grid.toRows)
private def box30328_8_gram135_run0 : Option (Grid 12) := box30328_8_gram135_run0Rows.map Grid.ofRows
private theorem box30328_8_gram135_run0_eq : (box30328_8_gram134_left.bind (run row30328Orientation.signs 32 0x826386538253538285726372537287327632653272a032a063b882b6a2b58675b27587b382a3a8738273a8536572a3725372a07272a032a0b370b310531031b7a0b7b0a7a2b572b571a5b275a372b052a051b3a0b2a072a032a0a370a1207120a0b7b0a772b5b052a051a1b0b2a0a0b7b0a7b052a0512150)) = box30328_8_gram135_run0 := by decide +kernel

private def box30328_8_gram135_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram135_run0.bind (run row30328Orientation.signs 28 0x826386538253538285726372537287327632653272a032a063b882b6a2b58675b27587b382a3a8738273a8536572a3725372a07272a032a0))).map Grid.toRows)
private def box30328_8_gram135_run32 : Option (Grid 12) := box30328_8_gram135_run32Rows.map Grid.ofRows
private theorem box30328_8_gram135_run32_eq : (box30328_8_gram135_run0.bind (run row30328Orientation.signs 28 0x826386538253538285726372537287327632653272a032a063b882b6a2b58675b27587b382a3a8738273a8536572a3725372a07272a032a0)) = box30328_8_gram135_run32 := by decide +kernel

private theorem box30328_8_gram135_run : box30328_8_gram134_left.bind (run row30328Orientation.signs 60 0x826386538253538285726372537287327632653272a032a063b882b6a2b58675b27587b382a3a8738273a8536572a3725372a07272a032a0b370b310531031b7a0b7b0a7a2b572b571a5b275a372b052a051b3a0b2a072a032a0a370a1207120a0b7b0a772b5b052a051a1b0b2a0a0b7b0a7b052a0512150) = box30328_8_gram135_run32 :=
  run_from_eq row30328Orientation.signs 32 28 0x826386538253538285726372537287327632653272a032a063b882b6a2b58675b27587b382a3a8738273a8536572a3725372a07272a032a0b370b310531031b7a0b7b0a7a2b572b571a5b275a372b052a051b3a0b2a072a032a0a370a1207120a0b7b0a772b5b052a051a1b0b2a0a0b7b0a7b052a0512150 box30328_8_gram135_run0_eq (box30328_8_gram135_run32_eq)

def box30328_8_gram135 : Tree 12 := .close 60 0x826386538253538285726372537287327632653272a032a063b882b6a2b58675b27587b382a3a8738273a8536572a3725372a07272a032a0b370b310531031b7a0b7b0a7a2b572b571a5b275a372b052a051b3a0b2a072a032a0a370a1207120a0b7b0a772b5b052a051a1b0b2a0a0b7b0a7b052a0512150
private theorem box30328_8_gram135_checked : box30328_8_gram135.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram134_left = true :=
  Tree.checkToFrom_close_eq box30328_8_gram135_run (by decide +kernel)

private def box30328_8_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram134_right.bind (run row30328Orientation.signs 32 0x21858265819465838653825398726372917281728732653271b072a032a0531063b882b692a6a2b5b1a5867582a3a8738273a853a25397a26572a372a172a072b052b271b071a051a6b065b0a1b071b072a032a031706510b310531053b792a6a2b5b1a5a672a372a17261723172a0726072b052b271b071a051a1b071b0b3a072a032a072b5a0b571a5b0a5a372a172b052b271a051a1b072a032707120721072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052b2a1a0512150))).map Grid.toRows)
private def box30328_8_gram136_run0 : Option (Grid 12) := box30328_8_gram136_run0Rows.map Grid.ofRows
private theorem box30328_8_gram136_run0_eq : (box30328_8_gram134_right.bind (run row30328Orientation.signs 32 0x21858265819465838653825398726372917281728732653271b072a032a0531063b882b692a6a2b5b1a5867582a3a8738273a853a25397a26572a372a172a072b052b271b071a051a6b065b0a1b071b072a032a031706510b310531053b792a6a2b5b1a5a672a372a17261723172a0726072b052b271b071a051a1b071b0b3a072a032a072b5a0b571a5b0a5a372a172b052b271a051a1b072a032707120721072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052b2a1a0512150)) = box30328_8_gram136_run0 := by decide +kernel

private def box30328_8_gram136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram136_run0.bind (run row30328Orientation.signs 32 0x21858265819465838653825398726372917281728732653271b072a032a0531063b882b692a6a2b5b1a5867582a3a8738273a853a25397a26572a372a172a072b052b271b071a051a6b065b0a1b071b072a032a031706510b310531053b792a6a2b5b1a5a672a372a17261723172a0726072b052b271b071a051a1b0))).map Grid.toRows)
private def box30328_8_gram136_run32 : Option (Grid 12) := box30328_8_gram136_run32Rows.map Grid.ofRows
private theorem box30328_8_gram136_run32_eq : (box30328_8_gram136_run0.bind (run row30328Orientation.signs 32 0x21858265819465838653825398726372917281728732653271b072a032a0531063b882b692a6a2b5b1a5867582a3a8738273a853a25397a26572a372a172a072b052b271b071a051a6b065b0a1b071b072a032a031706510b310531053b792a6a2b5b1a5a672a372a17261723172a0726072b052b271b071a051a1b0)) = box30328_8_gram136_run32 := by decide +kernel

private def box30328_8_gram136_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram136_run32.bind (run row30328Orientation.signs 30 0x21858265819465838653825398726372917281728732653271b072a032a0531063b882b692a6a2b5b1a5867582a3a8738273a853a25397a26572a372))).map Grid.toRows)
private def box30328_8_gram136_run64 : Option (Grid 12) := box30328_8_gram136_run64Rows.map Grid.ofRows
private theorem box30328_8_gram136_run64_eq : (box30328_8_gram136_run32.bind (run row30328Orientation.signs 30 0x21858265819465838653825398726372917281728732653271b072a032a0531063b882b692a6a2b5b1a5867582a3a8738273a853a25397a26572a372)) = box30328_8_gram136_run64 := by decide +kernel

private theorem box30328_8_gram136_run : box30328_8_gram134_right.bind (run row30328Orientation.signs 94 0x21858265819465838653825398726372917281728732653271b072a032a0531063b882b692a6a2b5b1a5867582a3a8738273a853a25397a26572a372a172a072b052b271b071a051a6b065b0a1b071b072a032a031706510b310531053b792a6a2b5b1a5a672a372a17261723172a0726072b052b271b071a051a1b071b0b3a072a032a072b5a0b571a5b0a5a372a172b052b271a051a1b072a032707120721072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052b2a1a0512150) = box30328_8_gram136_run64 :=
  run_from_eq row30328Orientation.signs 32 62 0x21858265819465838653825398726372917281728732653271b072a032a0531063b882b692a6a2b5b1a5867582a3a8738273a853a25397a26572a372a172a072b052b271b071a051a6b065b0a1b071b072a032a031706510b310531053b792a6a2b5b1a5a672a372a17261723172a0726072b052b271b071a051a1b071b0b3a072a032a072b5a0b571a5b0a5a372a172b052b271a051a1b072a032707120721072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052b2a1a0512150 box30328_8_gram136_run0_eq (run_from_eq row30328Orientation.signs 32 30 0x21858265819465838653825398726372917281728732653271b072a032a0531063b882b692a6a2b5b1a5867582a3a8738273a853a25397a26572a372a172a072b052b271b071a051a6b065b0a1b071b072a032a031706510b310531053b792a6a2b5b1a5a672a372a17261723172a0726072b052b271b071a051a1b0 box30328_8_gram136_run32_eq (box30328_8_gram136_run64_eq))

def box30328_8_gram136 : Tree 12 := .close 94 0x21858265819465838653825398726372917281728732653271b072a032a0531063b882b692a6a2b5b1a5867582a3a8738273a853a25397a26572a372a172a072b052b271b071a051a6b065b0a1b071b072a032a031706510b310531053b792a6a2b5b1a5a672a372a17261723172a0726072b052b271b071a051a1b071b0b3a072a032a072b5a0b571a5b0a5a372a172b052b271a051a1b072a032707120721072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052b2a1a0512150
private theorem box30328_8_gram136_checked : box30328_8_gram136.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram134_right = true :=
  Tree.checkToFrom_close_eq box30328_8_gram136_run (by decide +kernel)

def box30328_8_gram134 : Tree 12 := .split 3 0xa1b5b2a5ba75 0 5 (146842405722272) box30328_8_gram135 box30328_8_gram136
private theorem box30328_8_gram134_checked : box30328_8_gram134.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram133_left = true :=
  Tree.checkToFrom_split_eq box30328_8_gram134_run box30328_8_gram134_left_eq box30328_8_gram134_right_eq box30328_8_gram135_checked box30328_8_gram136_checked

private def box30328_8_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram133_right.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75))).map Grid.toRows)
private def box30328_8_gram137_run0 : Option (Grid 12) := box30328_8_gram137_run0Rows.map Grid.ofRows
private theorem box30328_8_gram137_run0_eq : (box30328_8_gram133_right.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75)) = box30328_8_gram137_run0 := by decide +kernel

private theorem box30328_8_gram137_run : box30328_8_gram133_right.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75) = box30328_8_gram137_run0 :=
  box30328_8_gram137_run0_eq

private def box30328_8_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram137_run0 0 0 0 5 (146842405722272) false).map Grid.toRows)
private def box30328_8_gram137_left : Option (Grid 12) := box30328_8_gram137_leftRows.map Grid.ofRows
private theorem box30328_8_gram137_left_eq : splitChild? row30328Orientation.signs box30328_8_gram137_run0 0 0 0 5 (146842405722272) false = box30328_8_gram137_left := by decide +kernel

private def box30328_8_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram137_run0 0 0 0 5 (146842405722272) true).map Grid.toRows)
private def box30328_8_gram137_right : Option (Grid 12) := box30328_8_gram137_rightRows.map Grid.ofRows
private theorem box30328_8_gram137_right_eq : splitChild? row30328Orientation.signs box30328_8_gram137_run0 0 0 0 5 (146842405722272) true = box30328_8_gram137_right := by decide +kernel

private def box30328_8_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram137_left.bind (run row30328Orientation.signs 11 0xb0a7b075b052a051a120b210a0b7b0a7b052a0512150))).map Grid.toRows)
private def box30328_8_gram138_run0 : Option (Grid 12) := box30328_8_gram138_run0Rows.map Grid.ofRows
private theorem box30328_8_gram138_run0_eq : (box30328_8_gram137_left.bind (run row30328Orientation.signs 11 0xb0a7b075b052a051a120b210a0b7b0a7b052a0512150)) = box30328_8_gram138_run0 := by decide +kernel

private theorem box30328_8_gram138_run : box30328_8_gram137_left.bind (run row30328Orientation.signs 11 0xb0a7b075b052a051a120b210a0b7b0a7b052a0512150) = box30328_8_gram138_run0 :=
  box30328_8_gram138_run0_eq

def box30328_8_gram138 : Tree 12 := .close 11 0xb0a7b075b052a051a120b210a0b7b0a7b052a0512150
private theorem box30328_8_gram138_checked : box30328_8_gram138.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram137_left = true :=
  Tree.checkToFrom_close_eq box30328_8_gram138_run (by decide +kernel)

private def box30328_8_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram137_right.bind (run row30328Orientation.signs 7 0x712072b5a0b571a5a152b0522150))).map Grid.toRows)
private def box30328_8_gram139_run0 : Option (Grid 12) := box30328_8_gram139_run0Rows.map Grid.ofRows
private theorem box30328_8_gram139_run0_eq : (box30328_8_gram137_right.bind (run row30328Orientation.signs 7 0x712072b5a0b571a5a152b0522150)) = box30328_8_gram139_run0 := by decide +kernel

private theorem box30328_8_gram139_run : box30328_8_gram137_right.bind (run row30328Orientation.signs 7 0x712072b5a0b571a5a152b0522150) = box30328_8_gram139_run0 :=
  box30328_8_gram139_run0_eq

private def box30328_8_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram139_run0 0 0 0 7 (99956054524322) false).map Grid.toRows)
private def box30328_8_gram139_left : Option (Grid 12) := box30328_8_gram139_leftRows.map Grid.ofRows
private theorem box30328_8_gram139_left_eq : splitChild? row30328Orientation.signs box30328_8_gram139_run0 0 0 0 7 (99956054524322) false = box30328_8_gram139_left := by decide +kernel

private def box30328_8_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram139_run0 0 0 0 7 (99956054524322) true).map Grid.toRows)
private def box30328_8_gram139_right : Option (Grid 12) := box30328_8_gram139_rightRows.map Grid.ofRows
private theorem box30328_8_gram139_right_eq : splitChild? row30328Orientation.signs box30328_8_gram139_run0 0 0 0 7 (99956054524322) true = box30328_8_gram139_right := by decide +kernel

private def box30328_8_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram139_left.bind (run row30328Orientation.signs 8 0xa520a210a0b7b075b052b27171207210))).map Grid.toRows)
private def box30328_8_gram140_run0 : Option (Grid 12) := box30328_8_gram140_run0Rows.map Grid.ofRows
private theorem box30328_8_gram140_run0_eq : (box30328_8_gram139_left.bind (run row30328Orientation.signs 8 0xa520a210a0b7b075b052b27171207210)) = box30328_8_gram140_run0 := by decide +kernel

private theorem box30328_8_gram140_run : box30328_8_gram139_left.bind (run row30328Orientation.signs 8 0xa520a210a0b7b075b052b27171207210) = box30328_8_gram140_run0 :=
  box30328_8_gram140_run0_eq

def box30328_8_gram140 : Tree 12 := .close 8 0xa520a210a0b7b075b052b27171207210
private theorem box30328_8_gram140_checked : box30328_8_gram140.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram139_left = true :=
  Tree.checkToFrom_close_eq box30328_8_gram140_run (by decide +kernel)

private def box30328_8_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram139_right.bind (run row30328Orientation.signs 12 0x51707150712072b571a5a17272a07120b210b0a7a0737230))).map Grid.toRows)
private def box30328_8_gram141_run0 : Option (Grid 12) := box30328_8_gram141_run0Rows.map Grid.ofRows
private theorem box30328_8_gram141_run0_eq : (box30328_8_gram139_right.bind (run row30328Orientation.signs 12 0x51707150712072b571a5a17272a07120b210b0a7a0737230)) = box30328_8_gram141_run0 := by decide +kernel

private theorem box30328_8_gram141_run : box30328_8_gram139_right.bind (run row30328Orientation.signs 12 0x51707150712072b571a5a17272a07120b210b0a7a0737230) = box30328_8_gram141_run0 :=
  box30328_8_gram141_run0_eq

def box30328_8_gram141 : Tree 12 := .close 12 0x51707150712072b571a5a17272a07120b210b0a7a0737230
private theorem box30328_8_gram141_checked : box30328_8_gram141.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram139_right = true :=
  Tree.checkToFrom_close_eq box30328_8_gram141_run (by decide +kernel)

def box30328_8_gram139 : Tree 12 := .split 7 0x712072b5a0b571a5a152b0522150 0 7 (99956054524322) box30328_8_gram140 box30328_8_gram141
private theorem box30328_8_gram139_checked : box30328_8_gram139.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram137_right = true :=
  Tree.checkToFrom_split_eq box30328_8_gram139_run box30328_8_gram139_left_eq box30328_8_gram139_right_eq box30328_8_gram140_checked box30328_8_gram141_checked

def box30328_8_gram137 : Tree 12 := .split 3 0xa1b5b2a5ba75 0 5 (146842405722272) box30328_8_gram138 box30328_8_gram139
private theorem box30328_8_gram137_checked : box30328_8_gram137.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram133_right = true :=
  Tree.checkToFrom_split_eq box30328_8_gram137_run box30328_8_gram137_left_eq box30328_8_gram137_right_eq box30328_8_gram138_checked box30328_8_gram139_checked

def box30328_8_gram133 : Tree 12 := .split 1 0xa073 5 7 (-138080568547050) box30328_8_gram134 box30328_8_gram137
private theorem box30328_8_gram133_checked : box30328_8_gram133.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram129_right = true :=
  Tree.checkToFrom_split_eq box30328_8_gram133_run box30328_8_gram133_left_eq box30328_8_gram133_right_eq box30328_8_gram134_checked box30328_8_gram137_checked

def box30328_8_gram129 : Tree 12 := .split 0 0x0 0 7 (88234466724835) box30328_8_gram130 box30328_8_gram133
private theorem box30328_8_gram129_checked : box30328_8_gram129.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram121_right = true :=
  Tree.checkToFrom_split_eq box30328_8_gram129_run box30328_8_gram129_left_eq box30328_8_gram129_right_eq box30328_8_gram130_checked box30328_8_gram133_checked

def box30328_8_gram121 : Tree 12 := .split 2 0xa1b5ba75 0 5 (135120817922785) box30328_8_gram122 box30328_8_gram129
theorem box30328_8_gram121_checked : box30328_8_gram121.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram93_right = true :=
  Tree.checkToFrom_split_eq box30328_8_gram121_run box30328_8_gram121_left_eq box30328_8_gram121_right_eq box30328_8_gram122_checked box30328_8_gram129_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
