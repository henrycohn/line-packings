module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box01.Bounds

/-! # Gram checks for row 12134 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12134_1_gram118_run : box12134_1_gram88_right.bind (run row12134Orientation.signs 0 0x0) = box12134_1_gram88_right :=
  run_from_zero row12134Orientation.signs 0 box12134_1_gram88_right

private def box12134_1_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram88_right 0 0 9 10 (109603744591009) false).map Grid.toRows)
private def box12134_1_gram118_left : Option (Grid 12) := box12134_1_gram118_leftRows.map Grid.ofRows
private theorem box12134_1_gram118_left_eq : splitChild? row12134Orientation.signs box12134_1_gram88_right 0 0 9 10 (109603744591009) false = box12134_1_gram118_left := by decide +kernel

private def box12134_1_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram88_right 0 0 9 10 (109603744591009) true).map Grid.toRows)
private def box12134_1_gram118_right : Option (Grid 12) := box12134_1_gram118_rightRows.map Grid.ofRows
private theorem box12134_1_gram118_right_eq : splitChild? row12134Orientation.signs box12134_1_gram88_right 0 0 9 10 (109603744591009) true = box12134_1_gram118_right := by decide +kernel

private def box12134_1_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram118_left.bind (run row12134Orientation.signs 1 0x97a4))).map Grid.toRows)
private def box12134_1_gram119_run0 : Option (Grid 12) := box12134_1_gram119_run0Rows.map Grid.ofRows
private theorem box12134_1_gram119_run0_eq : (box12134_1_gram118_left.bind (run row12134Orientation.signs 1 0x97a4)) = box12134_1_gram119_run0 := by decide +kernel

private theorem box12134_1_gram119_run : box12134_1_gram118_left.bind (run row12134Orientation.signs 1 0x97a4) = box12134_1_gram119_run0 :=
  box12134_1_gram119_run0_eq

private def box12134_1_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram119_run0 0 0 3 9 (157065249771694) false).map Grid.toRows)
private def box12134_1_gram119_left : Option (Grid 12) := box12134_1_gram119_leftRows.map Grid.ofRows
private theorem box12134_1_gram119_left_eq : splitChild? row12134Orientation.signs box12134_1_gram119_run0 0 0 3 9 (157065249771694) false = box12134_1_gram119_left := by decide +kernel

private def box12134_1_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram119_run0 0 0 3 9 (157065249771694) true).map Grid.toRows)
private def box12134_1_gram119_right : Option (Grid 12) := box12134_1_gram119_rightRows.map Grid.ofRows
private theorem box12134_1_gram119_right_eq : splitChild? row12134Orientation.signs box12134_1_gram119_run0 0 0 3 9 (157065249771694) true = box12134_1_gram119_right := by decide +kernel

private theorem box12134_1_gram120_run : box12134_1_gram119_left.bind (run row12134Orientation.signs 0 0x0) = box12134_1_gram119_left :=
  run_from_zero row12134Orientation.signs 0 box12134_1_gram119_left

private def box12134_1_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram119_left 0 0 3 10 (-62142239410325) false).map Grid.toRows)
private def box12134_1_gram120_left : Option (Grid 12) := box12134_1_gram120_leftRows.map Grid.ofRows
private theorem box12134_1_gram120_left_eq : splitChild? row12134Orientation.signs box12134_1_gram119_left 0 0 3 10 (-62142239410325) false = box12134_1_gram120_left := by decide +kernel

private def box12134_1_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram119_left 0 0 3 10 (-62142239410325) true).map Grid.toRows)
private def box12134_1_gram120_right : Option (Grid 12) := box12134_1_gram120_rightRows.map Grid.ofRows
private theorem box12134_1_gram120_right_eq : splitChild? row12134Orientation.signs box12134_1_gram119_left 0 0 3 10 (-62142239410325) true = box12134_1_gram120_right := by decide +kernel

private theorem box12134_1_gram121_run : box12134_1_gram120_left.bind (run row12134Orientation.signs 0 0x0) = box12134_1_gram120_left :=
  run_from_zero row12134Orientation.signs 0 box12134_1_gram120_left

private def box12134_1_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram120_left 0 0 9 10 (62142239410324) false).map Grid.toRows)
private def box12134_1_gram121_left : Option (Grid 12) := box12134_1_gram121_leftRows.map Grid.ofRows
private theorem box12134_1_gram121_left_eq : splitChild? row12134Orientation.signs box12134_1_gram120_left 0 0 9 10 (62142239410324) false = box12134_1_gram121_left := by decide +kernel

private def box12134_1_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram120_left 0 0 9 10 (62142239410324) true).map Grid.toRows)
private def box12134_1_gram121_right : Option (Grid 12) := box12134_1_gram121_rightRows.map Grid.ofRows
private theorem box12134_1_gram121_right_eq : splitChild? row12134Orientation.signs box12134_1_gram120_left 0 0 9 10 (62142239410324) true = box12134_1_gram121_right := by decide +kernel

private def box12134_1_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram121_left.bind (run row12134Orientation.signs 32 0xb0a3a07370437081b0314310b3a943a9b3a7a397b1a4b794a1949174a1b381939783914340318740431043bab3a9b3a7a9b4b1a4b0a4b794a194917484939783a04340318740431084b9b8a9b4a943a9a9b4b3944031b4a943a9a9b4b4a9a9b4b4a997a4a893))).map Grid.toRows)
private def box12134_1_gram122_run0 : Option (Grid 12) := box12134_1_gram122_run0Rows.map Grid.ofRows
private theorem box12134_1_gram122_run0_eq : (box12134_1_gram121_left.bind (run row12134Orientation.signs 32 0xb0a3a07370437081b0314310b3a943a9b3a7a397b1a4b794a1949174a1b381939783914340318740431043bab3a9b3a7a9b4b1a4b0a4b794a194917484939783a04340318740431084b9b8a9b4a943a9a9b4b3944031b4a943a9a9b4b4a9a9b4b4a997a4a893)) = box12134_1_gram122_run0 := by decide +kernel

private def box12134_1_gram122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram122_run0.bind (run row12134Orientation.signs 19 0xb0a3a07370437081b0314310b3a943a9b3a7a397b1a4b794a1949174a1b38193978391434031))).map Grid.toRows)
private def box12134_1_gram122_run32 : Option (Grid 12) := box12134_1_gram122_run32Rows.map Grid.ofRows
private theorem box12134_1_gram122_run32_eq : (box12134_1_gram122_run0.bind (run row12134Orientation.signs 19 0xb0a3a07370437081b0314310b3a943a9b3a7a397b1a4b794a1949174a1b38193978391434031)) = box12134_1_gram122_run32 := by decide +kernel

private theorem box12134_1_gram122_run : box12134_1_gram121_left.bind (run row12134Orientation.signs 51 0xb0a3a07370437081b0314310b3a943a9b3a7a397b1a4b794a1949174a1b381939783914340318740431043bab3a9b3a7a9b4b1a4b0a4b794a194917484939783a04340318740431084b9b8a9b4a943a9a9b4b3944031b4a943a9a9b4b4a9a9b4b4a997a4a893) = box12134_1_gram122_run32 :=
  run_from_eq row12134Orientation.signs 32 19 0xb0a3a07370437081b0314310b3a943a9b3a7a397b1a4b794a1949174a1b381939783914340318740431043bab3a9b3a7a9b4b1a4b0a4b794a194917484939783a04340318740431084b9b8a9b4a943a9a9b4b3944031b4a943a9a9b4b4a9a9b4b4a997a4a893 box12134_1_gram122_run0_eq (box12134_1_gram122_run32_eq)

def box12134_1_gram122 : Tree 12 := .close 51 0xb0a3a07370437081b0314310b3a943a9b3a7a397b1a4b794a1949174a1b381939783914340318740431043bab3a9b3a7a9b4b1a4b0a4b794a194917484939783a04340318740431084b9b8a9b4a943a9a9b4b3944031b4a943a9a9b4b4a9a9b4b4a997a4a893
private theorem box12134_1_gram122_checked : box12134_1_gram122.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram121_left = true :=
  Tree.checkToFrom_close_eq box12134_1_gram122_run (by decide +kernel)

private def box12134_1_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram121_right.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_1_gram123_run0 : Option (Grid 12) := box12134_1_gram123_run0Rows.map Grid.ofRows
private theorem box12134_1_gram123_run0_eq : (box12134_1_gram121_right.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_1_gram123_run0 := by decide +kernel

private theorem box12134_1_gram123_run : box12134_1_gram121_right.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_1_gram123_run0 :=
  box12134_1_gram123_run0_eq

private def box12134_1_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram123_run0 0 0 3 9 (133334497181351) false).map Grid.toRows)
private def box12134_1_gram123_left : Option (Grid 12) := box12134_1_gram123_leftRows.map Grid.ofRows
private theorem box12134_1_gram123_left_eq : splitChild? row12134Orientation.signs box12134_1_gram123_run0 0 0 3 9 (133334497181351) false = box12134_1_gram123_left := by decide +kernel

private def box12134_1_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram123_run0 0 0 3 9 (133334497181351) true).map Grid.toRows)
private def box12134_1_gram123_right : Option (Grid 12) := box12134_1_gram123_rightRows.map Grid.ofRows
private theorem box12134_1_gram123_right_eq : splitChild? row12134Orientation.signs box12134_1_gram123_run0 0 0 3 9 (133334497181351) true = box12134_1_gram123_right := by decide +kernel

private theorem box12134_1_gram124_run : box12134_1_gram123_left.bind (run row12134Orientation.signs 0 0x0) = box12134_1_gram123_left :=
  run_from_zero row12134Orientation.signs 0 box12134_1_gram123_left

private def box12134_1_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram123_left 0 0 3 10 (-85872992000668) false).map Grid.toRows)
private def box12134_1_gram124_left : Option (Grid 12) := box12134_1_gram124_leftRows.map Grid.ofRows
private theorem box12134_1_gram124_left_eq : splitChild? row12134Orientation.signs box12134_1_gram123_left 0 0 3 10 (-85872992000668) false = box12134_1_gram124_left := by decide +kernel

private def box12134_1_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram123_left 0 0 3 10 (-85872992000668) true).map Grid.toRows)
private def box12134_1_gram124_right : Option (Grid 12) := box12134_1_gram124_rightRows.map Grid.ofRows
private theorem box12134_1_gram124_right_eq : splitChild? row12134Orientation.signs box12134_1_gram123_left 0 0 3 10 (-85872992000668) true = box12134_1_gram124_right := by decide +kernel

private def box12134_1_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram124_left.bind (run row12134Orientation.signs 8 0x304143b9b3a7b79497a3978387a3a893))).map Grid.toRows)
private def box12134_1_gram125_run0 : Option (Grid 12) := box12134_1_gram125_run0Rows.map Grid.ofRows
private theorem box12134_1_gram125_run0_eq : (box12134_1_gram124_left.bind (run row12134Orientation.signs 8 0x304143b9b3a7b79497a3978387a3a893)) = box12134_1_gram125_run0 := by decide +kernel

private theorem box12134_1_gram125_run : box12134_1_gram124_left.bind (run row12134Orientation.signs 8 0x304143b9b3a7b79497a3978387a3a893) = box12134_1_gram125_run0 :=
  box12134_1_gram125_run0_eq

def box12134_1_gram125 : Tree 12 := .close 8 0x304143b9b3a7b79497a3978387a3a893
private theorem box12134_1_gram125_checked : box12134_1_gram125.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram124_left = true :=
  Tree.checkToFrom_close_eq box12134_1_gram125_run (by decide +kernel)

private def box12134_1_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram124_right.bind (run row12134Orientation.signs 8 0x304143b9b3a7b794978343a987a3a893))).map Grid.toRows)
private def box12134_1_gram126_run0 : Option (Grid 12) := box12134_1_gram126_run0Rows.map Grid.ofRows
private theorem box12134_1_gram126_run0_eq : (box12134_1_gram124_right.bind (run row12134Orientation.signs 8 0x304143b9b3a7b794978343a987a3a893)) = box12134_1_gram126_run0 := by decide +kernel

private theorem box12134_1_gram126_run : box12134_1_gram124_right.bind (run row12134Orientation.signs 8 0x304143b9b3a7b794978343a987a3a893) = box12134_1_gram126_run0 :=
  box12134_1_gram126_run0_eq

def box12134_1_gram126 : Tree 12 := .close 8 0x304143b9b3a7b794978343a987a3a893
private theorem box12134_1_gram126_checked : box12134_1_gram126.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram124_right = true :=
  Tree.checkToFrom_close_eq box12134_1_gram126_run (by decide +kernel)

def box12134_1_gram124 : Tree 12 := .split 0 0x0 3 10 (-85872992000668) box12134_1_gram125 box12134_1_gram126
private theorem box12134_1_gram124_checked : box12134_1_gram124.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram123_left = true :=
  Tree.checkToFrom_split_eq box12134_1_gram124_run box12134_1_gram124_left_eq box12134_1_gram124_right_eq box12134_1_gram125_checked box12134_1_gram126_checked

private def box12134_1_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram123_right.bind (run row12134Orientation.signs 1 0x8193))).map Grid.toRows)
private def box12134_1_gram127_run0 : Option (Grid 12) := box12134_1_gram127_run0Rows.map Grid.ofRows
private theorem box12134_1_gram127_run0_eq : (box12134_1_gram123_right.bind (run row12134Orientation.signs 1 0x8193)) = box12134_1_gram127_run0 := by decide +kernel

private theorem box12134_1_gram127_run : box12134_1_gram123_right.bind (run row12134Orientation.signs 1 0x8193) = box12134_1_gram127_run0 :=
  box12134_1_gram127_run0_eq

private def box12134_1_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram127_run0 0 0 3 10 (-85872992000668) false).map Grid.toRows)
private def box12134_1_gram127_left : Option (Grid 12) := box12134_1_gram127_leftRows.map Grid.ofRows
private theorem box12134_1_gram127_left_eq : splitChild? row12134Orientation.signs box12134_1_gram127_run0 0 0 3 10 (-85872992000668) false = box12134_1_gram127_left := by decide +kernel

private def box12134_1_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram127_run0 0 0 3 10 (-85872992000668) true).map Grid.toRows)
private def box12134_1_gram127_right : Option (Grid 12) := box12134_1_gram127_rightRows.map Grid.ofRows
private theorem box12134_1_gram127_right_eq : splitChild? row12134Orientation.signs box12134_1_gram127_run0 0 0 3 10 (-85872992000668) true = box12134_1_gram127_right := by decide +kernel

private def box12134_1_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram127_left.bind (run row12134Orientation.signs 6 0x304143988471817387a3a893))).map Grid.toRows)
private def box12134_1_gram128_run0 : Option (Grid 12) := box12134_1_gram128_run0Rows.map Grid.ofRows
private theorem box12134_1_gram128_run0_eq : (box12134_1_gram127_left.bind (run row12134Orientation.signs 6 0x304143988471817387a3a893)) = box12134_1_gram128_run0 := by decide +kernel

private theorem box12134_1_gram128_run : box12134_1_gram127_left.bind (run row12134Orientation.signs 6 0x304143988471817387a3a893) = box12134_1_gram128_run0 :=
  box12134_1_gram128_run0_eq

def box12134_1_gram128 : Tree 12 := .close 6 0x304143988471817387a3a893
private theorem box12134_1_gram128_checked : box12134_1_gram128.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram127_left = true :=
  Tree.checkToFrom_close_eq box12134_1_gram128_run (by decide +kernel)

private def box12134_1_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram127_right.bind (run row12134Orientation.signs 16 0x304143b94398b3a7b79497a39783847187318193917497bab794978387a3a893))).map Grid.toRows)
private def box12134_1_gram129_run0 : Option (Grid 12) := box12134_1_gram129_run0Rows.map Grid.ofRows
private theorem box12134_1_gram129_run0_eq : (box12134_1_gram127_right.bind (run row12134Orientation.signs 16 0x304143b94398b3a7b79497a39783847187318193917497bab794978387a3a893)) = box12134_1_gram129_run0 := by decide +kernel

private theorem box12134_1_gram129_run : box12134_1_gram127_right.bind (run row12134Orientation.signs 16 0x304143b94398b3a7b79497a39783847187318193917497bab794978387a3a893) = box12134_1_gram129_run0 :=
  box12134_1_gram129_run0_eq

def box12134_1_gram129 : Tree 12 := .close 16 0x304143b94398b3a7b79497a39783847187318193917497bab794978387a3a893
private theorem box12134_1_gram129_checked : box12134_1_gram129.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram127_right = true :=
  Tree.checkToFrom_close_eq box12134_1_gram129_run (by decide +kernel)

def box12134_1_gram127 : Tree 12 := .split 1 0x8193 3 10 (-85872992000668) box12134_1_gram128 box12134_1_gram129
private theorem box12134_1_gram127_checked : box12134_1_gram127.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram123_right = true :=
  Tree.checkToFrom_split_eq box12134_1_gram127_run box12134_1_gram127_left_eq box12134_1_gram127_right_eq box12134_1_gram128_checked box12134_1_gram129_checked

def box12134_1_gram123 : Tree 12 := .split 1 0xb4a9 3 9 (133334497181351) box12134_1_gram124 box12134_1_gram127
private theorem box12134_1_gram123_checked : box12134_1_gram123.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram121_right = true :=
  Tree.checkToFrom_split_eq box12134_1_gram123_run box12134_1_gram123_left_eq box12134_1_gram123_right_eq box12134_1_gram124_checked box12134_1_gram127_checked

def box12134_1_gram121 : Tree 12 := .split 0 0x0 9 10 (62142239410324) box12134_1_gram122 box12134_1_gram123
private theorem box12134_1_gram121_checked : box12134_1_gram121.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram120_left = true :=
  Tree.checkToFrom_split_eq box12134_1_gram121_run box12134_1_gram121_left_eq box12134_1_gram121_right_eq box12134_1_gram122_checked box12134_1_gram123_checked

private def box12134_1_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram120_right.bind (run row12134Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box12134_1_gram130_run0 : Option (Grid 12) := box12134_1_gram130_run0Rows.map Grid.ofRows
private theorem box12134_1_gram130_run0_eq : (box12134_1_gram120_right.bind (run row12134Orientation.signs 1 0x87a3)) = box12134_1_gram130_run0 := by decide +kernel

private theorem box12134_1_gram130_run : box12134_1_gram120_right.bind (run row12134Orientation.signs 1 0x87a3) = box12134_1_gram130_run0 :=
  box12134_1_gram130_run0_eq

private def box12134_1_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram130_run0 0 0 9 10 (62142239410324) false).map Grid.toRows)
private def box12134_1_gram130_left : Option (Grid 12) := box12134_1_gram130_leftRows.map Grid.ofRows
private theorem box12134_1_gram130_left_eq : splitChild? row12134Orientation.signs box12134_1_gram130_run0 0 0 9 10 (62142239410324) false = box12134_1_gram130_left := by decide +kernel

private def box12134_1_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram130_run0 0 0 9 10 (62142239410324) true).map Grid.toRows)
private def box12134_1_gram130_right : Option (Grid 12) := box12134_1_gram130_rightRows.map Grid.ofRows
private theorem box12134_1_gram130_right_eq : splitChild? row12134Orientation.signs box12134_1_gram130_run0 0 0 9 10 (62142239410324) true = box12134_1_gram130_right := by decide +kernel

private def box12134_1_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram130_left.bind (run row12134Orientation.signs 27 0xb076b0a4a0947094a0739073a043704340314310978387919041403143a9a9b4b79481934391b4a9a9b491749783b4a997a487a3a893))).map Grid.toRows)
private def box12134_1_gram131_run0 : Option (Grid 12) := box12134_1_gram131_run0Rows.map Grid.ofRows
private theorem box12134_1_gram131_run0_eq : (box12134_1_gram130_left.bind (run row12134Orientation.signs 27 0xb076b0a4a0947094a0739073a043704340314310978387919041403143a9a9b4b79481934391b4a9a9b491749783b4a997a487a3a893)) = box12134_1_gram131_run0 := by decide +kernel

private theorem box12134_1_gram131_run : box12134_1_gram130_left.bind (run row12134Orientation.signs 27 0xb076b0a4a0947094a0739073a043704340314310978387919041403143a9a9b4b79481934391b4a9a9b491749783b4a997a487a3a893) = box12134_1_gram131_run0 :=
  box12134_1_gram131_run0_eq

def box12134_1_gram131 : Tree 12 := .close 27 0xb076b0a4a0947094a0739073a043704340314310978387919041403143a9a9b4b79481934391b4a9a9b491749783b4a997a487a3a893
private theorem box12134_1_gram131_checked : box12134_1_gram131.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram130_left = true :=
  Tree.checkToFrom_close_eq box12134_1_gram131_run (by decide +kernel)

private def box12134_1_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram130_right.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_1_gram132_run0 : Option (Grid 12) := box12134_1_gram132_run0Rows.map Grid.ofRows
private theorem box12134_1_gram132_run0_eq : (box12134_1_gram130_right.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_1_gram132_run0 := by decide +kernel

private theorem box12134_1_gram132_run : box12134_1_gram130_right.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_1_gram132_run0 :=
  box12134_1_gram132_run0_eq

private def box12134_1_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram132_run0 0 0 3 9 (133334497181351) false).map Grid.toRows)
private def box12134_1_gram132_left : Option (Grid 12) := box12134_1_gram132_leftRows.map Grid.ofRows
private theorem box12134_1_gram132_left_eq : splitChild? row12134Orientation.signs box12134_1_gram132_run0 0 0 3 9 (133334497181351) false = box12134_1_gram132_left := by decide +kernel

private def box12134_1_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram132_run0 0 0 3 9 (133334497181351) true).map Grid.toRows)
private def box12134_1_gram132_right : Option (Grid 12) := box12134_1_gram132_rightRows.map Grid.ofRows
private theorem box12134_1_gram132_right_eq : splitChild? row12134Orientation.signs box12134_1_gram132_run0 0 0 3 9 (133334497181351) true = box12134_1_gram132_right := by decide +kernel

private def box12134_1_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram132_left.bind (run row12134Orientation.signs 32 0x90739743704390414031431043bab3a9b3a7b394a3949174978387914031431097bab794917497838731403143a9819343919174978397bab79487a3a8939783))).map Grid.toRows)
private def box12134_1_gram133_run0 : Option (Grid 12) := box12134_1_gram133_run0Rows.map Grid.ofRows
private theorem box12134_1_gram133_run0_eq : (box12134_1_gram132_left.bind (run row12134Orientation.signs 32 0x90739743704390414031431043bab3a9b3a7b394a3949174978387914031431097bab794917497838731403143a9819343919174978397bab79487a3a8939783)) = box12134_1_gram133_run0 := by decide +kernel

private theorem box12134_1_gram133_run : box12134_1_gram132_left.bind (run row12134Orientation.signs 32 0x90739743704390414031431043bab3a9b3a7b394a3949174978387914031431097bab794917497838731403143a9819343919174978397bab79487a3a8939783) = box12134_1_gram133_run0 :=
  box12134_1_gram133_run0_eq

def box12134_1_gram133 : Tree 12 := .close 32 0x90739743704390414031431043bab3a9b3a7b394a3949174978387914031431097bab794917497838731403143a9819343919174978397bab79487a3a8939783
private theorem box12134_1_gram133_checked : box12134_1_gram133.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram132_left = true :=
  Tree.checkToFrom_close_eq box12134_1_gram133_run (by decide +kernel)

private def box12134_1_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram132_right.bind (run row12134Orientation.signs 25 0x90739743704390414031431043bab3a9b3a7b394a3949783879140314310403143a981934391917497bab794978387a3a893))).map Grid.toRows)
private def box12134_1_gram134_run0 : Option (Grid 12) := box12134_1_gram134_run0Rows.map Grid.ofRows
private theorem box12134_1_gram134_run0_eq : (box12134_1_gram132_right.bind (run row12134Orientation.signs 25 0x90739743704390414031431043bab3a9b3a7b394a3949783879140314310403143a981934391917497bab794978387a3a893)) = box12134_1_gram134_run0 := by decide +kernel

private theorem box12134_1_gram134_run : box12134_1_gram132_right.bind (run row12134Orientation.signs 25 0x90739743704390414031431043bab3a9b3a7b394a3949783879140314310403143a981934391917497bab794978387a3a893) = box12134_1_gram134_run0 :=
  box12134_1_gram134_run0_eq

def box12134_1_gram134 : Tree 12 := .close 25 0x90739743704390414031431043bab3a9b3a7b394a3949783879140314310403143a981934391917497bab794978387a3a893
private theorem box12134_1_gram134_checked : box12134_1_gram134.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram132_right = true :=
  Tree.checkToFrom_close_eq box12134_1_gram134_run (by decide +kernel)

def box12134_1_gram132 : Tree 12 := .split 1 0xb4a9 3 9 (133334497181351) box12134_1_gram133 box12134_1_gram134
private theorem box12134_1_gram132_checked : box12134_1_gram132.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram130_right = true :=
  Tree.checkToFrom_split_eq box12134_1_gram132_run box12134_1_gram132_left_eq box12134_1_gram132_right_eq box12134_1_gram133_checked box12134_1_gram134_checked

def box12134_1_gram130 : Tree 12 := .split 1 0x87a3 9 10 (62142239410324) box12134_1_gram131 box12134_1_gram132
private theorem box12134_1_gram130_checked : box12134_1_gram130.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram120_right = true :=
  Tree.checkToFrom_split_eq box12134_1_gram130_run box12134_1_gram130_left_eq box12134_1_gram130_right_eq box12134_1_gram131_checked box12134_1_gram132_checked

def box12134_1_gram120 : Tree 12 := .split 0 0x0 3 10 (-62142239410325) box12134_1_gram121 box12134_1_gram130
private theorem box12134_1_gram120_checked : box12134_1_gram120.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram119_left = true :=
  Tree.checkToFrom_split_eq box12134_1_gram120_run box12134_1_gram120_left_eq box12134_1_gram120_right_eq box12134_1_gram121_checked box12134_1_gram130_checked

private def box12134_1_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram119_right.bind (run row12134Orientation.signs 1 0x9183))).map Grid.toRows)
private def box12134_1_gram135_run0 : Option (Grid 12) := box12134_1_gram135_run0Rows.map Grid.ofRows
private theorem box12134_1_gram135_run0_eq : (box12134_1_gram119_right.bind (run row12134Orientation.signs 1 0x9183)) = box12134_1_gram135_run0 := by decide +kernel

private theorem box12134_1_gram135_run : box12134_1_gram119_right.bind (run row12134Orientation.signs 1 0x9183) = box12134_1_gram135_run0 :=
  box12134_1_gram135_run0_eq

private def box12134_1_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram135_run0 0 0 3 10 (-62142239410325) false).map Grid.toRows)
private def box12134_1_gram135_left : Option (Grid 12) := box12134_1_gram135_leftRows.map Grid.ofRows
private theorem box12134_1_gram135_left_eq : splitChild? row12134Orientation.signs box12134_1_gram135_run0 0 0 3 10 (-62142239410325) false = box12134_1_gram135_left := by decide +kernel

private def box12134_1_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram135_run0 0 0 3 10 (-62142239410325) true).map Grid.toRows)
private def box12134_1_gram135_right : Option (Grid 12) := box12134_1_gram135_rightRows.map Grid.ofRows
private theorem box12134_1_gram135_right_eq : splitChild? row12134Orientation.signs box12134_1_gram135_run0 0 0 3 10 (-62142239410325) true = box12134_1_gram135_right := by decide +kernel

private theorem box12134_1_gram136_run : box12134_1_gram135_left.bind (run row12134Orientation.signs 0 0x0) = box12134_1_gram135_left :=
  run_from_zero row12134Orientation.signs 0 box12134_1_gram135_left

private def box12134_1_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram135_left 0 0 9 10 (62142239410324) false).map Grid.toRows)
private def box12134_1_gram136_left : Option (Grid 12) := box12134_1_gram136_leftRows.map Grid.ofRows
private theorem box12134_1_gram136_left_eq : splitChild? row12134Orientation.signs box12134_1_gram135_left 0 0 9 10 (62142239410324) false = box12134_1_gram136_left := by decide +kernel

private def box12134_1_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram135_left 0 0 9 10 (62142239410324) true).map Grid.toRows)
private def box12134_1_gram136_right : Option (Grid 12) := box12134_1_gram136_rightRows.map Grid.ofRows
private theorem box12134_1_gram136_right_eq : splitChild? row12134Orientation.signs box12134_1_gram135_left 0 0 9 10 (62142239410324) true = box12134_1_gram136_right := by decide +kernel

private def box12134_1_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram136_left.bind (run row12134Orientation.signs 14 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a997a4))).map Grid.toRows)
private def box12134_1_gram137_run0 : Option (Grid 12) := box12134_1_gram137_run0Rows.map Grid.ofRows
private theorem box12134_1_gram137_run0_eq : (box12134_1_gram136_left.bind (run row12134Orientation.signs 14 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a997a4)) = box12134_1_gram137_run0 := by decide +kernel

private theorem box12134_1_gram137_run : box12134_1_gram136_left.bind (run row12134Orientation.signs 14 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a997a4) = box12134_1_gram137_run0 :=
  box12134_1_gram137_run0_eq

private def box12134_1_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram137_run0 0 0 3 9 (180796002362036) false).map Grid.toRows)
private def box12134_1_gram137_left : Option (Grid 12) := box12134_1_gram137_leftRows.map Grid.ofRows
private theorem box12134_1_gram137_left_eq : splitChild? row12134Orientation.signs box12134_1_gram137_run0 0 0 3 9 (180796002362036) false = box12134_1_gram137_left := by decide +kernel

private def box12134_1_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram137_run0 0 0 3 9 (180796002362036) true).map Grid.toRows)
private def box12134_1_gram137_right : Option (Grid 12) := box12134_1_gram137_rightRows.map Grid.ofRows
private theorem box12134_1_gram137_right_eq : splitChild? row12134Orientation.signs box12134_1_gram137_run0 0 0 3 9 (180796002362036) true = box12134_1_gram137_right := by decide +kernel

private def box12134_1_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram137_left.bind (run row12134Orientation.signs 22 0x93414310917497a3978387914031431043a94398a9b4917497834081847187414031b4a984a9a9b4a8938193))).map Grid.toRows)
private def box12134_1_gram138_run0 : Option (Grid 12) := box12134_1_gram138_run0Rows.map Grid.ofRows
private theorem box12134_1_gram138_run0_eq : (box12134_1_gram137_left.bind (run row12134Orientation.signs 22 0x93414310917497a3978387914031431043a94398a9b4917497834081847187414031b4a984a9a9b4a8938193)) = box12134_1_gram138_run0 := by decide +kernel

private theorem box12134_1_gram138_run : box12134_1_gram137_left.bind (run row12134Orientation.signs 22 0x93414310917497a3978387914031431043a94398a9b4917497834081847187414031b4a984a9a9b4a8938193) = box12134_1_gram138_run0 :=
  box12134_1_gram138_run0_eq

def box12134_1_gram138 : Tree 12 := .close 22 0x93414310917497a3978387914031431043a94398a9b4917497834081847187414031b4a984a9a9b4a8938193
private theorem box12134_1_gram138_checked : box12134_1_gram138.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram137_left = true :=
  Tree.checkToFrom_close_eq box12134_1_gram138_run (by decide +kernel)

private def box12134_1_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram137_right.bind (run row12134Orientation.signs 8 0x91a7a194917497839741873181939183))).map Grid.toRows)
private def box12134_1_gram139_run0 : Option (Grid 12) := box12134_1_gram139_run0Rows.map Grid.ofRows
private theorem box12134_1_gram139_run0_eq : (box12134_1_gram137_right.bind (run row12134Orientation.signs 8 0x91a7a194917497839741873181939183)) = box12134_1_gram139_run0 := by decide +kernel

private theorem box12134_1_gram139_run : box12134_1_gram137_right.bind (run row12134Orientation.signs 8 0x91a7a194917497839741873181939183) = box12134_1_gram139_run0 :=
  box12134_1_gram139_run0_eq

def box12134_1_gram139 : Tree 12 := .close 8 0x91a7a194917497839741873181939183
private theorem box12134_1_gram139_checked : box12134_1_gram139.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram137_right = true :=
  Tree.checkToFrom_close_eq box12134_1_gram139_run (by decide +kernel)

def box12134_1_gram137 : Tree 12 := .split 14 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a997a4 3 9 (180796002362036) box12134_1_gram138 box12134_1_gram139
private theorem box12134_1_gram137_checked : box12134_1_gram137.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram136_left = true :=
  Tree.checkToFrom_split_eq box12134_1_gram137_run box12134_1_gram137_left_eq box12134_1_gram137_right_eq box12134_1_gram138_checked box12134_1_gram139_checked

private def box12134_1_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram136_right.bind (run row12134Orientation.signs 2 0x84b9b4a9))).map Grid.toRows)
private def box12134_1_gram140_run0 : Option (Grid 12) := box12134_1_gram140_run0Rows.map Grid.ofRows
private theorem box12134_1_gram140_run0_eq : (box12134_1_gram136_right.bind (run row12134Orientation.signs 2 0x84b9b4a9)) = box12134_1_gram140_run0 := by decide +kernel

private theorem box12134_1_gram140_run : box12134_1_gram136_right.bind (run row12134Orientation.signs 2 0x84b9b4a9) = box12134_1_gram140_run0 :=
  box12134_1_gram140_run0_eq

private def box12134_1_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram140_run0 0 0 3 9 (180796002362036) false).map Grid.toRows)
private def box12134_1_gram140_left : Option (Grid 12) := box12134_1_gram140_leftRows.map Grid.ofRows
private theorem box12134_1_gram140_left_eq : splitChild? row12134Orientation.signs box12134_1_gram140_run0 0 0 3 9 (180796002362036) false = box12134_1_gram140_left := by decide +kernel

private def box12134_1_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram140_run0 0 0 3 9 (180796002362036) true).map Grid.toRows)
private def box12134_1_gram140_right : Option (Grid 12) := box12134_1_gram140_rightRows.map Grid.ofRows
private theorem box12134_1_gram140_right_eq : splitChild? row12134Orientation.signs box12134_1_gram140_run0 0 0 3 9 (180796002362036) true = box12134_1_gram140_right := by decide +kernel

private def box12134_1_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram140_left.bind (run row12134Orientation.signs 32 0x439890a48493847187414031431043988493a09384718741403143104398849384718741403143104398849384718741403143104398849384718741403143104398849384718741403143108493403143104398849340314310439884934031431040314398a07370818471873190318193))).map Grid.toRows)
private def box12134_1_gram141_run0 : Option (Grid 12) := box12134_1_gram141_run0Rows.map Grid.ofRows
private theorem box12134_1_gram141_run0_eq : (box12134_1_gram140_left.bind (run row12134Orientation.signs 32 0x439890a48493847187414031431043988493a09384718741403143104398849384718741403143104398849384718741403143104398849384718741403143104398849384718741403143108493403143104398849340314310439884934031431040314398a07370818471873190318193)) = box12134_1_gram141_run0 := by decide +kernel

private def box12134_1_gram141_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram141_run0.bind (run row12134Orientation.signs 25 0x439890a48493847187414031431043988493a093847187414031431043988493847187414031431043988493847187414031))).map Grid.toRows)
private def box12134_1_gram141_run32 : Option (Grid 12) := box12134_1_gram141_run32Rows.map Grid.ofRows
private theorem box12134_1_gram141_run32_eq : (box12134_1_gram141_run0.bind (run row12134Orientation.signs 25 0x439890a48493847187414031431043988493a093847187414031431043988493847187414031431043988493847187414031)) = box12134_1_gram141_run32 := by decide +kernel

private theorem box12134_1_gram141_run : box12134_1_gram140_left.bind (run row12134Orientation.signs 57 0x439890a48493847187414031431043988493a09384718741403143104398849384718741403143104398849384718741403143104398849384718741403143104398849384718741403143108493403143104398849340314310439884934031431040314398a07370818471873190318193) = box12134_1_gram141_run32 :=
  run_from_eq row12134Orientation.signs 32 25 0x439890a48493847187414031431043988493a09384718741403143104398849384718741403143104398849384718741403143104398849384718741403143104398849384718741403143108493403143104398849340314310439884934031431040314398a07370818471873190318193 box12134_1_gram141_run0_eq (box12134_1_gram141_run32_eq)

private def box12134_1_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram141_run32 0 0 3 10 (-85872992000668) false).map Grid.toRows)
private def box12134_1_gram141_left : Option (Grid 12) := box12134_1_gram141_leftRows.map Grid.ofRows
private theorem box12134_1_gram141_left_eq : splitChild? row12134Orientation.signs box12134_1_gram141_run32 0 0 3 10 (-85872992000668) false = box12134_1_gram141_left := by decide +kernel

private def box12134_1_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram141_run32 0 0 3 10 (-85872992000668) true).map Grid.toRows)
private def box12134_1_gram141_right : Option (Grid 12) := box12134_1_gram141_rightRows.map Grid.ofRows
private theorem box12134_1_gram141_right_eq : splitChild? row12134Orientation.signs box12134_1_gram141_run32 0 0 3 10 (-85872992000668) true = box12134_1_gram141_right := by decide +kernel

private def box12134_1_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram141_left.bind (run row12134Orientation.signs 19 0x318787a47184817487a3a87384718741a890849090a4a09487a390a3a893a093a07340314310))).map Grid.toRows)
private def box12134_1_gram142_run0 : Option (Grid 12) := box12134_1_gram142_run0Rows.map Grid.ofRows
private theorem box12134_1_gram142_run0_eq : (box12134_1_gram141_left.bind (run row12134Orientation.signs 19 0x318787a47184817487a3a87384718741a890849090a4a09487a390a3a893a093a07340314310)) = box12134_1_gram142_run0 := by decide +kernel

private theorem box12134_1_gram142_run : box12134_1_gram141_left.bind (run row12134Orientation.signs 19 0x318787a47184817487a3a87384718741a890849090a4a09487a390a3a893a093a07340314310) = box12134_1_gram142_run0 :=
  box12134_1_gram142_run0_eq

def box12134_1_gram142 : Tree 12 := .close 19 0x318787a47184817487a3a87384718741a890849090a4a09487a390a3a893a093a07340314310
private theorem box12134_1_gram142_checked : box12134_1_gram142.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram141_left = true :=
  Tree.checkToFrom_close_eq box12134_1_gram142_run (by decide +kernel)

private def box12134_1_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram141_right.bind (run row12134Orientation.signs 32 0x109891a4a17490a3719397837483a07380738143879143918471934197318490a1904310a0947094917497a387a3a0939783408184718741a890849090a490a3a093a0734031))).map Grid.toRows)
private def box12134_1_gram143_run0 : Option (Grid 12) := box12134_1_gram143_run0Rows.map Grid.ofRows
private theorem box12134_1_gram143_run0_eq : (box12134_1_gram141_right.bind (run row12134Orientation.signs 32 0x109891a4a17490a3719397837483a07380738143879143918471934197318490a1904310a0947094917497a387a3a0939783408184718741a890849090a490a3a093a0734031)) = box12134_1_gram143_run0 := by decide +kernel

private def box12134_1_gram143_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram143_run0.bind (run row12134Orientation.signs 3 0x109891a4a174))).map Grid.toRows)
private def box12134_1_gram143_run32 : Option (Grid 12) := box12134_1_gram143_run32Rows.map Grid.ofRows
private theorem box12134_1_gram143_run32_eq : (box12134_1_gram143_run0.bind (run row12134Orientation.signs 3 0x109891a4a174)) = box12134_1_gram143_run32 := by decide +kernel

private theorem box12134_1_gram143_run : box12134_1_gram141_right.bind (run row12134Orientation.signs 35 0x109891a4a17490a3719397837483a07380738143879143918471934197318490a1904310a0947094917497a387a3a0939783408184718741a890849090a490a3a093a0734031) = box12134_1_gram143_run32 :=
  run_from_eq row12134Orientation.signs 32 3 0x109891a4a17490a3719397837483a07380738143879143918471934197318490a1904310a0947094917497a387a3a0939783408184718741a890849090a490a3a093a0734031 box12134_1_gram143_run0_eq (box12134_1_gram143_run32_eq)

def box12134_1_gram143 : Tree 12 := .close 35 0x109891a4a17490a3719397837483a07380738143879143918471934197318490a1904310a0947094917497a387a3a0939783408184718741a890849090a490a3a093a0734031
private theorem box12134_1_gram143_checked : box12134_1_gram143.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram141_right = true :=
  Tree.checkToFrom_close_eq box12134_1_gram143_run (by decide +kernel)

def box12134_1_gram141 : Tree 12 := .split 57 0x439890a48493847187414031431043988493a09384718741403143104398849384718741403143104398849384718741403143104398849384718741403143104398849384718741403143108493403143104398849340314310439884934031431040314398a07370818471873190318193 3 10 (-85872992000668) box12134_1_gram142 box12134_1_gram143
private theorem box12134_1_gram141_checked : box12134_1_gram141.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram140_left = true :=
  Tree.checkToFrom_split_eq box12134_1_gram141_run box12134_1_gram141_left_eq box12134_1_gram141_right_eq box12134_1_gram142_checked box12134_1_gram143_checked

private def box12134_1_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram140_right.bind (run row12134Orientation.signs 18 0xa91091a7a197a1947194a093978387919031917490a39783a07370819741873181939183))).map Grid.toRows)
private def box12134_1_gram144_run0 : Option (Grid 12) := box12134_1_gram144_run0Rows.map Grid.ofRows
private theorem box12134_1_gram144_run0_eq : (box12134_1_gram140_right.bind (run row12134Orientation.signs 18 0xa91091a7a197a1947194a093978387919031917490a39783a07370819741873181939183)) = box12134_1_gram144_run0 := by decide +kernel

private theorem box12134_1_gram144_run : box12134_1_gram140_right.bind (run row12134Orientation.signs 18 0xa91091a7a197a1947194a093978387919031917490a39783a07370819741873181939183) = box12134_1_gram144_run0 :=
  box12134_1_gram144_run0_eq

def box12134_1_gram144 : Tree 12 := .close 18 0xa91091a7a197a1947194a093978387919031917490a39783a07370819741873181939183
private theorem box12134_1_gram144_checked : box12134_1_gram144.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram140_right = true :=
  Tree.checkToFrom_close_eq box12134_1_gram144_run (by decide +kernel)

def box12134_1_gram140 : Tree 12 := .split 2 0x84b9b4a9 3 9 (180796002362036) box12134_1_gram141 box12134_1_gram144
private theorem box12134_1_gram140_checked : box12134_1_gram140.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram136_right = true :=
  Tree.checkToFrom_split_eq box12134_1_gram140_run box12134_1_gram140_left_eq box12134_1_gram140_right_eq box12134_1_gram141_checked box12134_1_gram144_checked

def box12134_1_gram136 : Tree 12 := .split 0 0x0 9 10 (62142239410324) box12134_1_gram137 box12134_1_gram140
private theorem box12134_1_gram136_checked : box12134_1_gram136.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram135_left = true :=
  Tree.checkToFrom_split_eq box12134_1_gram136_run box12134_1_gram136_left_eq box12134_1_gram136_right_eq box12134_1_gram137_checked box12134_1_gram140_checked

private theorem box12134_1_gram145_run : box12134_1_gram135_right.bind (run row12134Orientation.signs 0 0x0) = box12134_1_gram135_right :=
  run_from_zero row12134Orientation.signs 0 box12134_1_gram135_right

private def box12134_1_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram135_right 0 0 9 10 (62142239410324) false).map Grid.toRows)
private def box12134_1_gram145_left : Option (Grid 12) := box12134_1_gram145_leftRows.map Grid.ofRows
private theorem box12134_1_gram145_left_eq : splitChild? row12134Orientation.signs box12134_1_gram135_right 0 0 9 10 (62142239410324) false = box12134_1_gram145_left := by decide +kernel

private def box12134_1_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram135_right 0 0 9 10 (62142239410324) true).map Grid.toRows)
private def box12134_1_gram145_right : Option (Grid 12) := box12134_1_gram145_rightRows.map Grid.ofRows
private theorem box12134_1_gram145_right_eq : splitChild? row12134Orientation.signs box12134_1_gram135_right 0 0 9 10 (62142239410324) true = box12134_1_gram145_right := by decide +kernel

private def box12134_1_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram145_left.bind (run row12134Orientation.signs 20 0x304143a9a9b44391b4a9a9b4917497838791b4a9a9b48193b4a9a9b491749783b4a997a487a3a893))).map Grid.toRows)
private def box12134_1_gram146_run0 : Option (Grid 12) := box12134_1_gram146_run0Rows.map Grid.ofRows
private theorem box12134_1_gram146_run0_eq : (box12134_1_gram145_left.bind (run row12134Orientation.signs 20 0x304143a9a9b44391b4a9a9b4917497838791b4a9a9b48193b4a9a9b491749783b4a997a487a3a893)) = box12134_1_gram146_run0 := by decide +kernel

private theorem box12134_1_gram146_run : box12134_1_gram145_left.bind (run row12134Orientation.signs 20 0x304143a9a9b44391b4a9a9b4917497838791b4a9a9b48193b4a9a9b491749783b4a997a487a3a893) = box12134_1_gram146_run0 :=
  box12134_1_gram146_run0_eq

def box12134_1_gram146 : Tree 12 := .close 20 0x304143a9a9b44391b4a9a9b4917497838791b4a9a9b48193b4a9a9b491749783b4a997a487a3a893
private theorem box12134_1_gram146_checked : box12134_1_gram146.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram145_left = true :=
  Tree.checkToFrom_close_eq box12134_1_gram146_run (by decide +kernel)

private def box12134_1_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram145_right.bind (run row12134Orientation.signs 2 0x84b9b4a9))).map Grid.toRows)
private def box12134_1_gram147_run0 : Option (Grid 12) := box12134_1_gram147_run0Rows.map Grid.ofRows
private theorem box12134_1_gram147_run0_eq : (box12134_1_gram145_right.bind (run row12134Orientation.signs 2 0x84b9b4a9)) = box12134_1_gram147_run0 := by decide +kernel

private theorem box12134_1_gram147_run : box12134_1_gram145_right.bind (run row12134Orientation.signs 2 0x84b9b4a9) = box12134_1_gram147_run0 :=
  box12134_1_gram147_run0_eq

private def box12134_1_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram147_run0 0 0 3 9 (180796002362036) false).map Grid.toRows)
private def box12134_1_gram147_left : Option (Grid 12) := box12134_1_gram147_leftRows.map Grid.ofRows
private theorem box12134_1_gram147_left_eq : splitChild? row12134Orientation.signs box12134_1_gram147_run0 0 0 3 9 (180796002362036) false = box12134_1_gram147_left := by decide +kernel

private def box12134_1_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram147_run0 0 0 3 9 (180796002362036) true).map Grid.toRows)
private def box12134_1_gram147_right : Option (Grid 12) := box12134_1_gram147_rightRows.map Grid.ofRows
private theorem box12134_1_gram147_right_eq : splitChild? row12134Orientation.signs box12134_1_gram147_run0 0 0 3 9 (180796002362036) true = box12134_1_gram147_right := by decide +kernel

private def box12134_1_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram147_left.bind (run row12134Orientation.signs 32 0x4391917497838791974191749783874184934310403143104398847187414031431043988493403143104398849340314310439884934031431040314398847187a3a8938193))).map Grid.toRows)
private def box12134_1_gram148_run0 : Option (Grid 12) := box12134_1_gram148_run0Rows.map Grid.ofRows
private theorem box12134_1_gram148_run0_eq : (box12134_1_gram147_left.bind (run row12134Orientation.signs 32 0x4391917497838791974191749783874184934310403143104398847187414031431043988493403143104398849340314310439884934031431040314398847187a3a8938193)) = box12134_1_gram148_run0 := by decide +kernel

private def box12134_1_gram148_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram148_run0.bind (run row12134Orientation.signs 3 0x439191749783))).map Grid.toRows)
private def box12134_1_gram148_run32 : Option (Grid 12) := box12134_1_gram148_run32Rows.map Grid.ofRows
private theorem box12134_1_gram148_run32_eq : (box12134_1_gram148_run0.bind (run row12134Orientation.signs 3 0x439191749783)) = box12134_1_gram148_run32 := by decide +kernel

private theorem box12134_1_gram148_run : box12134_1_gram147_left.bind (run row12134Orientation.signs 35 0x4391917497838791974191749783874184934310403143104398847187414031431043988493403143104398849340314310439884934031431040314398847187a3a8938193) = box12134_1_gram148_run32 :=
  run_from_eq row12134Orientation.signs 32 3 0x4391917497838791974191749783874184934310403143104398847187414031431043988493403143104398849340314310439884934031431040314398847187a3a8938193 box12134_1_gram148_run0_eq (box12134_1_gram148_run32_eq)

private def box12134_1_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram148_run32 0 0 9 10 (85872992000666) false).map Grid.toRows)
private def box12134_1_gram148_left : Option (Grid 12) := box12134_1_gram148_leftRows.map Grid.ofRows
private theorem box12134_1_gram148_left_eq : splitChild? row12134Orientation.signs box12134_1_gram148_run32 0 0 9 10 (85872992000666) false = box12134_1_gram148_left := by decide +kernel

private def box12134_1_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram148_run32 0 0 9 10 (85872992000666) true).map Grid.toRows)
private def box12134_1_gram148_right : Option (Grid 12) := box12134_1_gram148_rightRows.map Grid.ofRows
private theorem box12134_1_gram148_right_eq : splitChild? row12134Orientation.signs box12134_1_gram148_run32 0 0 9 10 (85872992000666) true = box12134_1_gram148_right := by decide +kernel

private def box12134_1_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram148_left.bind (run row12134Orientation.signs 1 0x3041))).map Grid.toRows)
private def box12134_1_gram149_run0 : Option (Grid 12) := box12134_1_gram149_run0Rows.map Grid.ofRows
private theorem box12134_1_gram149_run0_eq : (box12134_1_gram148_left.bind (run row12134Orientation.signs 1 0x3041)) = box12134_1_gram149_run0 := by decide +kernel

private theorem box12134_1_gram149_run : box12134_1_gram148_left.bind (run row12134Orientation.signs 1 0x3041) = box12134_1_gram149_run0 :=
  box12134_1_gram149_run0_eq

def box12134_1_gram149 : Tree 12 := .close 1 0x3041
private theorem box12134_1_gram149_checked : box12134_1_gram149.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram148_left = true :=
  Tree.checkToFrom_close_eq box12134_1_gram149_run (by decide +kernel)

private def box12134_1_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram148_right.bind (run row12134Orientation.signs 1 0x3041))).map Grid.toRows)
private def box12134_1_gram150_run0 : Option (Grid 12) := box12134_1_gram150_run0Rows.map Grid.ofRows
private theorem box12134_1_gram150_run0_eq : (box12134_1_gram148_right.bind (run row12134Orientation.signs 1 0x3041)) = box12134_1_gram150_run0 := by decide +kernel

private theorem box12134_1_gram150_run : box12134_1_gram148_right.bind (run row12134Orientation.signs 1 0x3041) = box12134_1_gram150_run0 :=
  box12134_1_gram150_run0_eq

def box12134_1_gram150 : Tree 12 := .close 1 0x3041
private theorem box12134_1_gram150_checked : box12134_1_gram150.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram148_right = true :=
  Tree.checkToFrom_close_eq box12134_1_gram150_run (by decide +kernel)

def box12134_1_gram148 : Tree 12 := .split 35 0x4391917497838791974191749783874184934310403143104398847187414031431043988493403143104398849340314310439884934031431040314398847187a3a8938193 9 10 (85872992000666) box12134_1_gram149 box12134_1_gram150
private theorem box12134_1_gram148_checked : box12134_1_gram148.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram147_left = true :=
  Tree.checkToFrom_split_eq box12134_1_gram148_run box12134_1_gram148_left_eq box12134_1_gram148_right_eq box12134_1_gram149_checked box12134_1_gram150_checked

private def box12134_1_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram147_right.bind (run row12134Orientation.signs 20 0x9431431091a7a197a194719497838791403143104398917497838471974187314031439881939183))).map Grid.toRows)
private def box12134_1_gram151_run0 : Option (Grid 12) := box12134_1_gram151_run0Rows.map Grid.ofRows
private theorem box12134_1_gram151_run0_eq : (box12134_1_gram147_right.bind (run row12134Orientation.signs 20 0x9431431091a7a197a194719497838791403143104398917497838471974187314031439881939183)) = box12134_1_gram151_run0 := by decide +kernel

private theorem box12134_1_gram151_run : box12134_1_gram147_right.bind (run row12134Orientation.signs 20 0x9431431091a7a197a194719497838791403143104398917497838471974187314031439881939183) = box12134_1_gram151_run0 :=
  box12134_1_gram151_run0_eq

def box12134_1_gram151 : Tree 12 := .close 20 0x9431431091a7a197a194719497838791403143104398917497838471974187314031439881939183
private theorem box12134_1_gram151_checked : box12134_1_gram151.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram147_right = true :=
  Tree.checkToFrom_close_eq box12134_1_gram151_run (by decide +kernel)

def box12134_1_gram147 : Tree 12 := .split 2 0x84b9b4a9 3 9 (180796002362036) box12134_1_gram148 box12134_1_gram151
private theorem box12134_1_gram147_checked : box12134_1_gram147.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram145_right = true :=
  Tree.checkToFrom_split_eq box12134_1_gram147_run box12134_1_gram147_left_eq box12134_1_gram147_right_eq box12134_1_gram148_checked box12134_1_gram151_checked

def box12134_1_gram145 : Tree 12 := .split 0 0x0 9 10 (62142239410324) box12134_1_gram146 box12134_1_gram147
private theorem box12134_1_gram145_checked : box12134_1_gram145.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram135_right = true :=
  Tree.checkToFrom_split_eq box12134_1_gram145_run box12134_1_gram145_left_eq box12134_1_gram145_right_eq box12134_1_gram146_checked box12134_1_gram147_checked

def box12134_1_gram135 : Tree 12 := .split 1 0x9183 3 10 (-62142239410325) box12134_1_gram136 box12134_1_gram145
private theorem box12134_1_gram135_checked : box12134_1_gram135.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram119_right = true :=
  Tree.checkToFrom_split_eq box12134_1_gram135_run box12134_1_gram135_left_eq box12134_1_gram135_right_eq box12134_1_gram136_checked box12134_1_gram145_checked

def box12134_1_gram119 : Tree 12 := .split 1 0x97a4 3 9 (157065249771694) box12134_1_gram120 box12134_1_gram135
private theorem box12134_1_gram119_checked : box12134_1_gram119.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram118_left = true :=
  Tree.checkToFrom_split_eq box12134_1_gram119_run box12134_1_gram119_left_eq box12134_1_gram119_right_eq box12134_1_gram120_checked box12134_1_gram135_checked

private def box12134_1_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram118_right.bind (run row12134Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box12134_1_gram152_run0 : Option (Grid 12) := box12134_1_gram152_run0Rows.map Grid.ofRows
private theorem box12134_1_gram152_run0_eq : (box12134_1_gram118_right.bind (run row12134Orientation.signs 1 0x91a4)) = box12134_1_gram152_run0 := by decide +kernel

private theorem box12134_1_gram152_run : box12134_1_gram118_right.bind (run row12134Orientation.signs 1 0x91a4) = box12134_1_gram152_run0 :=
  box12134_1_gram152_run0_eq

private def box12134_1_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram152_run0 0 0 3 9 (157065249771694) false).map Grid.toRows)
private def box12134_1_gram152_left : Option (Grid 12) := box12134_1_gram152_leftRows.map Grid.ofRows
private theorem box12134_1_gram152_left_eq : splitChild? row12134Orientation.signs box12134_1_gram152_run0 0 0 3 9 (157065249771694) false = box12134_1_gram152_left := by decide +kernel

private def box12134_1_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram152_run0 0 0 3 9 (157065249771694) true).map Grid.toRows)
private def box12134_1_gram152_right : Option (Grid 12) := box12134_1_gram152_rightRows.map Grid.ofRows
private theorem box12134_1_gram152_right_eq : splitChild? row12134Orientation.signs box12134_1_gram152_run0 0 0 3 9 (157065249771694) true = box12134_1_gram152_right := by decide +kernel

private def box12134_1_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram152_left.bind (run row12134Orientation.signs 1 0xb398))).map Grid.toRows)
private def box12134_1_gram153_run0 : Option (Grid 12) := box12134_1_gram153_run0Rows.map Grid.ofRows
private theorem box12134_1_gram153_run0_eq : (box12134_1_gram152_left.bind (run row12134Orientation.signs 1 0xb398)) = box12134_1_gram153_run0 := by decide +kernel

private theorem box12134_1_gram153_run : box12134_1_gram152_left.bind (run row12134Orientation.signs 1 0xb398) = box12134_1_gram153_run0 :=
  box12134_1_gram153_run0_eq

private def box12134_1_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram153_run0 0 0 3 10 (-62142239410325) false).map Grid.toRows)
private def box12134_1_gram153_left : Option (Grid 12) := box12134_1_gram153_leftRows.map Grid.ofRows
private theorem box12134_1_gram153_left_eq : splitChild? row12134Orientation.signs box12134_1_gram153_run0 0 0 3 10 (-62142239410325) false = box12134_1_gram153_left := by decide +kernel

private def box12134_1_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram153_run0 0 0 3 10 (-62142239410325) true).map Grid.toRows)
private def box12134_1_gram153_right : Option (Grid 12) := box12134_1_gram153_rightRows.map Grid.ofRows
private theorem box12134_1_gram153_right_eq : splitChild? row12134Orientation.signs box12134_1_gram153_run0 0 0 3 10 (-62142239410325) true = box12134_1_gram153_right := by decide +kernel

private def box12134_1_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram153_left.bind (run row12134Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box12134_1_gram154_run0 : Option (Grid 12) := box12134_1_gram154_run0Rows.map Grid.ofRows
private theorem box12134_1_gram154_run0_eq : (box12134_1_gram153_left.bind (run row12134Orientation.signs 1 0xb3a7)) = box12134_1_gram154_run0 := by decide +kernel

private theorem box12134_1_gram154_run : box12134_1_gram153_left.bind (run row12134Orientation.signs 1 0xb3a7) = box12134_1_gram154_run0 :=
  box12134_1_gram154_run0_eq

private def box12134_1_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram154_run0 0 0 9 10 (157065249771694) false).map Grid.toRows)
private def box12134_1_gram154_left : Option (Grid 12) := box12134_1_gram154_leftRows.map Grid.ofRows
private theorem box12134_1_gram154_left_eq : splitChild? row12134Orientation.signs box12134_1_gram154_run0 0 0 9 10 (157065249771694) false = box12134_1_gram154_left := by decide +kernel

private def box12134_1_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram154_run0 0 0 9 10 (157065249771694) true).map Grid.toRows)
private def box12134_1_gram154_right : Option (Grid 12) := box12134_1_gram154_rightRows.map Grid.ofRows
private theorem box12134_1_gram154_right_eq : splitChild? row12134Orientation.signs box12134_1_gram154_run0 0 0 9 10 (157065249771694) true = box12134_1_gram154_right := by decide +kernel

private def box12134_1_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram154_left.bind (run row12134Orientation.signs 2 0x43bab4a9))).map Grid.toRows)
private def box12134_1_gram155_run0 : Option (Grid 12) := box12134_1_gram155_run0Rows.map Grid.ofRows
private theorem box12134_1_gram155_run0_eq : (box12134_1_gram154_left.bind (run row12134Orientation.signs 2 0x43bab4a9)) = box12134_1_gram155_run0 := by decide +kernel

private theorem box12134_1_gram155_run : box12134_1_gram154_left.bind (run row12134Orientation.signs 2 0x43bab4a9) = box12134_1_gram155_run0 :=
  box12134_1_gram155_run0_eq

private def box12134_1_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram155_run0 0 0 3 9 (133334497181351) false).map Grid.toRows)
private def box12134_1_gram155_left : Option (Grid 12) := box12134_1_gram155_leftRows.map Grid.ofRows
private theorem box12134_1_gram155_left_eq : splitChild? row12134Orientation.signs box12134_1_gram155_run0 0 0 3 9 (133334497181351) false = box12134_1_gram155_left := by decide +kernel

private def box12134_1_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram155_run0 0 0 3 9 (133334497181351) true).map Grid.toRows)
private def box12134_1_gram155_right : Option (Grid 12) := box12134_1_gram155_rightRows.map Grid.ofRows
private theorem box12134_1_gram155_right_eq : splitChild? row12134Orientation.signs box12134_1_gram155_run0 0 0 3 9 (133334497181351) true = box12134_1_gram155_right := by decide +kernel

private def box12134_1_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram155_left.bind (run row12134Orientation.signs 2 0xb3988193))).map Grid.toRows)
private def box12134_1_gram156_run0 : Option (Grid 12) := box12134_1_gram156_run0Rows.map Grid.ofRows
private theorem box12134_1_gram156_run0_eq : (box12134_1_gram155_left.bind (run row12134Orientation.signs 2 0xb3988193)) = box12134_1_gram156_run0 := by decide +kernel

private theorem box12134_1_gram156_run : box12134_1_gram155_left.bind (run row12134Orientation.signs 2 0xb3988193) = box12134_1_gram156_run0 :=
  box12134_1_gram156_run0_eq

private def box12134_1_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram156_run0 0 0 3 10 (-85872992000668) false).map Grid.toRows)
private def box12134_1_gram156_left : Option (Grid 12) := box12134_1_gram156_leftRows.map Grid.ofRows
private theorem box12134_1_gram156_left_eq : splitChild? row12134Orientation.signs box12134_1_gram156_run0 0 0 3 10 (-85872992000668) false = box12134_1_gram156_left := by decide +kernel

private def box12134_1_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram156_run0 0 0 3 10 (-85872992000668) true).map Grid.toRows)
private def box12134_1_gram156_right : Option (Grid 12) := box12134_1_gram156_rightRows.map Grid.ofRows
private theorem box12134_1_gram156_right_eq : splitChild? row12134Orientation.signs box12134_1_gram156_run0 0 0 3 10 (-85872992000668) true = box12134_1_gram156_right := by decide +kernel

private def box12134_1_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram156_left.bind (run row12134Orientation.signs 11 0x3198819491848174849391838173847143ba87a3a893))).map Grid.toRows)
private def box12134_1_gram157_run0 : Option (Grid 12) := box12134_1_gram157_run0Rows.map Grid.ofRows
private theorem box12134_1_gram157_run0_eq : (box12134_1_gram156_left.bind (run row12134Orientation.signs 11 0x3198819491848174849391838173847143ba87a3a893)) = box12134_1_gram157_run0 := by decide +kernel

private theorem box12134_1_gram157_run : box12134_1_gram156_left.bind (run row12134Orientation.signs 11 0x3198819491848174849391838173847143ba87a3a893) = box12134_1_gram157_run0 :=
  box12134_1_gram157_run0_eq

def box12134_1_gram157 : Tree 12 := .close 11 0x3198819491848174849391838173847143ba87a3a893
private theorem box12134_1_gram157_checked : box12134_1_gram157.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram156_left = true :=
  Tree.checkToFrom_close_eq box12134_1_gram157_run (by decide +kernel)

private def box12134_1_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram156_right.bind (run row12134Orientation.signs 12 0xa041a03140314398a19491838173a0737081847187a3a893))).map Grid.toRows)
private def box12134_1_gram158_run0 : Option (Grid 12) := box12134_1_gram158_run0Rows.map Grid.ofRows
private theorem box12134_1_gram158_run0_eq : (box12134_1_gram156_right.bind (run row12134Orientation.signs 12 0xa041a03140314398a19491838173a0737081847187a3a893)) = box12134_1_gram158_run0 := by decide +kernel

private theorem box12134_1_gram158_run : box12134_1_gram156_right.bind (run row12134Orientation.signs 12 0xa041a03140314398a19491838173a0737081847187a3a893) = box12134_1_gram158_run0 :=
  box12134_1_gram158_run0_eq

def box12134_1_gram158 : Tree 12 := .close 12 0xa041a03140314398a19491838173a0737081847187a3a893
private theorem box12134_1_gram158_checked : box12134_1_gram158.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram156_right = true :=
  Tree.checkToFrom_close_eq box12134_1_gram158_run (by decide +kernel)

def box12134_1_gram156 : Tree 12 := .split 2 0xb3988193 3 10 (-85872992000668) box12134_1_gram157 box12134_1_gram158
private theorem box12134_1_gram156_checked : box12134_1_gram156.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram155_left = true :=
  Tree.checkToFrom_split_eq box12134_1_gram156_run box12134_1_gram156_left_eq box12134_1_gram156_right_eq box12134_1_gram157_checked box12134_1_gram158_checked

private def box12134_1_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram155_right.bind (run row12134Orientation.signs 20 0xa94393a0a3904390a930431090a4a0944031439890a3a093a07370818471903187a3a89381939183))).map Grid.toRows)
private def box12134_1_gram159_run0 : Option (Grid 12) := box12134_1_gram159_run0Rows.map Grid.ofRows
private theorem box12134_1_gram159_run0_eq : (box12134_1_gram155_right.bind (run row12134Orientation.signs 20 0xa94393a0a3904390a930431090a4a0944031439890a3a093a07370818471903187a3a89381939183)) = box12134_1_gram159_run0 := by decide +kernel

private theorem box12134_1_gram159_run : box12134_1_gram155_right.bind (run row12134Orientation.signs 20 0xa94393a0a3904390a930431090a4a0944031439890a3a093a07370818471903187a3a89381939183) = box12134_1_gram159_run0 :=
  box12134_1_gram159_run0_eq

def box12134_1_gram159 : Tree 12 := .close 20 0xa94393a0a3904390a930431090a4a0944031439890a3a093a07370818471903187a3a89381939183
private theorem box12134_1_gram159_checked : box12134_1_gram159.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram155_right = true :=
  Tree.checkToFrom_close_eq box12134_1_gram159_run (by decide +kernel)

def box12134_1_gram155 : Tree 12 := .split 2 0x43bab4a9 3 9 (133334497181351) box12134_1_gram156 box12134_1_gram159
private theorem box12134_1_gram155_checked : box12134_1_gram155.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram154_left = true :=
  Tree.checkToFrom_split_eq box12134_1_gram155_run box12134_1_gram155_left_eq box12134_1_gram155_right_eq box12134_1_gram156_checked box12134_1_gram159_checked

private def box12134_1_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram154_right.bind (run row12134Orientation.signs 18 0x817387a1a871a895a194917487a3819391838173973195baa8b997a491a4a19487a3a893))).map Grid.toRows)
private def box12134_1_gram160_run0 : Option (Grid 12) := box12134_1_gram160_run0Rows.map Grid.ofRows
private theorem box12134_1_gram160_run0_eq : (box12134_1_gram154_right.bind (run row12134Orientation.signs 18 0x817387a1a871a895a194917487a3819391838173973195baa8b997a491a4a19487a3a893)) = box12134_1_gram160_run0 := by decide +kernel

private theorem box12134_1_gram160_run : box12134_1_gram154_right.bind (run row12134Orientation.signs 18 0x817387a1a871a895a194917487a3819391838173973195baa8b997a491a4a19487a3a893) = box12134_1_gram160_run0 :=
  box12134_1_gram160_run0_eq

def box12134_1_gram160 : Tree 12 := .close 18 0x817387a1a871a895a194917487a3819391838173973195baa8b997a491a4a19487a3a893
private theorem box12134_1_gram160_checked : box12134_1_gram160.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram154_right = true :=
  Tree.checkToFrom_close_eq box12134_1_gram160_run (by decide +kernel)

def box12134_1_gram154 : Tree 12 := .split 1 0xb3a7 9 10 (157065249771694) box12134_1_gram155 box12134_1_gram160
private theorem box12134_1_gram154_checked : box12134_1_gram154.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram153_left = true :=
  Tree.checkToFrom_split_eq box12134_1_gram154_run box12134_1_gram154_left_eq box12134_1_gram154_right_eq box12134_1_gram155_checked box12134_1_gram160_checked

private def box12134_1_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram153_right.bind (run row12134Orientation.signs 2 0x87a3a073))).map Grid.toRows)
private def box12134_1_gram161_run0 : Option (Grid 12) := box12134_1_gram161_run0Rows.map Grid.ofRows
private theorem box12134_1_gram161_run0_eq : (box12134_1_gram153_right.bind (run row12134Orientation.signs 2 0x87a3a073)) = box12134_1_gram161_run0 := by decide +kernel

private theorem box12134_1_gram161_run : box12134_1_gram153_right.bind (run row12134Orientation.signs 2 0x87a3a073) = box12134_1_gram161_run0 :=
  box12134_1_gram161_run0_eq

private def box12134_1_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram161_run0 0 0 9 10 (157065249771694) false).map Grid.toRows)
private def box12134_1_gram161_left : Option (Grid 12) := box12134_1_gram161_leftRows.map Grid.ofRows
private theorem box12134_1_gram161_left_eq : splitChild? row12134Orientation.signs box12134_1_gram161_run0 0 0 9 10 (157065249771694) false = box12134_1_gram161_left := by decide +kernel

private def box12134_1_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram161_run0 0 0 9 10 (157065249771694) true).map Grid.toRows)
private def box12134_1_gram161_right : Option (Grid 12) := box12134_1_gram161_rightRows.map Grid.ofRows
private theorem box12134_1_gram161_right_eq : splitChild? row12134Orientation.signs box12134_1_gram161_run0 0 0 9 10 (157065249771694) true = box12134_1_gram161_right := by decide +kernel

private theorem box12134_1_gram162_run : box12134_1_gram161_left.bind (run row12134Orientation.signs 0 0x0) = box12134_1_gram161_left :=
  run_from_zero row12134Orientation.signs 0 box12134_1_gram161_left

private def box12134_1_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram161_left 0 0 3 9 (133334497181351) false).map Grid.toRows)
private def box12134_1_gram162_left : Option (Grid 12) := box12134_1_gram162_leftRows.map Grid.ofRows
private theorem box12134_1_gram162_left_eq : splitChild? row12134Orientation.signs box12134_1_gram161_left 0 0 3 9 (133334497181351) false = box12134_1_gram162_left := by decide +kernel

private def box12134_1_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram161_left 0 0 3 9 (133334497181351) true).map Grid.toRows)
private def box12134_1_gram162_right : Option (Grid 12) := box12134_1_gram162_rightRows.map Grid.ofRows
private theorem box12134_1_gram162_right_eq : splitChild? row12134Orientation.signs box12134_1_gram161_left 0 0 3 9 (133334497181351) true = box12134_1_gram162_right := by decide +kernel

private def box12134_1_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram162_left.bind (run row12134Orientation.signs 14 0xa093a073a9439043704390414310a3947084849340314310403143a9))).map Grid.toRows)
private def box12134_1_gram163_run0 : Option (Grid 12) := box12134_1_gram163_run0Rows.map Grid.ofRows
private theorem box12134_1_gram163_run0_eq : (box12134_1_gram162_left.bind (run row12134Orientation.signs 14 0xa093a073a9439043704390414310a3947084849340314310403143a9)) = box12134_1_gram163_run0 := by decide +kernel

private theorem box12134_1_gram163_run : box12134_1_gram162_left.bind (run row12134Orientation.signs 14 0xa093a073a9439043704390414310a3947084849340314310403143a9) = box12134_1_gram163_run0 :=
  box12134_1_gram163_run0_eq

def box12134_1_gram163 : Tree 12 := .close 14 0xa093a073a9439043704390414310a3947084849340314310403143a9
private theorem box12134_1_gram163_checked : box12134_1_gram163.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram162_left = true :=
  Tree.checkToFrom_close_eq box12134_1_gram163_run (by decide +kernel)

private def box12134_1_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram162_right.bind (run row12134Orientation.signs 2 0x81939783))).map Grid.toRows)
private def box12134_1_gram164_run0 : Option (Grid 12) := box12134_1_gram164_run0Rows.map Grid.ofRows
private theorem box12134_1_gram164_run0_eq : (box12134_1_gram162_right.bind (run row12134Orientation.signs 2 0x81939783)) = box12134_1_gram164_run0 := by decide +kernel

private theorem box12134_1_gram164_run : box12134_1_gram162_right.bind (run row12134Orientation.signs 2 0x81939783) = box12134_1_gram164_run0 :=
  box12134_1_gram164_run0_eq

private def box12134_1_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram164_run0 0 0 3 10 (-38411486819983) false).map Grid.toRows)
private def box12134_1_gram164_left : Option (Grid 12) := box12134_1_gram164_leftRows.map Grid.ofRows
private theorem box12134_1_gram164_left_eq : splitChild? row12134Orientation.signs box12134_1_gram164_run0 0 0 3 10 (-38411486819983) false = box12134_1_gram164_left := by decide +kernel

private def box12134_1_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram164_run0 0 0 3 10 (-38411486819983) true).map Grid.toRows)
private def box12134_1_gram164_right : Option (Grid 12) := box12134_1_gram164_rightRows.map Grid.ofRows
private theorem box12134_1_gram164_right_eq : splitChild? row12134Orientation.signs box12134_1_gram164_run0 0 0 3 10 (-38411486819983) true = box12134_1_gram164_right := by decide +kernel

private def box12134_1_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram164_left.bind (run row12134Orientation.signs 17 0xa09490a3a07370814031431090a481934031439891749783a0737081847187a3a893))).map Grid.toRows)
private def box12134_1_gram165_run0 : Option (Grid 12) := box12134_1_gram165_run0Rows.map Grid.ofRows
private theorem box12134_1_gram165_run0_eq : (box12134_1_gram164_left.bind (run row12134Orientation.signs 17 0xa09490a3a07370814031431090a481934031439891749783a0737081847187a3a893)) = box12134_1_gram165_run0 := by decide +kernel

private theorem box12134_1_gram165_run : box12134_1_gram164_left.bind (run row12134Orientation.signs 17 0xa09490a3a07370814031431090a481934031439891749783a0737081847187a3a893) = box12134_1_gram165_run0 :=
  box12134_1_gram165_run0_eq

def box12134_1_gram165 : Tree 12 := .close 17 0xa09490a3a07370814031431090a481934031439891749783a0737081847187a3a893
private theorem box12134_1_gram165_checked : box12134_1_gram165.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram164_left = true :=
  Tree.checkToFrom_close_eq box12134_1_gram165_run (by decide +kernel)

private def box12134_1_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram164_right.bind (run row12134Orientation.signs 19 0xa04340314310a094a093904190314031431043a9917497834391403143a7917497a387a3a073))).map Grid.toRows)
private def box12134_1_gram166_run0 : Option (Grid 12) := box12134_1_gram166_run0Rows.map Grid.ofRows
private theorem box12134_1_gram166_run0_eq : (box12134_1_gram164_right.bind (run row12134Orientation.signs 19 0xa04340314310a094a093904190314031431043a9917497834391403143a7917497a387a3a073)) = box12134_1_gram166_run0 := by decide +kernel

private theorem box12134_1_gram166_run : box12134_1_gram164_right.bind (run row12134Orientation.signs 19 0xa04340314310a094a093904190314031431043a9917497834391403143a7917497a387a3a073) = box12134_1_gram166_run0 :=
  box12134_1_gram166_run0_eq

def box12134_1_gram166 : Tree 12 := .close 19 0xa04340314310a094a093904190314031431043a9917497834391403143a7917497a387a3a073
private theorem box12134_1_gram166_checked : box12134_1_gram166.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram164_right = true :=
  Tree.checkToFrom_close_eq box12134_1_gram166_run (by decide +kernel)

def box12134_1_gram164 : Tree 12 := .split 2 0x81939783 3 10 (-38411486819983) box12134_1_gram165 box12134_1_gram166
private theorem box12134_1_gram164_checked : box12134_1_gram164.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram162_right = true :=
  Tree.checkToFrom_split_eq box12134_1_gram164_run box12134_1_gram164_left_eq box12134_1_gram164_right_eq box12134_1_gram165_checked box12134_1_gram166_checked

def box12134_1_gram162 : Tree 12 := .split 0 0x0 3 9 (133334497181351) box12134_1_gram163 box12134_1_gram164
private theorem box12134_1_gram162_checked : box12134_1_gram162.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram161_left = true :=
  Tree.checkToFrom_split_eq box12134_1_gram162_run box12134_1_gram162_left_eq box12134_1_gram162_right_eq box12134_1_gram163_checked box12134_1_gram164_checked

private def box12134_1_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram161_right.bind (run row12134Orientation.signs 16 0x40314310403143104031439191749731a8959174973195bab4a997a491a4a194))).map Grid.toRows)
private def box12134_1_gram167_run0 : Option (Grid 12) := box12134_1_gram167_run0Rows.map Grid.ofRows
private theorem box12134_1_gram167_run0_eq : (box12134_1_gram161_right.bind (run row12134Orientation.signs 16 0x40314310403143104031439191749731a8959174973195bab4a997a491a4a194)) = box12134_1_gram167_run0 := by decide +kernel

private theorem box12134_1_gram167_run : box12134_1_gram161_right.bind (run row12134Orientation.signs 16 0x40314310403143104031439191749731a8959174973195bab4a997a491a4a194) = box12134_1_gram167_run0 :=
  box12134_1_gram167_run0_eq

private def box12134_1_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram167_run0 0 0 3 9 (133334497181351) false).map Grid.toRows)
private def box12134_1_gram167_left : Option (Grid 12) := box12134_1_gram167_leftRows.map Grid.ofRows
private theorem box12134_1_gram167_left_eq : splitChild? row12134Orientation.signs box12134_1_gram167_run0 0 0 3 9 (133334497181351) false = box12134_1_gram167_left := by decide +kernel

private def box12134_1_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram167_run0 0 0 3 9 (133334497181351) true).map Grid.toRows)
private def box12134_1_gram167_right : Option (Grid 12) := box12134_1_gram167_rightRows.map Grid.ofRows
private theorem box12134_1_gram167_right_eq : splitChild? row12134Orientation.signs box12134_1_gram167_run0 0 0 3 9 (133334497181351) true = box12134_1_gram167_right := by decide +kernel

private def box12134_1_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram167_left.bind (run row12134Orientation.signs 32 0xa94090baa0b9b0a9b09590a4a094b084849390434391a081903140314310917497834391874140314310917484939783439197318731403143105098b0a49174819397834391a081408197318731a1949174a89384938193a093978390314310))).map Grid.toRows)
private def box12134_1_gram168_run0 : Option (Grid 12) := box12134_1_gram168_run0Rows.map Grid.ofRows
private theorem box12134_1_gram168_run0_eq : (box12134_1_gram167_left.bind (run row12134Orientation.signs 32 0xa94090baa0b9b0a9b09590a4a094b084849390434391a081903140314310917497834391874140314310917484939783439197318731403143105098b0a49174819397834391a081408197318731a1949174a89384938193a093978390314310)) = box12134_1_gram168_run0 := by decide +kernel

private def box12134_1_gram168_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram168_run0.bind (run row12134Orientation.signs 16 0xa94090baa0b9b0a9b09590a4a094b084849390434391a0819031403143109174))).map Grid.toRows)
private def box12134_1_gram168_run32 : Option (Grid 12) := box12134_1_gram168_run32Rows.map Grid.ofRows
private theorem box12134_1_gram168_run32_eq : (box12134_1_gram168_run0.bind (run row12134Orientation.signs 16 0xa94090baa0b9b0a9b09590a4a094b084849390434391a0819031403143109174)) = box12134_1_gram168_run32 := by decide +kernel

private theorem box12134_1_gram168_run : box12134_1_gram167_left.bind (run row12134Orientation.signs 48 0xa94090baa0b9b0a9b09590a4a094b084849390434391a081903140314310917497834391874140314310917484939783439197318731403143105098b0a49174819397834391a081408197318731a1949174a89384938193a093978390314310) = box12134_1_gram168_run32 :=
  run_from_eq row12134Orientation.signs 32 16 0xa94090baa0b9b0a9b09590a4a094b084849390434391a081903140314310917497834391874140314310917484939783439197318731403143105098b0a49174819397834391a081408197318731a1949174a89384938193a093978390314310 box12134_1_gram168_run0_eq (box12134_1_gram168_run32_eq)

def box12134_1_gram168 : Tree 12 := .close 48 0xa94090baa0b9b0a9b09590a4a094b084849390434391a081903140314310917497834391874140314310917484939783439197318731403143105098b0a49174819397834391a081408197318731a1949174a89384938193a093978390314310
private theorem box12134_1_gram168_checked : box12134_1_gram168.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram167_left = true :=
  Tree.checkToFrom_close_eq box12134_1_gram168_run (by decide +kernel)

private def box12134_1_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram167_right.bind (run row12134Orientation.signs 32 0xa04343a1a341a0314031a130a3204310a194a094a073914343917081904190314031a3204310a210439891748193978387a1a081408184718741a194917484938193a09397839183439190314310))).map Grid.toRows)
private def box12134_1_gram169_run0 : Option (Grid 12) := box12134_1_gram169_run0Rows.map Grid.ofRows
private theorem box12134_1_gram169_run0_eq : (box12134_1_gram167_right.bind (run row12134Orientation.signs 32 0xa04343a1a341a0314031a130a3204310a194a094a073914343917081904190314031a3204310a210439891748193978387a1a081408184718741a194917484938193a09397839183439190314310)) = box12134_1_gram169_run0 := by decide +kernel

private def box12134_1_gram169_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram169_run0.bind (run row12134Orientation.signs 7 0xa04343a1a341a0314031a130a320))).map Grid.toRows)
private def box12134_1_gram169_run32 : Option (Grid 12) := box12134_1_gram169_run32Rows.map Grid.ofRows
private theorem box12134_1_gram169_run32_eq : (box12134_1_gram169_run0.bind (run row12134Orientation.signs 7 0xa04343a1a341a0314031a130a320)) = box12134_1_gram169_run32 := by decide +kernel

private theorem box12134_1_gram169_run : box12134_1_gram167_right.bind (run row12134Orientation.signs 39 0xa04343a1a341a0314031a130a3204310a194a094a073914343917081904190314031a3204310a210439891748193978387a1a081408184718741a194917484938193a09397839183439190314310) = box12134_1_gram169_run32 :=
  run_from_eq row12134Orientation.signs 32 7 0xa04343a1a341a0314031a130a3204310a194a094a073914343917081904190314031a3204310a210439891748193978387a1a081408184718741a194917484938193a09397839183439190314310 box12134_1_gram169_run0_eq (box12134_1_gram169_run32_eq)

def box12134_1_gram169 : Tree 12 := .close 39 0xa04343a1a341a0314031a130a3204310a194a094a073914343917081904190314031a3204310a210439891748193978387a1a081408184718741a194917484938193a09397839183439190314310
private theorem box12134_1_gram169_checked : box12134_1_gram169.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram167_right = true :=
  Tree.checkToFrom_close_eq box12134_1_gram169_run (by decide +kernel)

def box12134_1_gram167 : Tree 12 := .split 16 0x40314310403143104031439191749731a8959174973195bab4a997a491a4a194 3 9 (133334497181351) box12134_1_gram168 box12134_1_gram169
private theorem box12134_1_gram167_checked : box12134_1_gram167.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram161_right = true :=
  Tree.checkToFrom_split_eq box12134_1_gram167_run box12134_1_gram167_left_eq box12134_1_gram167_right_eq box12134_1_gram168_checked box12134_1_gram169_checked

def box12134_1_gram161 : Tree 12 := .split 2 0x87a3a073 9 10 (157065249771694) box12134_1_gram162 box12134_1_gram167
private theorem box12134_1_gram161_checked : box12134_1_gram161.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram153_right = true :=
  Tree.checkToFrom_split_eq box12134_1_gram161_run box12134_1_gram161_left_eq box12134_1_gram161_right_eq box12134_1_gram162_checked box12134_1_gram167_checked

def box12134_1_gram153 : Tree 12 := .split 1 0xb398 3 10 (-62142239410325) box12134_1_gram154 box12134_1_gram161
private theorem box12134_1_gram153_checked : box12134_1_gram153.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram152_left = true :=
  Tree.checkToFrom_split_eq box12134_1_gram153_run box12134_1_gram153_left_eq box12134_1_gram153_right_eq box12134_1_gram154_checked box12134_1_gram161_checked

private def box12134_1_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram152_right.bind (run row12134Orientation.signs 2 0x81939183))).map Grid.toRows)
private def box12134_1_gram170_run0 : Option (Grid 12) := box12134_1_gram170_run0Rows.map Grid.ofRows
private theorem box12134_1_gram170_run0_eq : (box12134_1_gram152_right.bind (run row12134Orientation.signs 2 0x81939183)) = box12134_1_gram170_run0 := by decide +kernel

private theorem box12134_1_gram170_run : box12134_1_gram152_right.bind (run row12134Orientation.signs 2 0x81939183) = box12134_1_gram170_run0 :=
  box12134_1_gram170_run0_eq

private def box12134_1_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram170_run0 0 0 3 10 (-62142239410325) false).map Grid.toRows)
private def box12134_1_gram170_left : Option (Grid 12) := box12134_1_gram170_leftRows.map Grid.ofRows
private theorem box12134_1_gram170_left_eq : splitChild? row12134Orientation.signs box12134_1_gram170_run0 0 0 3 10 (-62142239410325) false = box12134_1_gram170_left := by decide +kernel

private def box12134_1_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram170_run0 0 0 3 10 (-62142239410325) true).map Grid.toRows)
private def box12134_1_gram170_right : Option (Grid 12) := box12134_1_gram170_rightRows.map Grid.ofRows
private theorem box12134_1_gram170_right_eq : splitChild? row12134Orientation.signs box12134_1_gram170_run0 0 0 3 10 (-62142239410325) true = box12134_1_gram170_right := by decide +kernel

private def box12134_1_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram170_left.bind (run row12134Orientation.signs 2 0xa0737081))).map Grid.toRows)
private def box12134_1_gram171_run0 : Option (Grid 12) := box12134_1_gram171_run0Rows.map Grid.ofRows
private theorem box12134_1_gram171_run0_eq : (box12134_1_gram170_left.bind (run row12134Orientation.signs 2 0xa0737081)) = box12134_1_gram171_run0 := by decide +kernel

private theorem box12134_1_gram171_run : box12134_1_gram170_left.bind (run row12134Orientation.signs 2 0xa0737081) = box12134_1_gram171_run0 :=
  box12134_1_gram171_run0_eq

private def box12134_1_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram171_run0 0 0 9 10 (154300677149803) false).map Grid.toRows)
private def box12134_1_gram171_left : Option (Grid 12) := box12134_1_gram171_leftRows.map Grid.ofRows
private theorem box12134_1_gram171_left_eq : splitChild? row12134Orientation.signs box12134_1_gram171_run0 0 0 9 10 (154300677149803) false = box12134_1_gram171_left := by decide +kernel

private def box12134_1_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram171_run0 0 0 9 10 (154300677149803) true).map Grid.toRows)
private def box12134_1_gram171_right : Option (Grid 12) := box12134_1_gram171_rightRows.map Grid.ofRows
private theorem box12134_1_gram171_right_eq : splitChild? row12134Orientation.signs box12134_1_gram171_run0 0 0 9 10 (154300677149803) true = box12134_1_gram171_right := by decide +kernel

private theorem box12134_1_gram172_run : box12134_1_gram171_left.bind (run row12134Orientation.signs 0 0x0) = box12134_1_gram171_left :=
  run_from_zero row12134Orientation.signs 0 box12134_1_gram171_left

private def box12134_1_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram171_left 0 0 3 9 (180796002362036) false).map Grid.toRows)
private def box12134_1_gram172_left : Option (Grid 12) := box12134_1_gram172_leftRows.map Grid.ofRows
private theorem box12134_1_gram172_left_eq : splitChild? row12134Orientation.signs box12134_1_gram171_left 0 0 3 9 (180796002362036) false = box12134_1_gram172_left := by decide +kernel

private def box12134_1_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram171_left 0 0 3 9 (180796002362036) true).map Grid.toRows)
private def box12134_1_gram172_right : Option (Grid 12) := box12134_1_gram172_rightRows.map Grid.ofRows
private theorem box12134_1_gram172_right_eq : splitChild? row12134Orientation.signs box12134_1_gram171_left 0 0 3 9 (180796002362036) true = box12134_1_gram172_right := by decide +kernel

private def box12134_1_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram172_left.bind (run row12134Orientation.signs 6 0x30414398847187a3a8938193))).map Grid.toRows)
private def box12134_1_gram173_run0 : Option (Grid 12) := box12134_1_gram173_run0Rows.map Grid.ofRows
private theorem box12134_1_gram173_run0_eq : (box12134_1_gram172_left.bind (run row12134Orientation.signs 6 0x30414398847187a3a8938193)) = box12134_1_gram173_run0 := by decide +kernel

private theorem box12134_1_gram173_run : box12134_1_gram172_left.bind (run row12134Orientation.signs 6 0x30414398847187a3a8938193) = box12134_1_gram173_run0 :=
  box12134_1_gram173_run0_eq

def box12134_1_gram173 : Tree 12 := .close 6 0x30414398847187a3a8938193
private theorem box12134_1_gram173_checked : box12134_1_gram173.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram172_left = true :=
  Tree.checkToFrom_close_eq box12134_1_gram173_run (by decide +kernel)

private def box12134_1_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram172_right.bind (run row12134Orientation.signs 11 0x87a1a8718731a810a19487a3a8938193a09391839031))).map Grid.toRows)
private def box12134_1_gram174_run0 : Option (Grid 12) := box12134_1_gram174_run0Rows.map Grid.ofRows
private theorem box12134_1_gram174_run0_eq : (box12134_1_gram172_right.bind (run row12134Orientation.signs 11 0x87a1a8718731a810a19487a3a8938193a09391839031)) = box12134_1_gram174_run0 := by decide +kernel

private theorem box12134_1_gram174_run : box12134_1_gram172_right.bind (run row12134Orientation.signs 11 0x87a1a8718731a810a19487a3a8938193a09391839031) = box12134_1_gram174_run0 :=
  box12134_1_gram174_run0_eq

def box12134_1_gram174 : Tree 12 := .close 11 0x87a1a8718731a810a19487a3a8938193a09391839031
private theorem box12134_1_gram174_checked : box12134_1_gram174.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram172_right = true :=
  Tree.checkToFrom_close_eq box12134_1_gram174_run (by decide +kernel)

def box12134_1_gram172 : Tree 12 := .split 0 0x0 3 9 (180796002362036) box12134_1_gram173 box12134_1_gram174
private theorem box12134_1_gram172_checked : box12134_1_gram172.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram171_left = true :=
  Tree.checkToFrom_split_eq box12134_1_gram172_run box12134_1_gram172_left_eq box12134_1_gram172_right_eq box12134_1_gram173_checked box12134_1_gram174_checked

private def box12134_1_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram171_right.bind (run row12134Orientation.signs 10 0xa983a87387a1879197419731a8b997a491a4a194))).map Grid.toRows)
private def box12134_1_gram175_run0 : Option (Grid 12) := box12134_1_gram175_run0Rows.map Grid.ofRows
private theorem box12134_1_gram175_run0_eq : (box12134_1_gram171_right.bind (run row12134Orientation.signs 10 0xa983a87387a1879197419731a8b997a491a4a194)) = box12134_1_gram175_run0 := by decide +kernel

private theorem box12134_1_gram175_run : box12134_1_gram171_right.bind (run row12134Orientation.signs 10 0xa983a87387a1879197419731a8b997a491a4a194) = box12134_1_gram175_run0 :=
  box12134_1_gram175_run0_eq

def box12134_1_gram175 : Tree 12 := .close 10 0xa983a87387a1879197419731a8b997a491a4a194
private theorem box12134_1_gram175_checked : box12134_1_gram175.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram171_right = true :=
  Tree.checkToFrom_close_eq box12134_1_gram175_run (by decide +kernel)

def box12134_1_gram171 : Tree 12 := .split 2 0xa0737081 9 10 (154300677149803) box12134_1_gram172 box12134_1_gram175
private theorem box12134_1_gram171_checked : box12134_1_gram171.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram170_left = true :=
  Tree.checkToFrom_split_eq box12134_1_gram171_run box12134_1_gram171_left_eq box12134_1_gram171_right_eq box12134_1_gram172_checked box12134_1_gram175_checked

private def box12134_1_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram170_right.bind (run row12134Orientation.signs 2 0x87a3a073))).map Grid.toRows)
private def box12134_1_gram176_run0 : Option (Grid 12) := box12134_1_gram176_run0Rows.map Grid.ofRows
private theorem box12134_1_gram176_run0_eq : (box12134_1_gram170_right.bind (run row12134Orientation.signs 2 0x87a3a073)) = box12134_1_gram176_run0 := by decide +kernel

private theorem box12134_1_gram176_run : box12134_1_gram170_right.bind (run row12134Orientation.signs 2 0x87a3a073) = box12134_1_gram176_run0 :=
  box12134_1_gram176_run0_eq

private def box12134_1_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram176_run0 0 0 9 10 (157065249771694) false).map Grid.toRows)
private def box12134_1_gram176_left : Option (Grid 12) := box12134_1_gram176_leftRows.map Grid.ofRows
private theorem box12134_1_gram176_left_eq : splitChild? row12134Orientation.signs box12134_1_gram176_run0 0 0 9 10 (157065249771694) false = box12134_1_gram176_left := by decide +kernel

private def box12134_1_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram176_run0 0 0 9 10 (157065249771694) true).map Grid.toRows)
private def box12134_1_gram176_right : Option (Grid 12) := box12134_1_gram176_rightRows.map Grid.ofRows
private theorem box12134_1_gram176_right_eq : splitChild? row12134Orientation.signs box12134_1_gram176_run0 0 0 9 10 (157065249771694) true = box12134_1_gram176_right := by decide +kernel

private theorem box12134_1_gram177_run : box12134_1_gram176_left.bind (run row12134Orientation.signs 0 0x0) = box12134_1_gram176_left :=
  run_from_zero row12134Orientation.signs 0 box12134_1_gram176_left

private def box12134_1_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram176_left 0 0 3 9 (180796002362036) false).map Grid.toRows)
private def box12134_1_gram177_left : Option (Grid 12) := box12134_1_gram177_leftRows.map Grid.ofRows
private theorem box12134_1_gram177_left_eq : splitChild? row12134Orientation.signs box12134_1_gram176_left 0 0 3 9 (180796002362036) false = box12134_1_gram177_left := by decide +kernel

private def box12134_1_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram176_left 0 0 3 9 (180796002362036) true).map Grid.toRows)
private def box12134_1_gram177_right : Option (Grid 12) := box12134_1_gram177_rightRows.map Grid.ofRows
private theorem box12134_1_gram177_right_eq : splitChild? row12134Orientation.signs box12134_1_gram176_left 0 0 3 9 (180796002362036) true = box12134_1_gram177_right := by decide +kernel

private def box12134_1_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram177_left.bind (run row12134Orientation.signs 8 0x30414391917497838791974191749783))).map Grid.toRows)
private def box12134_1_gram178_run0 : Option (Grid 12) := box12134_1_gram178_run0Rows.map Grid.ofRows
private theorem box12134_1_gram178_run0_eq : (box12134_1_gram177_left.bind (run row12134Orientation.signs 8 0x30414391917497838791974191749783)) = box12134_1_gram178_run0 := by decide +kernel

private theorem box12134_1_gram178_run : box12134_1_gram177_left.bind (run row12134Orientation.signs 8 0x30414391917497838791974191749783) = box12134_1_gram178_run0 :=
  box12134_1_gram178_run0_eq

def box12134_1_gram178 : Tree 12 := .close 8 0x30414391917497838791974191749783
private theorem box12134_1_gram178_checked : box12134_1_gram178.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram177_left = true :=
  Tree.checkToFrom_close_eq box12134_1_gram178_run (by decide +kernel)

private def box12134_1_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram177_right.bind (run row12134Orientation.signs 7 0x30a1a031a04140314398a1949183))).map Grid.toRows)
private def box12134_1_gram179_run0 : Option (Grid 12) := box12134_1_gram179_run0Rows.map Grid.ofRows
private theorem box12134_1_gram179_run0_eq : (box12134_1_gram177_right.bind (run row12134Orientation.signs 7 0x30a1a031a04140314398a1949183)) = box12134_1_gram179_run0 := by decide +kernel

private theorem box12134_1_gram179_run : box12134_1_gram177_right.bind (run row12134Orientation.signs 7 0x30a1a031a04140314398a1949183) = box12134_1_gram179_run0 :=
  box12134_1_gram179_run0_eq

def box12134_1_gram179 : Tree 12 := .close 7 0x30a1a031a04140314398a1949183
private theorem box12134_1_gram179_checked : box12134_1_gram179.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram177_right = true :=
  Tree.checkToFrom_close_eq box12134_1_gram179_run (by decide +kernel)

def box12134_1_gram177 : Tree 12 := .split 0 0x0 3 9 (180796002362036) box12134_1_gram178 box12134_1_gram179
private theorem box12134_1_gram177_checked : box12134_1_gram177.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram176_left = true :=
  Tree.checkToFrom_split_eq box12134_1_gram177_run box12134_1_gram177_left_eq box12134_1_gram177_right_eq box12134_1_gram178_checked box12134_1_gram179_checked

private def box12134_1_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram176_right.bind (run row12134Orientation.signs 32 0xa0b9b0a9b07690a5b0956095a085b76570a350a39083b0a180a1a0819081a871a041403196ba75a9b1a9a697b194a194917481a387a18791439197419731903195baa8b9b4a953a997a491a4a194))).map Grid.toRows)
private def box12134_1_gram180_run0 : Option (Grid 12) := box12134_1_gram180_run0Rows.map Grid.ofRows
private theorem box12134_1_gram180_run0_eq : (box12134_1_gram176_right.bind (run row12134Orientation.signs 32 0xa0b9b0a9b07690a5b0956095a085b76570a350a39083b0a180a1a0819081a871a041403196ba75a9b1a9a697b194a194917481a387a18791439197419731903195baa8b9b4a953a997a491a4a194)) = box12134_1_gram180_run0 := by decide +kernel

private def box12134_1_gram180_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram180_run0.bind (run row12134Orientation.signs 7 0xa0b9b0a9b07690a5b0956095a085))).map Grid.toRows)
private def box12134_1_gram180_run32 : Option (Grid 12) := box12134_1_gram180_run32Rows.map Grid.ofRows
private theorem box12134_1_gram180_run32_eq : (box12134_1_gram180_run0.bind (run row12134Orientation.signs 7 0xa0b9b0a9b07690a5b0956095a085)) = box12134_1_gram180_run32 := by decide +kernel

private theorem box12134_1_gram180_run : box12134_1_gram176_right.bind (run row12134Orientation.signs 39 0xa0b9b0a9b07690a5b0956095a085b76570a350a39083b0a180a1a0819081a871a041403196ba75a9b1a9a697b194a194917481a387a18791439197419731903195baa8b9b4a953a997a491a4a194) = box12134_1_gram180_run32 :=
  run_from_eq row12134Orientation.signs 32 7 0xa0b9b0a9b07690a5b0956095a085b76570a350a39083b0a180a1a0819081a871a041403196ba75a9b1a9a697b194a194917481a387a18791439197419731903195baa8b9b4a953a997a491a4a194 box12134_1_gram180_run0_eq (box12134_1_gram180_run32_eq)

def box12134_1_gram180 : Tree 12 := .close 39 0xa0b9b0a9b07690a5b0956095a085b76570a350a39083b0a180a1a0819081a871a041403196ba75a9b1a9a697b194a194917481a387a18791439197419731903195baa8b9b4a953a997a491a4a194
private theorem box12134_1_gram180_checked : box12134_1_gram180.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram176_right = true :=
  Tree.checkToFrom_close_eq box12134_1_gram180_run (by decide +kernel)

def box12134_1_gram176 : Tree 12 := .split 2 0x87a3a073 9 10 (157065249771694) box12134_1_gram177 box12134_1_gram180
private theorem box12134_1_gram176_checked : box12134_1_gram176.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram170_right = true :=
  Tree.checkToFrom_split_eq box12134_1_gram176_run box12134_1_gram176_left_eq box12134_1_gram176_right_eq box12134_1_gram177_checked box12134_1_gram180_checked

def box12134_1_gram170 : Tree 12 := .split 2 0x81939183 3 10 (-62142239410325) box12134_1_gram171 box12134_1_gram176
private theorem box12134_1_gram170_checked : box12134_1_gram170.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram152_right = true :=
  Tree.checkToFrom_split_eq box12134_1_gram170_run box12134_1_gram170_left_eq box12134_1_gram170_right_eq box12134_1_gram171_checked box12134_1_gram176_checked

def box12134_1_gram152 : Tree 12 := .split 1 0x91a4 3 9 (157065249771694) box12134_1_gram153 box12134_1_gram170
private theorem box12134_1_gram152_checked : box12134_1_gram152.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram118_right = true :=
  Tree.checkToFrom_split_eq box12134_1_gram152_run box12134_1_gram152_left_eq box12134_1_gram152_right_eq box12134_1_gram153_checked box12134_1_gram170_checked

def box12134_1_gram118 : Tree 12 := .split 0 0x0 9 10 (109603744591009) box12134_1_gram119 box12134_1_gram152
theorem box12134_1_gram118_checked : box12134_1_gram118.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram88_right = true :=
  Tree.checkToFrom_split_eq box12134_1_gram118_run box12134_1_gram118_left_eq box12134_1_gram118_right_eq box12134_1_gram119_checked box12134_1_gram152_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
