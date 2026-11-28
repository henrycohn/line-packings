module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box02.Bounds

/-! # Gram checks for row 12134 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12134_2_gram122_run : box12134_2_gram88_right.bind (run row12134Orientation.signs 0 0x0) = box12134_2_gram88_right :=
  run_from_zero row12134Orientation.signs 0 box12134_2_gram88_right

private def box12134_2_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram88_right 0 0 9 10 (110324860391599) false).map Grid.toRows)
private def box12134_2_gram122_left : Option (Grid 12) := box12134_2_gram122_leftRows.map Grid.ofRows
private theorem box12134_2_gram122_left_eq : splitChild? row12134Orientation.signs box12134_2_gram88_right 0 0 9 10 (110324860391599) false = box12134_2_gram122_left := by decide +kernel

private def box12134_2_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram88_right 0 0 9 10 (110324860391599) true).map Grid.toRows)
private def box12134_2_gram122_right : Option (Grid 12) := box12134_2_gram122_rightRows.map Grid.ofRows
private theorem box12134_2_gram122_right_eq : splitChild? row12134Orientation.signs box12134_2_gram88_right 0 0 9 10 (110324860391599) true = box12134_2_gram122_right := by decide +kernel

private def box12134_2_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram122_left.bind (run row12134Orientation.signs 1 0x97a4))).map Grid.toRows)
private def box12134_2_gram123_run0 : Option (Grid 12) := box12134_2_gram123_run0Rows.map Grid.ofRows
private theorem box12134_2_gram123_run0_eq : (box12134_2_gram122_left.bind (run row12134Orientation.signs 1 0x97a4)) = box12134_2_gram123_run0 := by decide +kernel

private theorem box12134_2_gram123_run : box12134_2_gram122_left.bind (run row12134Orientation.signs 1 0x97a4) = box12134_2_gram123_run0 :=
  box12134_2_gram123_run0_eq

private def box12134_2_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram123_run0 0 0 3 9 (157610525625455) false).map Grid.toRows)
private def box12134_2_gram123_left : Option (Grid 12) := box12134_2_gram123_leftRows.map Grid.ofRows
private theorem box12134_2_gram123_left_eq : splitChild? row12134Orientation.signs box12134_2_gram123_run0 0 0 3 9 (157610525625455) false = box12134_2_gram123_left := by decide +kernel

private def box12134_2_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram123_run0 0 0 3 9 (157610525625455) true).map Grid.toRows)
private def box12134_2_gram123_right : Option (Grid 12) := box12134_2_gram123_rightRows.map Grid.ofRows
private theorem box12134_2_gram123_right_eq : splitChild? row12134Orientation.signs box12134_2_gram123_run0 0 0 3 9 (157610525625455) true = box12134_2_gram123_right := by decide +kernel

private theorem box12134_2_gram124_run : box12134_2_gram123_left.bind (run row12134Orientation.signs 0 0x0) = box12134_2_gram123_left :=
  run_from_zero row12134Orientation.signs 0 box12134_2_gram123_left

private def box12134_2_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram123_left 0 0 3 10 (-63039195157743) false).map Grid.toRows)
private def box12134_2_gram124_left : Option (Grid 12) := box12134_2_gram124_leftRows.map Grid.ofRows
private theorem box12134_2_gram124_left_eq : splitChild? row12134Orientation.signs box12134_2_gram123_left 0 0 3 10 (-63039195157743) false = box12134_2_gram124_left := by decide +kernel

private def box12134_2_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram123_left 0 0 3 10 (-63039195157743) true).map Grid.toRows)
private def box12134_2_gram124_right : Option (Grid 12) := box12134_2_gram124_rightRows.map Grid.ofRows
private theorem box12134_2_gram124_right_eq : splitChild? row12134Orientation.signs box12134_2_gram123_left 0 0 3 10 (-63039195157743) true = box12134_2_gram124_right := by decide +kernel

private theorem box12134_2_gram125_run : box12134_2_gram124_left.bind (run row12134Orientation.signs 0 0x0) = box12134_2_gram124_left :=
  run_from_zero row12134Orientation.signs 0 box12134_2_gram124_left

private def box12134_2_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram124_left 0 0 9 10 (63039195157742) false).map Grid.toRows)
private def box12134_2_gram125_left : Option (Grid 12) := box12134_2_gram125_leftRows.map Grid.ofRows
private theorem box12134_2_gram125_left_eq : splitChild? row12134Orientation.signs box12134_2_gram124_left 0 0 9 10 (63039195157742) false = box12134_2_gram125_left := by decide +kernel

private def box12134_2_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram124_left 0 0 9 10 (63039195157742) true).map Grid.toRows)
private def box12134_2_gram125_right : Option (Grid 12) := box12134_2_gram125_rightRows.map Grid.ofRows
private theorem box12134_2_gram125_right_eq : splitChild? row12134Orientation.signs box12134_2_gram124_left 0 0 9 10 (63039195157742) true = box12134_2_gram125_right := by decide +kernel

private def box12134_2_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram125_left.bind (run row12134Orientation.signs 32 0x907497a390a3a0737043708190314031431043baa3978193978340318740431043bab3a9b3a7a9b4b794917484939783403187404310b4a943a9a9b44031431084b9b8a9b4a943a9a9b4b3944031b4a943a9a9b4b4a997a4a893))).map Grid.toRows)
private def box12134_2_gram126_run0 : Option (Grid 12) := box12134_2_gram126_run0Rows.map Grid.ofRows
private theorem box12134_2_gram126_run0_eq : (box12134_2_gram125_left.bind (run row12134Orientation.signs 32 0x907497a390a3a0737043708190314031431043baa3978193978340318740431043bab3a9b3a7a9b4b794917484939783403187404310b4a943a9a9b44031431084b9b8a9b4a943a9a9b4b3944031b4a943a9a9b4b4a997a4a893)) = box12134_2_gram126_run0 := by decide +kernel

private def box12134_2_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram126_run0.bind (run row12134Orientation.signs 13 0x907497a390a3a0737043708190314031431043baa39781939783))).map Grid.toRows)
private def box12134_2_gram126_run32 : Option (Grid 12) := box12134_2_gram126_run32Rows.map Grid.ofRows
private theorem box12134_2_gram126_run32_eq : (box12134_2_gram126_run0.bind (run row12134Orientation.signs 13 0x907497a390a3a0737043708190314031431043baa39781939783)) = box12134_2_gram126_run32 := by decide +kernel

private theorem box12134_2_gram126_run : box12134_2_gram125_left.bind (run row12134Orientation.signs 45 0x907497a390a3a0737043708190314031431043baa3978193978340318740431043bab3a9b3a7a9b4b794917484939783403187404310b4a943a9a9b44031431084b9b8a9b4a943a9a9b4b3944031b4a943a9a9b4b4a997a4a893) = box12134_2_gram126_run32 :=
  run_from_eq row12134Orientation.signs 32 13 0x907497a390a3a0737043708190314031431043baa3978193978340318740431043bab3a9b3a7a9b4b794917484939783403187404310b4a943a9a9b44031431084b9b8a9b4a943a9a9b4b3944031b4a943a9a9b4b4a997a4a893 box12134_2_gram126_run0_eq (box12134_2_gram126_run32_eq)

def box12134_2_gram126 : Tree 12 := .close 45 0x907497a390a3a0737043708190314031431043baa3978193978340318740431043bab3a9b3a7a9b4b794917484939783403187404310b4a943a9a9b44031431084b9b8a9b4a943a9a9b4b3944031b4a943a9a9b4b4a997a4a893
private theorem box12134_2_gram126_checked : box12134_2_gram126.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram125_left = true :=
  Tree.checkToFrom_close_eq box12134_2_gram126_run (by decide +kernel)

private theorem box12134_2_gram127_run : box12134_2_gram125_right.bind (run row12134Orientation.signs 0 0x0) = box12134_2_gram125_right :=
  run_from_zero row12134Orientation.signs 0 box12134_2_gram125_right

private def box12134_2_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram125_right 0 0 9 10 (86682027774670) false).map Grid.toRows)
private def box12134_2_gram127_left : Option (Grid 12) := box12134_2_gram127_leftRows.map Grid.ofRows
private theorem box12134_2_gram127_left_eq : splitChild? row12134Orientation.signs box12134_2_gram125_right 0 0 9 10 (86682027774670) false = box12134_2_gram127_left := by decide +kernel

private def box12134_2_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram125_right 0 0 9 10 (86682027774670) true).map Grid.toRows)
private def box12134_2_gram127_right : Option (Grid 12) := box12134_2_gram127_rightRows.map Grid.ofRows
private theorem box12134_2_gram127_right_eq : splitChild? row12134Orientation.signs box12134_2_gram125_right 0 0 9 10 (86682027774670) true = box12134_2_gram127_right := by decide +kernel

private def box12134_2_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram127_left.bind (run row12134Orientation.signs 10 0x4031431040314310403143104031b4a943a997a4))).map Grid.toRows)
private def box12134_2_gram128_run0 : Option (Grid 12) := box12134_2_gram128_run0Rows.map Grid.ofRows
private theorem box12134_2_gram128_run0_eq : (box12134_2_gram127_left.bind (run row12134Orientation.signs 10 0x4031431040314310403143104031b4a943a997a4)) = box12134_2_gram128_run0 := by decide +kernel

private theorem box12134_2_gram128_run : box12134_2_gram127_left.bind (run row12134Orientation.signs 10 0x4031431040314310403143104031b4a943a997a4) = box12134_2_gram128_run0 :=
  box12134_2_gram128_run0_eq

private def box12134_2_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram128_run0 0 0 3 9 (133967693008527) false).map Grid.toRows)
private def box12134_2_gram128_left : Option (Grid 12) := box12134_2_gram128_leftRows.map Grid.ofRows
private theorem box12134_2_gram128_left_eq : splitChild? row12134Orientation.signs box12134_2_gram128_run0 0 0 3 9 (133967693008527) false = box12134_2_gram128_left := by decide +kernel

private def box12134_2_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram128_run0 0 0 3 9 (133967693008527) true).map Grid.toRows)
private def box12134_2_gram128_right : Option (Grid 12) := box12134_2_gram128_rightRows.map Grid.ofRows
private theorem box12134_2_gram128_right_eq : splitChild? row12134Orientation.signs box12134_2_gram128_run0 0 0 3 9 (133967693008527) true = box12134_2_gram128_right := by decide +kernel

private def box12134_2_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram128_left.bind (run row12134Orientation.signs 10 0x304143b9b3a7b79497838740b394849340314310))).map Grid.toRows)
private def box12134_2_gram129_run0 : Option (Grid 12) := box12134_2_gram129_run0Rows.map Grid.ofRows
private theorem box12134_2_gram129_run0_eq : (box12134_2_gram128_left.bind (run row12134Orientation.signs 10 0x304143b9b3a7b79497838740b394849340314310)) = box12134_2_gram129_run0 := by decide +kernel

private theorem box12134_2_gram129_run : box12134_2_gram128_left.bind (run row12134Orientation.signs 10 0x304143b9b3a7b79497838740b394849340314310) = box12134_2_gram129_run0 :=
  box12134_2_gram129_run0_eq

def box12134_2_gram129 : Tree 12 := .close 10 0x304143b9b3a7b79497838740b394849340314310
private theorem box12134_2_gram129_checked : box12134_2_gram129.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram128_left = true :=
  Tree.checkToFrom_close_eq box12134_2_gram129_run (by decide +kernel)

private def box12134_2_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram128_right.bind (run row12134Orientation.signs 27 0x90739743704343919341904140314310917497a39783914343914031874043109174978340318740431043a970848493918340314310))).map Grid.toRows)
private def box12134_2_gram130_run0 : Option (Grid 12) := box12134_2_gram130_run0Rows.map Grid.ofRows
private theorem box12134_2_gram130_run0_eq : (box12134_2_gram128_right.bind (run row12134Orientation.signs 27 0x90739743704343919341904140314310917497a39783914343914031874043109174978340318740431043a970848493918340314310)) = box12134_2_gram130_run0 := by decide +kernel

private theorem box12134_2_gram130_run : box12134_2_gram128_right.bind (run row12134Orientation.signs 27 0x90739743704343919341904140314310917497a39783914343914031874043109174978340318740431043a970848493918340314310) = box12134_2_gram130_run0 :=
  box12134_2_gram130_run0_eq

def box12134_2_gram130 : Tree 12 := .close 27 0x90739743704343919341904140314310917497a39783914343914031874043109174978340318740431043a970848493918340314310
private theorem box12134_2_gram130_checked : box12134_2_gram130.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram128_right = true :=
  Tree.checkToFrom_close_eq box12134_2_gram130_run (by decide +kernel)

def box12134_2_gram128 : Tree 12 := .split 10 0x4031431040314310403143104031b4a943a997a4 3 9 (133967693008527) box12134_2_gram129 box12134_2_gram130
private theorem box12134_2_gram128_checked : box12134_2_gram128.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram127_left = true :=
  Tree.checkToFrom_split_eq box12134_2_gram128_run box12134_2_gram128_left_eq box12134_2_gram128_right_eq box12134_2_gram129_checked box12134_2_gram130_checked

private def box12134_2_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram127_right.bind (run row12134Orientation.signs 11 0x403143104031431040314310403143104031b4a943a9))).map Grid.toRows)
private def box12134_2_gram131_run0 : Option (Grid 12) := box12134_2_gram131_run0Rows.map Grid.ofRows
private theorem box12134_2_gram131_run0_eq : (box12134_2_gram127_right.bind (run row12134Orientation.signs 11 0x403143104031431040314310403143104031b4a943a9)) = box12134_2_gram131_run0 := by decide +kernel

private theorem box12134_2_gram131_run : box12134_2_gram127_right.bind (run row12134Orientation.signs 11 0x403143104031431040314310403143104031b4a943a9) = box12134_2_gram131_run0 :=
  box12134_2_gram131_run0_eq

private def box12134_2_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram131_run0 0 0 3 9 (133967693008527) false).map Grid.toRows)
private def box12134_2_gram131_left : Option (Grid 12) := box12134_2_gram131_leftRows.map Grid.ofRows
private theorem box12134_2_gram131_left_eq : splitChild? row12134Orientation.signs box12134_2_gram131_run0 0 0 3 9 (133967693008527) false = box12134_2_gram131_left := by decide +kernel

private def box12134_2_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram131_run0 0 0 3 9 (133967693008527) true).map Grid.toRows)
private def box12134_2_gram131_right : Option (Grid 12) := box12134_2_gram131_rightRows.map Grid.ofRows
private theorem box12134_2_gram131_right_eq : splitChild? row12134Orientation.signs box12134_2_gram131_run0 0 0 3 9 (133967693008527) true = box12134_2_gram131_right := by decide +kernel

private def box12134_2_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram131_left.bind (run row12134Orientation.signs 14 0x43baa3b943b9b3a7b79497838740b3a9b394708487a3a89384934310))).map Grid.toRows)
private def box12134_2_gram132_run0 : Option (Grid 12) := box12134_2_gram132_run0Rows.map Grid.ofRows
private theorem box12134_2_gram132_run0_eq : (box12134_2_gram131_left.bind (run row12134Orientation.signs 14 0x43baa3b943b9b3a7b79497838740b3a9b394708487a3a89384934310)) = box12134_2_gram132_run0 := by decide +kernel

private theorem box12134_2_gram132_run : box12134_2_gram131_left.bind (run row12134Orientation.signs 14 0x43baa3b943b9b3a7b79497838740b3a9b394708487a3a89384934310) = box12134_2_gram132_run0 :=
  box12134_2_gram132_run0_eq

def box12134_2_gram132 : Tree 12 := .close 14 0x43baa3b943b9b3a7b79497838740b3a9b394708487a3a89384934310
private theorem box12134_2_gram132_checked : box12134_2_gram132.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram131_left = true :=
  Tree.checkToFrom_close_eq box12134_2_gram132_run (by decide +kernel)

private def box12134_2_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram131_right.bind (run row12134Orientation.signs 32 0xa07370434391431074bab794a09470849174907490a384939783a073a04340318740431097ba43bab3a9b3a790a4b794b39470849783a073a0434031874043a9708487a3a8938493))).map Grid.toRows)
private def box12134_2_gram133_run0 : Option (Grid 12) := box12134_2_gram133_run0Rows.map Grid.ofRows
private theorem box12134_2_gram133_run0_eq : (box12134_2_gram131_right.bind (run row12134Orientation.signs 32 0xa07370434391431074bab794a09470849174907490a384939783a073a04340318740431097ba43bab3a9b3a790a4b794b39470849783a073a0434031874043a9708487a3a8938493)) = box12134_2_gram133_run0 := by decide +kernel

private def box12134_2_gram133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram133_run0.bind (run row12134Orientation.signs 4 0xa073704343914310))).map Grid.toRows)
private def box12134_2_gram133_run32 : Option (Grid 12) := box12134_2_gram133_run32Rows.map Grid.ofRows
private theorem box12134_2_gram133_run32_eq : (box12134_2_gram133_run0.bind (run row12134Orientation.signs 4 0xa073704343914310)) = box12134_2_gram133_run32 := by decide +kernel

private theorem box12134_2_gram133_run : box12134_2_gram131_right.bind (run row12134Orientation.signs 36 0xa07370434391431074bab794a09470849174907490a384939783a073a04340318740431097ba43bab3a9b3a790a4b794b39470849783a073a0434031874043a9708487a3a8938493) = box12134_2_gram133_run32 :=
  run_from_eq row12134Orientation.signs 32 4 0xa07370434391431074bab794a09470849174907490a384939783a073a04340318740431097ba43bab3a9b3a790a4b794b39470849783a073a0434031874043a9708487a3a8938493 box12134_2_gram133_run0_eq (box12134_2_gram133_run32_eq)

def box12134_2_gram133 : Tree 12 := .close 36 0xa07370434391431074bab794a09470849174907490a384939783a073a04340318740431097ba43bab3a9b3a790a4b794b39470849783a073a0434031874043a9708487a3a8938493
private theorem box12134_2_gram133_checked : box12134_2_gram133.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram131_right = true :=
  Tree.checkToFrom_close_eq box12134_2_gram133_run (by decide +kernel)

def box12134_2_gram131 : Tree 12 := .split 11 0x403143104031431040314310403143104031b4a943a9 3 9 (133967693008527) box12134_2_gram132 box12134_2_gram133
private theorem box12134_2_gram131_checked : box12134_2_gram131.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram127_right = true :=
  Tree.checkToFrom_split_eq box12134_2_gram131_run box12134_2_gram131_left_eq box12134_2_gram131_right_eq box12134_2_gram132_checked box12134_2_gram133_checked

def box12134_2_gram127 : Tree 12 := .split 0 0x0 9 10 (86682027774670) box12134_2_gram128 box12134_2_gram131
private theorem box12134_2_gram127_checked : box12134_2_gram127.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram125_right = true :=
  Tree.checkToFrom_split_eq box12134_2_gram127_run box12134_2_gram127_left_eq box12134_2_gram127_right_eq box12134_2_gram128_checked box12134_2_gram131_checked

def box12134_2_gram125 : Tree 12 := .split 0 0x0 9 10 (63039195157742) box12134_2_gram126 box12134_2_gram127
private theorem box12134_2_gram125_checked : box12134_2_gram125.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram124_left = true :=
  Tree.checkToFrom_split_eq box12134_2_gram125_run box12134_2_gram125_left_eq box12134_2_gram125_right_eq box12134_2_gram126_checked box12134_2_gram127_checked

private theorem box12134_2_gram134_run : box12134_2_gram124_right.bind (run row12134Orientation.signs 0 0x0) = box12134_2_gram124_right :=
  run_from_zero row12134Orientation.signs 0 box12134_2_gram124_right

private def box12134_2_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram124_right 0 0 9 10 (63039195157742) false).map Grid.toRows)
private def box12134_2_gram134_left : Option (Grid 12) := box12134_2_gram134_leftRows.map Grid.ofRows
private theorem box12134_2_gram134_left_eq : splitChild? row12134Orientation.signs box12134_2_gram124_right 0 0 9 10 (63039195157742) false = box12134_2_gram134_left := by decide +kernel

private def box12134_2_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram124_right 0 0 9 10 (63039195157742) true).map Grid.toRows)
private def box12134_2_gram134_right : Option (Grid 12) := box12134_2_gram134_rightRows.map Grid.ofRows
private theorem box12134_2_gram134_right_eq : splitChild? row12134Orientation.signs box12134_2_gram124_right 0 0 9 10 (63039195157742) true = box12134_2_gram134_right := by decide +kernel

private def box12134_2_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram134_left.bind (run row12134Orientation.signs 32 0x431043ba40b9b3a7b076b0a490a4b394a394a09470949783a0739073a0437043879190414031431043a9a9b4b794978387914031b4a943a9a9b481934391b4a9a9b491749783b4a997a487a3a893))).map Grid.toRows)
private def box12134_2_gram135_run0 : Option (Grid 12) := box12134_2_gram135_run0Rows.map Grid.ofRows
private theorem box12134_2_gram135_run0_eq : (box12134_2_gram134_left.bind (run row12134Orientation.signs 32 0x431043ba40b9b3a7b076b0a490a4b394a394a09470949783a0739073a0437043879190414031431043a9a9b4b794978387914031b4a943a9a9b481934391b4a9a9b491749783b4a997a487a3a893)) = box12134_2_gram135_run0 := by decide +kernel

private def box12134_2_gram135_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram135_run0.bind (run row12134Orientation.signs 7 0x431043ba40b9b3a7b076b0a490a4))).map Grid.toRows)
private def box12134_2_gram135_run32 : Option (Grid 12) := box12134_2_gram135_run32Rows.map Grid.ofRows
private theorem box12134_2_gram135_run32_eq : (box12134_2_gram135_run0.bind (run row12134Orientation.signs 7 0x431043ba40b9b3a7b076b0a490a4)) = box12134_2_gram135_run32 := by decide +kernel

private theorem box12134_2_gram135_run : box12134_2_gram134_left.bind (run row12134Orientation.signs 39 0x431043ba40b9b3a7b076b0a490a4b394a394a09470949783a0739073a0437043879190414031431043a9a9b4b794978387914031b4a943a9a9b481934391b4a9a9b491749783b4a997a487a3a893) = box12134_2_gram135_run32 :=
  run_from_eq row12134Orientation.signs 32 7 0x431043ba40b9b3a7b076b0a490a4b394a394a09470949783a0739073a0437043879190414031431043a9a9b4b794978387914031b4a943a9a9b481934391b4a9a9b491749783b4a997a487a3a893 box12134_2_gram135_run0_eq (box12134_2_gram135_run32_eq)

def box12134_2_gram135 : Tree 12 := .close 39 0x431043ba40b9b3a7b076b0a490a4b394a394a09470949783a0739073a0437043879190414031431043a9a9b4b794978387914031b4a943a9a9b481934391b4a9a9b491749783b4a997a487a3a893
private theorem box12134_2_gram135_checked : box12134_2_gram135.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram134_left = true :=
  Tree.checkToFrom_close_eq box12134_2_gram135_run (by decide +kernel)

private theorem box12134_2_gram136_run : box12134_2_gram134_right.bind (run row12134Orientation.signs 0 0x0) = box12134_2_gram134_right :=
  run_from_zero row12134Orientation.signs 0 box12134_2_gram134_right

private def box12134_2_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram134_right 0 0 3 10 (-39396362540815) false).map Grid.toRows)
private def box12134_2_gram136_left : Option (Grid 12) := box12134_2_gram136_leftRows.map Grid.ofRows
private theorem box12134_2_gram136_left_eq : splitChild? row12134Orientation.signs box12134_2_gram134_right 0 0 3 10 (-39396362540815) false = box12134_2_gram136_left := by decide +kernel

private def box12134_2_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram134_right 0 0 3 10 (-39396362540815) true).map Grid.toRows)
private def box12134_2_gram136_right : Option (Grid 12) := box12134_2_gram136_rightRows.map Grid.ofRows
private theorem box12134_2_gram136_right_eq : splitChild? row12134Orientation.signs box12134_2_gram134_right 0 0 3 10 (-39396362540815) true = box12134_2_gram136_right := by decide +kernel

private def box12134_2_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram136_left.bind (run row12134Orientation.signs 2 0x978387a3))).map Grid.toRows)
private def box12134_2_gram137_run0 : Option (Grid 12) := box12134_2_gram137_run0Rows.map Grid.ofRows
private theorem box12134_2_gram137_run0_eq : (box12134_2_gram136_left.bind (run row12134Orientation.signs 2 0x978387a3)) = box12134_2_gram137_run0 := by decide +kernel

private theorem box12134_2_gram137_run : box12134_2_gram136_left.bind (run row12134Orientation.signs 2 0x978387a3) = box12134_2_gram137_run0 :=
  box12134_2_gram137_run0_eq

private def box12134_2_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram137_run0 0 0 9 10 (86682027774670) false).map Grid.toRows)
private def box12134_2_gram137_left : Option (Grid 12) := box12134_2_gram137_leftRows.map Grid.ofRows
private theorem box12134_2_gram137_left_eq : splitChild? row12134Orientation.signs box12134_2_gram137_run0 0 0 9 10 (86682027774670) false = box12134_2_gram137_left := by decide +kernel

private def box12134_2_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram137_run0 0 0 9 10 (86682027774670) true).map Grid.toRows)
private def box12134_2_gram137_right : Option (Grid 12) := box12134_2_gram137_rightRows.map Grid.ofRows
private theorem box12134_2_gram137_right_eq : splitChild? row12134Orientation.signs box12134_2_gram137_run0 0 0 9 10 (86682027774670) true = box12134_2_gram137_right := by decide +kernel

private def box12134_2_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram137_left.bind (run row12134Orientation.signs 9 0x304143bab3944310b3a7b7944031b4a943a9))).map Grid.toRows)
private def box12134_2_gram138_run0 : Option (Grid 12) := box12134_2_gram138_run0Rows.map Grid.ofRows
private theorem box12134_2_gram138_run0_eq : (box12134_2_gram137_left.bind (run row12134Orientation.signs 9 0x304143bab3944310b3a7b7944031b4a943a9)) = box12134_2_gram138_run0 := by decide +kernel

private theorem box12134_2_gram138_run : box12134_2_gram137_left.bind (run row12134Orientation.signs 9 0x304143bab3944310b3a7b7944031b4a943a9) = box12134_2_gram138_run0 :=
  box12134_2_gram138_run0_eq

def box12134_2_gram138 : Tree 12 := .close 9 0x304143bab3944310b3a7b7944031b4a943a9
private theorem box12134_2_gram138_checked : box12134_2_gram138.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram137_left = true :=
  Tree.checkToFrom_close_eq box12134_2_gram138_run (by decide +kernel)

private def box12134_2_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram137_right.bind (run row12134Orientation.signs 11 0x431043bab3a9b3a7b39440314310b7944031b4a943a9))).map Grid.toRows)
private def box12134_2_gram139_run0 : Option (Grid 12) := box12134_2_gram139_run0Rows.map Grid.ofRows
private theorem box12134_2_gram139_run0_eq : (box12134_2_gram137_right.bind (run row12134Orientation.signs 11 0x431043bab3a9b3a7b39440314310b7944031b4a943a9)) = box12134_2_gram139_run0 := by decide +kernel

private theorem box12134_2_gram139_run : box12134_2_gram137_right.bind (run row12134Orientation.signs 11 0x431043bab3a9b3a7b39440314310b7944031b4a943a9) = box12134_2_gram139_run0 :=
  box12134_2_gram139_run0_eq

def box12134_2_gram139 : Tree 12 := .close 11 0x431043bab3a9b3a7b39440314310b7944031b4a943a9
private theorem box12134_2_gram139_checked : box12134_2_gram139.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram137_right = true :=
  Tree.checkToFrom_close_eq box12134_2_gram139_run (by decide +kernel)

def box12134_2_gram137 : Tree 12 := .split 2 0x978387a3 9 10 (86682027774670) box12134_2_gram138 box12134_2_gram139
private theorem box12134_2_gram137_checked : box12134_2_gram137.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram136_left = true :=
  Tree.checkToFrom_split_eq box12134_2_gram137_run box12134_2_gram137_left_eq box12134_2_gram137_right_eq box12134_2_gram138_checked box12134_2_gram139_checked

private def box12134_2_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram136_right.bind (run row12134Orientation.signs 13 0x93a443104031431043a9439191749783403143a797a387a3a893))).map Grid.toRows)
private def box12134_2_gram140_run0 : Option (Grid 12) := box12134_2_gram140_run0Rows.map Grid.ofRows
private theorem box12134_2_gram140_run0_eq : (box12134_2_gram136_right.bind (run row12134Orientation.signs 13 0x93a443104031431043a9439191749783403143a797a387a3a893)) = box12134_2_gram140_run0 := by decide +kernel

private theorem box12134_2_gram140_run : box12134_2_gram136_right.bind (run row12134Orientation.signs 13 0x93a443104031431043a9439191749783403143a797a387a3a893) = box12134_2_gram140_run0 :=
  box12134_2_gram140_run0_eq

def box12134_2_gram140 : Tree 12 := .close 13 0x93a443104031431043a9439191749783403143a797a387a3a893
private theorem box12134_2_gram140_checked : box12134_2_gram140.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram136_right = true :=
  Tree.checkToFrom_close_eq box12134_2_gram140_run (by decide +kernel)

def box12134_2_gram136 : Tree 12 := .split 0 0x0 3 10 (-39396362540815) box12134_2_gram137 box12134_2_gram140
private theorem box12134_2_gram136_checked : box12134_2_gram136.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram134_right = true :=
  Tree.checkToFrom_split_eq box12134_2_gram136_run box12134_2_gram136_left_eq box12134_2_gram136_right_eq box12134_2_gram137_checked box12134_2_gram140_checked

def box12134_2_gram134 : Tree 12 := .split 0 0x0 9 10 (63039195157742) box12134_2_gram135 box12134_2_gram136
private theorem box12134_2_gram134_checked : box12134_2_gram134.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram124_right = true :=
  Tree.checkToFrom_split_eq box12134_2_gram134_run box12134_2_gram134_left_eq box12134_2_gram134_right_eq box12134_2_gram135_checked box12134_2_gram136_checked

def box12134_2_gram124 : Tree 12 := .split 0 0x0 3 10 (-63039195157743) box12134_2_gram125 box12134_2_gram134
private theorem box12134_2_gram124_checked : box12134_2_gram124.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram123_left = true :=
  Tree.checkToFrom_split_eq box12134_2_gram124_run box12134_2_gram124_left_eq box12134_2_gram124_right_eq box12134_2_gram125_checked box12134_2_gram134_checked

private def box12134_2_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram123_right.bind (run row12134Orientation.signs 1 0x9183))).map Grid.toRows)
private def box12134_2_gram141_run0 : Option (Grid 12) := box12134_2_gram141_run0Rows.map Grid.ofRows
private theorem box12134_2_gram141_run0_eq : (box12134_2_gram123_right.bind (run row12134Orientation.signs 1 0x9183)) = box12134_2_gram141_run0 := by decide +kernel

private theorem box12134_2_gram141_run : box12134_2_gram123_right.bind (run row12134Orientation.signs 1 0x9183) = box12134_2_gram141_run0 :=
  box12134_2_gram141_run0_eq

private def box12134_2_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram141_run0 0 0 3 10 (-63039195157743) false).map Grid.toRows)
private def box12134_2_gram141_left : Option (Grid 12) := box12134_2_gram141_leftRows.map Grid.ofRows
private theorem box12134_2_gram141_left_eq : splitChild? row12134Orientation.signs box12134_2_gram141_run0 0 0 3 10 (-63039195157743) false = box12134_2_gram141_left := by decide +kernel

private def box12134_2_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram141_run0 0 0 3 10 (-63039195157743) true).map Grid.toRows)
private def box12134_2_gram141_right : Option (Grid 12) := box12134_2_gram141_rightRows.map Grid.ofRows
private theorem box12134_2_gram141_right_eq : splitChild? row12134Orientation.signs box12134_2_gram141_run0 0 0 3 10 (-63039195157743) true = box12134_2_gram141_right := by decide +kernel

private theorem box12134_2_gram142_run : box12134_2_gram141_left.bind (run row12134Orientation.signs 0 0x0) = box12134_2_gram141_left :=
  run_from_zero row12134Orientation.signs 0 box12134_2_gram141_left

private def box12134_2_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram141_left 0 0 9 10 (63039195157742) false).map Grid.toRows)
private def box12134_2_gram142_left : Option (Grid 12) := box12134_2_gram142_leftRows.map Grid.ofRows
private theorem box12134_2_gram142_left_eq : splitChild? row12134Orientation.signs box12134_2_gram141_left 0 0 9 10 (63039195157742) false = box12134_2_gram142_left := by decide +kernel

private def box12134_2_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram141_left 0 0 9 10 (63039195157742) true).map Grid.toRows)
private def box12134_2_gram142_right : Option (Grid 12) := box12134_2_gram142_rightRows.map Grid.ofRows
private theorem box12134_2_gram142_right_eq : splitChild? row12134Orientation.signs box12134_2_gram141_left 0 0 9 10 (63039195157742) true = box12134_2_gram142_right := by decide +kernel

private def box12134_2_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram142_left.bind (run row12134Orientation.signs 10 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a997a4))).map Grid.toRows)
private def box12134_2_gram143_run0 : Option (Grid 12) := box12134_2_gram143_run0Rows.map Grid.ofRows
private theorem box12134_2_gram143_run0_eq : (box12134_2_gram142_left.bind (run row12134Orientation.signs 10 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a997a4)) = box12134_2_gram143_run0 := by decide +kernel

private theorem box12134_2_gram143_run : box12134_2_gram142_left.bind (run row12134Orientation.signs 10 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a997a4) = box12134_2_gram143_run0 :=
  box12134_2_gram143_run0_eq

private def box12134_2_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram143_run0 0 0 3 9 (181253358242383) false).map Grid.toRows)
private def box12134_2_gram143_left : Option (Grid 12) := box12134_2_gram143_leftRows.map Grid.ofRows
private theorem box12134_2_gram143_left_eq : splitChild? row12134Orientation.signs box12134_2_gram143_run0 0 0 3 9 (181253358242383) false = box12134_2_gram143_left := by decide +kernel

private def box12134_2_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram143_run0 0 0 3 9 (181253358242383) true).map Grid.toRows)
private def box12134_2_gram143_right : Option (Grid 12) := box12134_2_gram143_rightRows.map Grid.ofRows
private theorem box12134_2_gram143_right_eq : splitChild? row12134Orientation.signs box12134_2_gram143_run0 0 0 3 9 (181253358242383) true = box12134_2_gram143_right := by decide +kernel

private def box12134_2_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram143_left.bind (run row12134Orientation.signs 18 0x719497a391a3a391a197917497a397838791a9b4a194917497838731b4a9a9b481939183))).map Grid.toRows)
private def box12134_2_gram144_run0 : Option (Grid 12) := box12134_2_gram144_run0Rows.map Grid.ofRows
private theorem box12134_2_gram144_run0_eq : (box12134_2_gram143_left.bind (run row12134Orientation.signs 18 0x719497a391a3a391a197917497a397838791a9b4a194917497838731b4a9a9b481939183)) = box12134_2_gram144_run0 := by decide +kernel

private theorem box12134_2_gram144_run : box12134_2_gram143_left.bind (run row12134Orientation.signs 18 0x719497a391a3a391a197917497a397838791a9b4a194917497838731b4a9a9b481939183) = box12134_2_gram144_run0 :=
  box12134_2_gram144_run0_eq

def box12134_2_gram144 : Tree 12 := .close 18 0x719497a391a3a391a197917497a397838791a9b4a194917497838731b4a9a9b481939183
private theorem box12134_2_gram144_checked : box12134_2_gram144.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram143_left = true :=
  Tree.checkToFrom_close_eq box12134_2_gram144_run (by decide +kernel)

private def box12134_2_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram143_right.bind (run row12134Orientation.signs 9 0x91a7a197a194917497839741873181939183))).map Grid.toRows)
private def box12134_2_gram145_run0 : Option (Grid 12) := box12134_2_gram145_run0Rows.map Grid.ofRows
private theorem box12134_2_gram145_run0_eq : (box12134_2_gram143_right.bind (run row12134Orientation.signs 9 0x91a7a197a194917497839741873181939183)) = box12134_2_gram145_run0 := by decide +kernel

private theorem box12134_2_gram145_run : box12134_2_gram143_right.bind (run row12134Orientation.signs 9 0x91a7a197a194917497839741873181939183) = box12134_2_gram145_run0 :=
  box12134_2_gram145_run0_eq

def box12134_2_gram145 : Tree 12 := .close 9 0x91a7a197a194917497839741873181939183
private theorem box12134_2_gram145_checked : box12134_2_gram145.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram143_right = true :=
  Tree.checkToFrom_close_eq box12134_2_gram145_run (by decide +kernel)

def box12134_2_gram143 : Tree 12 := .split 10 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a997a4 3 9 (181253358242383) box12134_2_gram144 box12134_2_gram145
private theorem box12134_2_gram143_checked : box12134_2_gram143.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram142_left = true :=
  Tree.checkToFrom_split_eq box12134_2_gram143_run box12134_2_gram143_left_eq box12134_2_gram143_right_eq box12134_2_gram144_checked box12134_2_gram145_checked

private theorem box12134_2_gram146_run : box12134_2_gram142_right.bind (run row12134Orientation.signs 0 0x0) = box12134_2_gram142_right :=
  run_from_zero row12134Orientation.signs 0 box12134_2_gram142_right

private def box12134_2_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram142_right 0 0 3 9 (181253358242383) false).map Grid.toRows)
private def box12134_2_gram146_left : Option (Grid 12) := box12134_2_gram146_leftRows.map Grid.ofRows
private theorem box12134_2_gram146_left_eq : splitChild? row12134Orientation.signs box12134_2_gram142_right 0 0 3 9 (181253358242383) false = box12134_2_gram146_left := by decide +kernel

private def box12134_2_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram142_right 0 0 3 9 (181253358242383) true).map Grid.toRows)
private def box12134_2_gram146_right : Option (Grid 12) := box12134_2_gram146_rightRows.map Grid.ofRows
private theorem box12134_2_gram146_right_eq : splitChild? row12134Orientation.signs box12134_2_gram142_right 0 0 3 9 (181253358242383) true = box12134_2_gram146_right := by decide +kernel

private def box12134_2_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram146_left.bind (run row12134Orientation.signs 3 0x978387318193))).map Grid.toRows)
private def box12134_2_gram147_run0 : Option (Grid 12) := box12134_2_gram147_run0Rows.map Grid.ofRows
private theorem box12134_2_gram147_run0_eq : (box12134_2_gram146_left.bind (run row12134Orientation.signs 3 0x978387318193)) = box12134_2_gram147_run0 := by decide +kernel

private theorem box12134_2_gram147_run : box12134_2_gram146_left.bind (run row12134Orientation.signs 3 0x978387318193) = box12134_2_gram147_run0 :=
  box12134_2_gram147_run0_eq

private def box12134_2_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram147_run0 0 0 9 10 (86682027774670) false).map Grid.toRows)
private def box12134_2_gram147_left : Option (Grid 12) := box12134_2_gram147_leftRows.map Grid.ofRows
private theorem box12134_2_gram147_left_eq : splitChild? row12134Orientation.signs box12134_2_gram147_run0 0 0 9 10 (86682027774670) false = box12134_2_gram147_left := by decide +kernel

private def box12134_2_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram147_run0 0 0 9 10 (86682027774670) true).map Grid.toRows)
private def box12134_2_gram147_right : Option (Grid 12) := box12134_2_gram147_rightRows.map Grid.ofRows
private theorem box12134_2_gram147_right_eq : splitChild? row12134Orientation.signs box12134_2_gram147_run0 0 0 9 10 (86682027774670) true = box12134_2_gram147_right := by decide +kernel

private def box12134_2_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram147_left.bind (run row12134Orientation.signs 27 0x431040a990a4a09490a3a073439170819041403143109174819397838791439140819174849381939783879143919174974143a997a4))).map Grid.toRows)
private def box12134_2_gram148_run0 : Option (Grid 12) := box12134_2_gram148_run0Rows.map Grid.ofRows
private theorem box12134_2_gram148_run0_eq : (box12134_2_gram147_left.bind (run row12134Orientation.signs 27 0x431040a990a4a09490a3a073439170819041403143109174819397838791439140819174849381939783879143919174974143a997a4)) = box12134_2_gram148_run0 := by decide +kernel

private theorem box12134_2_gram148_run : box12134_2_gram147_left.bind (run row12134Orientation.signs 27 0x431040a990a4a09490a3a073439170819041403143109174819397838791439140819174849381939783879143919174974143a997a4) = box12134_2_gram148_run0 :=
  box12134_2_gram148_run0_eq

def box12134_2_gram148 : Tree 12 := .close 27 0x431040a990a4a09490a3a073439170819041403143109174819397838791439140819174849381939783879143919174974143a997a4
private theorem box12134_2_gram148_checked : box12134_2_gram148.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram147_left = true :=
  Tree.checkToFrom_close_eq box12134_2_gram148_run (by decide +kernel)

private theorem box12134_2_gram149_run : box12134_2_gram147_right.bind (run row12134Orientation.signs 0 0x0) = box12134_2_gram147_right :=
  run_from_zero row12134Orientation.signs 0 box12134_2_gram147_right

private def box12134_2_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram147_right 0 0 3 10 (-86682027774671) false).map Grid.toRows)
private def box12134_2_gram149_left : Option (Grid 12) := box12134_2_gram149_leftRows.map Grid.ofRows
private theorem box12134_2_gram149_left_eq : splitChild? row12134Orientation.signs box12134_2_gram147_right 0 0 3 10 (-86682027774671) false = box12134_2_gram149_left := by decide +kernel

private def box12134_2_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram147_right 0 0 3 10 (-86682027774671) true).map Grid.toRows)
private def box12134_2_gram149_right : Option (Grid 12) := box12134_2_gram149_rightRows.map Grid.ofRows
private theorem box12134_2_gram149_right_eq : splitChild? row12134Orientation.signs box12134_2_gram147_right 0 0 3 10 (-86682027774671) true = box12134_2_gram149_right := by decide +kernel

private def box12134_2_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram149_left.bind (run row12134Orientation.signs 8 0x81949174978391838173847187a3a893))).map Grid.toRows)
private def box12134_2_gram150_run0 : Option (Grid 12) := box12134_2_gram150_run0Rows.map Grid.ofRows
private theorem box12134_2_gram150_run0_eq : (box12134_2_gram149_left.bind (run row12134Orientation.signs 8 0x81949174978391838173847187a3a893)) = box12134_2_gram150_run0 := by decide +kernel

private theorem box12134_2_gram150_run : box12134_2_gram149_left.bind (run row12134Orientation.signs 8 0x81949174978391838173847187a3a893) = box12134_2_gram150_run0 :=
  box12134_2_gram150_run0_eq

def box12134_2_gram150 : Tree 12 := .close 8 0x81949174978391838173847187a3a893
private theorem box12134_2_gram150_checked : box12134_2_gram150.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram149_left = true :=
  Tree.checkToFrom_close_eq box12134_2_gram150_run (by decide +kernel)

private def box12134_2_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram149_right.bind (run row12134Orientation.signs 5 0x30414398847187a3a893))).map Grid.toRows)
private def box12134_2_gram151_run0 : Option (Grid 12) := box12134_2_gram151_run0Rows.map Grid.ofRows
private theorem box12134_2_gram151_run0_eq : (box12134_2_gram149_right.bind (run row12134Orientation.signs 5 0x30414398847187a3a893)) = box12134_2_gram151_run0 := by decide +kernel

private theorem box12134_2_gram151_run : box12134_2_gram149_right.bind (run row12134Orientation.signs 5 0x30414398847187a3a893) = box12134_2_gram151_run0 :=
  box12134_2_gram151_run0_eq

def box12134_2_gram151 : Tree 12 := .close 5 0x30414398847187a3a893
private theorem box12134_2_gram151_checked : box12134_2_gram151.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram149_right = true :=
  Tree.checkToFrom_close_eq box12134_2_gram151_run (by decide +kernel)

def box12134_2_gram149 : Tree 12 := .split 0 0x0 3 10 (-86682027774671) box12134_2_gram150 box12134_2_gram151
private theorem box12134_2_gram149_checked : box12134_2_gram149.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram147_right = true :=
  Tree.checkToFrom_split_eq box12134_2_gram149_run box12134_2_gram149_left_eq box12134_2_gram149_right_eq box12134_2_gram150_checked box12134_2_gram151_checked

def box12134_2_gram147 : Tree 12 := .split 3 0x978387318193 9 10 (86682027774670) box12134_2_gram148 box12134_2_gram149
private theorem box12134_2_gram147_checked : box12134_2_gram147.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram146_left = true :=
  Tree.checkToFrom_split_eq box12134_2_gram147_run box12134_2_gram147_left_eq box12134_2_gram147_right_eq box12134_2_gram148_checked box12134_2_gram149_checked

private def box12134_2_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram146_right.bind (run row12134Orientation.signs 22 0xa91091a7a197a0949174a09397838791903140314398a194917490a39783a073708184719741873181939183))).map Grid.toRows)
private def box12134_2_gram152_run0 : Option (Grid 12) := box12134_2_gram152_run0Rows.map Grid.ofRows
private theorem box12134_2_gram152_run0_eq : (box12134_2_gram146_right.bind (run row12134Orientation.signs 22 0xa91091a7a197a0949174a09397838791903140314398a194917490a39783a073708184719741873181939183)) = box12134_2_gram152_run0 := by decide +kernel

private theorem box12134_2_gram152_run : box12134_2_gram146_right.bind (run row12134Orientation.signs 22 0xa91091a7a197a0949174a09397838791903140314398a194917490a39783a073708184719741873181939183) = box12134_2_gram152_run0 :=
  box12134_2_gram152_run0_eq

def box12134_2_gram152 : Tree 12 := .close 22 0xa91091a7a197a0949174a09397838791903140314398a194917490a39783a073708184719741873181939183
private theorem box12134_2_gram152_checked : box12134_2_gram152.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram146_right = true :=
  Tree.checkToFrom_close_eq box12134_2_gram152_run (by decide +kernel)

def box12134_2_gram146 : Tree 12 := .split 0 0x0 3 9 (181253358242383) box12134_2_gram147 box12134_2_gram152
private theorem box12134_2_gram146_checked : box12134_2_gram146.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram142_right = true :=
  Tree.checkToFrom_split_eq box12134_2_gram146_run box12134_2_gram146_left_eq box12134_2_gram146_right_eq box12134_2_gram147_checked box12134_2_gram152_checked

def box12134_2_gram142 : Tree 12 := .split 0 0x0 9 10 (63039195157742) box12134_2_gram143 box12134_2_gram146
private theorem box12134_2_gram142_checked : box12134_2_gram142.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram141_left = true :=
  Tree.checkToFrom_split_eq box12134_2_gram142_run box12134_2_gram142_left_eq box12134_2_gram142_right_eq box12134_2_gram143_checked box12134_2_gram146_checked

private theorem box12134_2_gram153_run : box12134_2_gram141_right.bind (run row12134Orientation.signs 0 0x0) = box12134_2_gram141_right :=
  run_from_zero row12134Orientation.signs 0 box12134_2_gram141_right

private def box12134_2_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram141_right 0 0 9 10 (63039195157742) false).map Grid.toRows)
private def box12134_2_gram153_left : Option (Grid 12) := box12134_2_gram153_leftRows.map Grid.ofRows
private theorem box12134_2_gram153_left_eq : splitChild? row12134Orientation.signs box12134_2_gram141_right 0 0 9 10 (63039195157742) false = box12134_2_gram153_left := by decide +kernel

private def box12134_2_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram141_right 0 0 9 10 (63039195157742) true).map Grid.toRows)
private def box12134_2_gram153_right : Option (Grid 12) := box12134_2_gram153_rightRows.map Grid.ofRows
private theorem box12134_2_gram153_right_eq : splitChild? row12134Orientation.signs box12134_2_gram141_right 0 0 9 10 (63039195157742) true = box12134_2_gram153_right := by decide +kernel

private def box12134_2_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram153_left.bind (run row12134Orientation.signs 26 0x304143a943bab3a9a9b4b39443914310b4a9a9b49174978387914031b4a9a9b481934391b4a9a9b491749783b4a997a487a3a893))).map Grid.toRows)
private def box12134_2_gram154_run0 : Option (Grid 12) := box12134_2_gram154_run0Rows.map Grid.ofRows
private theorem box12134_2_gram154_run0_eq : (box12134_2_gram153_left.bind (run row12134Orientation.signs 26 0x304143a943bab3a9a9b4b39443914310b4a9a9b49174978387914031b4a9a9b481934391b4a9a9b491749783b4a997a487a3a893)) = box12134_2_gram154_run0 := by decide +kernel

private theorem box12134_2_gram154_run : box12134_2_gram153_left.bind (run row12134Orientation.signs 26 0x304143a943bab3a9a9b4b39443914310b4a9a9b49174978387914031b4a9a9b481934391b4a9a9b491749783b4a997a487a3a893) = box12134_2_gram154_run0 :=
  box12134_2_gram154_run0_eq

def box12134_2_gram154 : Tree 12 := .close 26 0x304143a943bab3a9a9b4b39443914310b4a9a9b49174978387914031b4a9a9b481934391b4a9a9b491749783b4a997a487a3a893
private theorem box12134_2_gram154_checked : box12134_2_gram154.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram153_left = true :=
  Tree.checkToFrom_close_eq box12134_2_gram154_run (by decide +kernel)

private def box12134_2_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram153_right.bind (run row12134Orientation.signs 2 0x84b9b4a9))).map Grid.toRows)
private def box12134_2_gram155_run0 : Option (Grid 12) := box12134_2_gram155_run0Rows.map Grid.ofRows
private theorem box12134_2_gram155_run0_eq : (box12134_2_gram153_right.bind (run row12134Orientation.signs 2 0x84b9b4a9)) = box12134_2_gram155_run0 := by decide +kernel

private theorem box12134_2_gram155_run : box12134_2_gram153_right.bind (run row12134Orientation.signs 2 0x84b9b4a9) = box12134_2_gram155_run0 :=
  box12134_2_gram155_run0_eq

private def box12134_2_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram155_run0 0 0 3 9 (181253358242383) false).map Grid.toRows)
private def box12134_2_gram155_left : Option (Grid 12) := box12134_2_gram155_leftRows.map Grid.ofRows
private theorem box12134_2_gram155_left_eq : splitChild? row12134Orientation.signs box12134_2_gram155_run0 0 0 3 9 (181253358242383) false = box12134_2_gram155_left := by decide +kernel

private def box12134_2_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram155_run0 0 0 3 9 (181253358242383) true).map Grid.toRows)
private def box12134_2_gram155_right : Option (Grid 12) := box12134_2_gram155_rightRows.map Grid.ofRows
private theorem box12134_2_gram155_right_eq : splitChild? row12134Orientation.signs box12134_2_gram155_run0 0 0 3 9 (181253358242383) true = box12134_2_gram155_right := by decide +kernel

private def box12134_2_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram155_left.bind (run row12134Orientation.signs 5 0x978387a3a89381939183))).map Grid.toRows)
private def box12134_2_gram156_run0 : Option (Grid 12) := box12134_2_gram156_run0Rows.map Grid.ofRows
private theorem box12134_2_gram156_run0_eq : (box12134_2_gram155_left.bind (run row12134Orientation.signs 5 0x978387a3a89381939183)) = box12134_2_gram156_run0 := by decide +kernel

private theorem box12134_2_gram156_run : box12134_2_gram155_left.bind (run row12134Orientation.signs 5 0x978387a3a89381939183) = box12134_2_gram156_run0 :=
  box12134_2_gram156_run0_eq

private def box12134_2_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram156_run0 0 0 3 10 (-39396362540815) false).map Grid.toRows)
private def box12134_2_gram156_left : Option (Grid 12) := box12134_2_gram156_leftRows.map Grid.ofRows
private theorem box12134_2_gram156_left_eq : splitChild? row12134Orientation.signs box12134_2_gram156_run0 0 0 3 10 (-39396362540815) false = box12134_2_gram156_left := by decide +kernel

private def box12134_2_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram156_run0 0 0 3 10 (-39396362540815) true).map Grid.toRows)
private def box12134_2_gram156_right : Option (Grid 12) := box12134_2_gram156_rightRows.map Grid.ofRows
private theorem box12134_2_gram156_right_eq : splitChild? row12134Orientation.signs box12134_2_gram156_run0 0 0 3 10 (-39396362540815) true = box12134_2_gram156_right := by decide +kernel

private def box12134_2_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram156_left.bind (run row12134Orientation.signs 8 0x304143919174978387919174974197a3))).map Grid.toRows)
private def box12134_2_gram157_run0 : Option (Grid 12) := box12134_2_gram157_run0Rows.map Grid.ofRows
private theorem box12134_2_gram157_run0_eq : (box12134_2_gram156_left.bind (run row12134Orientation.signs 8 0x304143919174978387919174974197a3)) = box12134_2_gram157_run0 := by decide +kernel

private theorem box12134_2_gram157_run : box12134_2_gram156_left.bind (run row12134Orientation.signs 8 0x304143919174978387919174974197a3) = box12134_2_gram157_run0 :=
  box12134_2_gram157_run0_eq

def box12134_2_gram157 : Tree 12 := .close 8 0x304143919174978387919174974197a3
private theorem box12134_2_gram157_checked : box12134_2_gram157.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram156_left = true :=
  Tree.checkToFrom_close_eq box12134_2_gram157_run (by decide +kernel)

private def box12134_2_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram156_right.bind (run row12134Orientation.signs 5 0x304143a94391917497a3))).map Grid.toRows)
private def box12134_2_gram158_run0 : Option (Grid 12) := box12134_2_gram158_run0Rows.map Grid.ofRows
private theorem box12134_2_gram158_run0_eq : (box12134_2_gram156_right.bind (run row12134Orientation.signs 5 0x304143a94391917497a3)) = box12134_2_gram158_run0 := by decide +kernel

private theorem box12134_2_gram158_run : box12134_2_gram156_right.bind (run row12134Orientation.signs 5 0x304143a94391917497a3) = box12134_2_gram158_run0 :=
  box12134_2_gram158_run0_eq

def box12134_2_gram158 : Tree 12 := .close 5 0x304143a94391917497a3
private theorem box12134_2_gram158_checked : box12134_2_gram158.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram156_right = true :=
  Tree.checkToFrom_close_eq box12134_2_gram158_run (by decide +kernel)

def box12134_2_gram156 : Tree 12 := .split 5 0x978387a3a89381939183 3 10 (-39396362540815) box12134_2_gram157 box12134_2_gram158
private theorem box12134_2_gram156_checked : box12134_2_gram156.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram155_left = true :=
  Tree.checkToFrom_split_eq box12134_2_gram156_run box12134_2_gram156_left_eq box12134_2_gram156_right_eq box12134_2_gram157_checked box12134_2_gram158_checked

private def box12134_2_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram155_right.bind (run row12134Orientation.signs 32 0x97a4a9749783748387914391a971847193418490431091a7a197a1947194917481939783879190419031403143104398917497838471974187314031439881939183))).map Grid.toRows)
private def box12134_2_gram159_run0 : Option (Grid 12) := box12134_2_gram159_run0Rows.map Grid.ofRows
private theorem box12134_2_gram159_run0_eq : (box12134_2_gram155_right.bind (run row12134Orientation.signs 32 0x97a4a9749783748387914391a971847193418490431091a7a197a1947194917481939783879190419031403143104398917497838471974187314031439881939183)) = box12134_2_gram159_run0 := by decide +kernel

private def box12134_2_gram159_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram159_run0.bind (run row12134Orientation.signs 1 0x97a4))).map Grid.toRows)
private def box12134_2_gram159_run32 : Option (Grid 12) := box12134_2_gram159_run32Rows.map Grid.ofRows
private theorem box12134_2_gram159_run32_eq : (box12134_2_gram159_run0.bind (run row12134Orientation.signs 1 0x97a4)) = box12134_2_gram159_run32 := by decide +kernel

private theorem box12134_2_gram159_run : box12134_2_gram155_right.bind (run row12134Orientation.signs 33 0x97a4a9749783748387914391a971847193418490431091a7a197a1947194917481939783879190419031403143104398917497838471974187314031439881939183) = box12134_2_gram159_run32 :=
  run_from_eq row12134Orientation.signs 32 1 0x97a4a9749783748387914391a971847193418490431091a7a197a1947194917481939783879190419031403143104398917497838471974187314031439881939183 box12134_2_gram159_run0_eq (box12134_2_gram159_run32_eq)

def box12134_2_gram159 : Tree 12 := .close 33 0x97a4a9749783748387914391a971847193418490431091a7a197a1947194917481939783879190419031403143104398917497838471974187314031439881939183
private theorem box12134_2_gram159_checked : box12134_2_gram159.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram155_right = true :=
  Tree.checkToFrom_close_eq box12134_2_gram159_run (by decide +kernel)

def box12134_2_gram155 : Tree 12 := .split 2 0x84b9b4a9 3 9 (181253358242383) box12134_2_gram156 box12134_2_gram159
private theorem box12134_2_gram155_checked : box12134_2_gram155.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram153_right = true :=
  Tree.checkToFrom_split_eq box12134_2_gram155_run box12134_2_gram155_left_eq box12134_2_gram155_right_eq box12134_2_gram156_checked box12134_2_gram159_checked

def box12134_2_gram153 : Tree 12 := .split 0 0x0 9 10 (63039195157742) box12134_2_gram154 box12134_2_gram155
private theorem box12134_2_gram153_checked : box12134_2_gram153.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram141_right = true :=
  Tree.checkToFrom_split_eq box12134_2_gram153_run box12134_2_gram153_left_eq box12134_2_gram153_right_eq box12134_2_gram154_checked box12134_2_gram155_checked

def box12134_2_gram141 : Tree 12 := .split 1 0x9183 3 10 (-63039195157743) box12134_2_gram142 box12134_2_gram153
private theorem box12134_2_gram141_checked : box12134_2_gram141.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram123_right = true :=
  Tree.checkToFrom_split_eq box12134_2_gram141_run box12134_2_gram141_left_eq box12134_2_gram141_right_eq box12134_2_gram142_checked box12134_2_gram153_checked

def box12134_2_gram123 : Tree 12 := .split 1 0x97a4 3 9 (157610525625455) box12134_2_gram124 box12134_2_gram141
private theorem box12134_2_gram123_checked : box12134_2_gram123.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram122_left = true :=
  Tree.checkToFrom_split_eq box12134_2_gram123_run box12134_2_gram123_left_eq box12134_2_gram123_right_eq box12134_2_gram124_checked box12134_2_gram141_checked

private def box12134_2_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram122_right.bind (run row12134Orientation.signs 2 0x91a4a894))).map Grid.toRows)
private def box12134_2_gram160_run0 : Option (Grid 12) := box12134_2_gram160_run0Rows.map Grid.ofRows
private theorem box12134_2_gram160_run0_eq : (box12134_2_gram122_right.bind (run row12134Orientation.signs 2 0x91a4a894)) = box12134_2_gram160_run0 := by decide +kernel

private theorem box12134_2_gram160_run : box12134_2_gram122_right.bind (run row12134Orientation.signs 2 0x91a4a894) = box12134_2_gram160_run0 :=
  box12134_2_gram160_run0_eq

private def box12134_2_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram160_run0 0 0 3 9 (157610525625455) false).map Grid.toRows)
private def box12134_2_gram160_left : Option (Grid 12) := box12134_2_gram160_leftRows.map Grid.ofRows
private theorem box12134_2_gram160_left_eq : splitChild? row12134Orientation.signs box12134_2_gram160_run0 0 0 3 9 (157610525625455) false = box12134_2_gram160_left := by decide +kernel

private def box12134_2_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram160_run0 0 0 3 9 (157610525625455) true).map Grid.toRows)
private def box12134_2_gram160_right : Option (Grid 12) := box12134_2_gram160_rightRows.map Grid.ofRows
private theorem box12134_2_gram160_right_eq : splitChild? row12134Orientation.signs box12134_2_gram160_run0 0 0 3 9 (157610525625455) true = box12134_2_gram160_right := by decide +kernel

private def box12134_2_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram160_left.bind (run row12134Orientation.signs 1 0xb398))).map Grid.toRows)
private def box12134_2_gram161_run0 : Option (Grid 12) := box12134_2_gram161_run0Rows.map Grid.ofRows
private theorem box12134_2_gram161_run0_eq : (box12134_2_gram160_left.bind (run row12134Orientation.signs 1 0xb398)) = box12134_2_gram161_run0 := by decide +kernel

private theorem box12134_2_gram161_run : box12134_2_gram160_left.bind (run row12134Orientation.signs 1 0xb398) = box12134_2_gram161_run0 :=
  box12134_2_gram161_run0_eq

private def box12134_2_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram161_run0 0 0 3 10 (-63039195157743) false).map Grid.toRows)
private def box12134_2_gram161_left : Option (Grid 12) := box12134_2_gram161_leftRows.map Grid.ofRows
private theorem box12134_2_gram161_left_eq : splitChild? row12134Orientation.signs box12134_2_gram161_run0 0 0 3 10 (-63039195157743) false = box12134_2_gram161_left := by decide +kernel

private def box12134_2_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram161_run0 0 0 3 10 (-63039195157743) true).map Grid.toRows)
private def box12134_2_gram161_right : Option (Grid 12) := box12134_2_gram161_rightRows.map Grid.ofRows
private theorem box12134_2_gram161_right_eq : splitChild? row12134Orientation.signs box12134_2_gram161_run0 0 0 3 10 (-63039195157743) true = box12134_2_gram161_right := by decide +kernel

private def box12134_2_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram161_left.bind (run row12134Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box12134_2_gram162_run0 : Option (Grid 12) := box12134_2_gram162_run0Rows.map Grid.ofRows
private theorem box12134_2_gram162_run0_eq : (box12134_2_gram161_left.bind (run row12134Orientation.signs 1 0xb3a7)) = box12134_2_gram162_run0 := by decide +kernel

private theorem box12134_2_gram162_run : box12134_2_gram161_left.bind (run row12134Orientation.signs 1 0xb3a7) = box12134_2_gram162_run0 :=
  box12134_2_gram162_run0_eq

private def box12134_2_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram162_run0 0 0 9 10 (157610525625455) false).map Grid.toRows)
private def box12134_2_gram162_left : Option (Grid 12) := box12134_2_gram162_leftRows.map Grid.ofRows
private theorem box12134_2_gram162_left_eq : splitChild? row12134Orientation.signs box12134_2_gram162_run0 0 0 9 10 (157610525625455) false = box12134_2_gram162_left := by decide +kernel

private def box12134_2_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram162_run0 0 0 9 10 (157610525625455) true).map Grid.toRows)
private def box12134_2_gram162_right : Option (Grid 12) := box12134_2_gram162_rightRows.map Grid.ofRows
private theorem box12134_2_gram162_right_eq : splitChild? row12134Orientation.signs box12134_2_gram162_run0 0 0 9 10 (157610525625455) true = box12134_2_gram162_right := by decide +kernel

private def box12134_2_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram162_left.bind (run row12134Orientation.signs 2 0x43bab4a9))).map Grid.toRows)
private def box12134_2_gram163_run0 : Option (Grid 12) := box12134_2_gram163_run0Rows.map Grid.ofRows
private theorem box12134_2_gram163_run0_eq : (box12134_2_gram162_left.bind (run row12134Orientation.signs 2 0x43bab4a9)) = box12134_2_gram163_run0 := by decide +kernel

private theorem box12134_2_gram163_run : box12134_2_gram162_left.bind (run row12134Orientation.signs 2 0x43bab4a9) = box12134_2_gram163_run0 :=
  box12134_2_gram163_run0_eq

private def box12134_2_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram163_run0 0 0 3 9 (133967693008527) false).map Grid.toRows)
private def box12134_2_gram163_left : Option (Grid 12) := box12134_2_gram163_leftRows.map Grid.ofRows
private theorem box12134_2_gram163_left_eq : splitChild? row12134Orientation.signs box12134_2_gram163_run0 0 0 3 9 (133967693008527) false = box12134_2_gram163_left := by decide +kernel

private def box12134_2_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram163_run0 0 0 3 9 (133967693008527) true).map Grid.toRows)
private def box12134_2_gram163_right : Option (Grid 12) := box12134_2_gram163_rightRows.map Grid.ofRows
private theorem box12134_2_gram163_right_eq : splitChild? row12134Orientation.signs box12134_2_gram163_run0 0 0 3 9 (133967693008527) true = box12134_2_gram163_right := by decide +kernel

private def box12134_2_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram163_left.bind (run row12134Orientation.signs 1 0x8193))).map Grid.toRows)
private def box12134_2_gram164_run0 : Option (Grid 12) := box12134_2_gram164_run0Rows.map Grid.ofRows
private theorem box12134_2_gram164_run0_eq : (box12134_2_gram163_left.bind (run row12134Orientation.signs 1 0x8193)) = box12134_2_gram164_run0 := by decide +kernel

private theorem box12134_2_gram164_run : box12134_2_gram163_left.bind (run row12134Orientation.signs 1 0x8193) = box12134_2_gram164_run0 :=
  box12134_2_gram164_run0_eq

private def box12134_2_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram164_run0 0 0 3 10 (-86682027774671) false).map Grid.toRows)
private def box12134_2_gram164_left : Option (Grid 12) := box12134_2_gram164_leftRows.map Grid.ofRows
private theorem box12134_2_gram164_left_eq : splitChild? row12134Orientation.signs box12134_2_gram164_run0 0 0 3 10 (-86682027774671) false = box12134_2_gram164_left := by decide +kernel

private def box12134_2_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram164_run0 0 0 3 10 (-86682027774671) true).map Grid.toRows)
private def box12134_2_gram164_right : Option (Grid 12) := box12134_2_gram164_rightRows.map Grid.ofRows
private theorem box12134_2_gram164_right_eq : splitChild? row12134Orientation.signs box12134_2_gram164_run0 0 0 3 10 (-86682027774671) true = box12134_2_gram164_right := by decide +kernel

private def box12134_2_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram164_left.bind (run row12134Orientation.signs 11 0xa831a810a194819491838173a0737081847187a3a893))).map Grid.toRows)
private def box12134_2_gram165_run0 : Option (Grid 12) := box12134_2_gram165_run0Rows.map Grid.ofRows
private theorem box12134_2_gram165_run0_eq : (box12134_2_gram164_left.bind (run row12134Orientation.signs 11 0xa831a810a194819491838173a0737081847187a3a893)) = box12134_2_gram165_run0 := by decide +kernel

private theorem box12134_2_gram165_run : box12134_2_gram164_left.bind (run row12134Orientation.signs 11 0xa831a810a194819491838173a0737081847187a3a893) = box12134_2_gram165_run0 :=
  box12134_2_gram165_run0_eq

def box12134_2_gram165 : Tree 12 := .close 11 0xa831a810a194819491838173a0737081847187a3a893
private theorem box12134_2_gram165_checked : box12134_2_gram165.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram164_left = true :=
  Tree.checkToFrom_close_eq box12134_2_gram165_run (by decide +kernel)

private def box12134_2_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram164_right.bind (run row12134Orientation.signs 12 0xa041a03140314398a19491838173a0737081847187a3a893))).map Grid.toRows)
private def box12134_2_gram166_run0 : Option (Grid 12) := box12134_2_gram166_run0Rows.map Grid.ofRows
private theorem box12134_2_gram166_run0_eq : (box12134_2_gram164_right.bind (run row12134Orientation.signs 12 0xa041a03140314398a19491838173a0737081847187a3a893)) = box12134_2_gram166_run0 := by decide +kernel

private theorem box12134_2_gram166_run : box12134_2_gram164_right.bind (run row12134Orientation.signs 12 0xa041a03140314398a19491838173a0737081847187a3a893) = box12134_2_gram166_run0 :=
  box12134_2_gram166_run0_eq

def box12134_2_gram166 : Tree 12 := .close 12 0xa041a03140314398a19491838173a0737081847187a3a893
private theorem box12134_2_gram166_checked : box12134_2_gram166.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram164_right = true :=
  Tree.checkToFrom_close_eq box12134_2_gram166_run (by decide +kernel)

def box12134_2_gram164 : Tree 12 := .split 1 0x8193 3 10 (-86682027774671) box12134_2_gram165 box12134_2_gram166
private theorem box12134_2_gram164_checked : box12134_2_gram164.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram163_left = true :=
  Tree.checkToFrom_split_eq box12134_2_gram164_run box12134_2_gram164_left_eq box12134_2_gram164_right_eq box12134_2_gram165_checked box12134_2_gram166_checked

private def box12134_2_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram163_right.bind (run row12134Orientation.signs 16 0xa093a073a39090a44031439890a3a093a07370818471903187a3a89381939183))).map Grid.toRows)
private def box12134_2_gram167_run0 : Option (Grid 12) := box12134_2_gram167_run0Rows.map Grid.ofRows
private theorem box12134_2_gram167_run0_eq : (box12134_2_gram163_right.bind (run row12134Orientation.signs 16 0xa093a073a39090a44031439890a3a093a07370818471903187a3a89381939183)) = box12134_2_gram167_run0 := by decide +kernel

private theorem box12134_2_gram167_run : box12134_2_gram163_right.bind (run row12134Orientation.signs 16 0xa093a073a39090a44031439890a3a093a07370818471903187a3a89381939183) = box12134_2_gram167_run0 :=
  box12134_2_gram167_run0_eq

def box12134_2_gram167 : Tree 12 := .close 16 0xa093a073a39090a44031439890a3a093a07370818471903187a3a89381939183
private theorem box12134_2_gram167_checked : box12134_2_gram167.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram163_right = true :=
  Tree.checkToFrom_close_eq box12134_2_gram167_run (by decide +kernel)

def box12134_2_gram163 : Tree 12 := .split 2 0x43bab4a9 3 9 (133967693008527) box12134_2_gram164 box12134_2_gram167
private theorem box12134_2_gram163_checked : box12134_2_gram163.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram162_left = true :=
  Tree.checkToFrom_split_eq box12134_2_gram163_run box12134_2_gram163_left_eq box12134_2_gram163_right_eq box12134_2_gram164_checked box12134_2_gram167_checked

private def box12134_2_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram162_right.bind (run row12134Orientation.signs 19 0x817387a1a8718731a895a194917487a3819391838173973197ba95ba91a4a894a19487a3a893))).map Grid.toRows)
private def box12134_2_gram168_run0 : Option (Grid 12) := box12134_2_gram168_run0Rows.map Grid.ofRows
private theorem box12134_2_gram168_run0_eq : (box12134_2_gram162_right.bind (run row12134Orientation.signs 19 0x817387a1a8718731a895a194917487a3819391838173973197ba95ba91a4a894a19487a3a893)) = box12134_2_gram168_run0 := by decide +kernel

private theorem box12134_2_gram168_run : box12134_2_gram162_right.bind (run row12134Orientation.signs 19 0x817387a1a8718731a895a194917487a3819391838173973197ba95ba91a4a894a19487a3a893) = box12134_2_gram168_run0 :=
  box12134_2_gram168_run0_eq

def box12134_2_gram168 : Tree 12 := .close 19 0x817387a1a8718731a895a194917487a3819391838173973197ba95ba91a4a894a19487a3a893
private theorem box12134_2_gram168_checked : box12134_2_gram168.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram162_right = true :=
  Tree.checkToFrom_close_eq box12134_2_gram168_run (by decide +kernel)

def box12134_2_gram162 : Tree 12 := .split 1 0xb3a7 9 10 (157610525625455) box12134_2_gram163 box12134_2_gram168
private theorem box12134_2_gram162_checked : box12134_2_gram162.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram161_left = true :=
  Tree.checkToFrom_split_eq box12134_2_gram162_run box12134_2_gram162_left_eq box12134_2_gram162_right_eq box12134_2_gram163_checked box12134_2_gram168_checked

private theorem box12134_2_gram169_run : box12134_2_gram161_right.bind (run row12134Orientation.signs 0 0x0) = box12134_2_gram161_right :=
  run_from_zero row12134Orientation.signs 0 box12134_2_gram161_right

private def box12134_2_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram161_right 0 0 9 10 (157610525625455) false).map Grid.toRows)
private def box12134_2_gram169_left : Option (Grid 12) := box12134_2_gram169_leftRows.map Grid.ofRows
private theorem box12134_2_gram169_left_eq : splitChild? row12134Orientation.signs box12134_2_gram161_right 0 0 9 10 (157610525625455) false = box12134_2_gram169_left := by decide +kernel

private def box12134_2_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram161_right 0 0 9 10 (157610525625455) true).map Grid.toRows)
private def box12134_2_gram169_right : Option (Grid 12) := box12134_2_gram169_rightRows.map Grid.ofRows
private theorem box12134_2_gram169_right_eq : splitChild? row12134Orientation.signs box12134_2_gram161_right 0 0 9 10 (157610525625455) true = box12134_2_gram169_right := by decide +kernel

private theorem box12134_2_gram170_run : box12134_2_gram169_left.bind (run row12134Orientation.signs 0 0x0) = box12134_2_gram169_left :=
  run_from_zero row12134Orientation.signs 0 box12134_2_gram169_left

private def box12134_2_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram169_left 0 0 3 10 (-39396362540815) false).map Grid.toRows)
private def box12134_2_gram170_left : Option (Grid 12) := box12134_2_gram170_leftRows.map Grid.ofRows
private theorem box12134_2_gram170_left_eq : splitChild? row12134Orientation.signs box12134_2_gram169_left 0 0 3 10 (-39396362540815) false = box12134_2_gram170_left := by decide +kernel

private def box12134_2_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram169_left 0 0 3 10 (-39396362540815) true).map Grid.toRows)
private def box12134_2_gram170_right : Option (Grid 12) := box12134_2_gram170_rightRows.map Grid.ofRows
private theorem box12134_2_gram170_right_eq : splitChild? row12134Orientation.signs box12134_2_gram169_left 0 0 3 10 (-39396362540815) true = box12134_2_gram170_right := by decide +kernel

private theorem box12134_2_gram171_run : box12134_2_gram170_left.bind (run row12134Orientation.signs 0 0x0) = box12134_2_gram170_left :=
  run_from_zero row12134Orientation.signs 0 box12134_2_gram170_left

private def box12134_2_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram170_left 0 0 3 9 (133967693008527) false).map Grid.toRows)
private def box12134_2_gram171_left : Option (Grid 12) := box12134_2_gram171_leftRows.map Grid.ofRows
private theorem box12134_2_gram171_left_eq : splitChild? row12134Orientation.signs box12134_2_gram170_left 0 0 3 9 (133967693008527) false = box12134_2_gram171_left := by decide +kernel

private def box12134_2_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram170_left 0 0 3 9 (133967693008527) true).map Grid.toRows)
private def box12134_2_gram171_right : Option (Grid 12) := box12134_2_gram171_rightRows.map Grid.ofRows
private theorem box12134_2_gram171_right_eq : splitChild? row12134Orientation.signs box12134_2_gram170_left 0 0 3 9 (133967693008527) true = box12134_2_gram171_right := by decide +kernel

private def box12134_2_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram171_left.bind (run row12134Orientation.signs 18 0xa9434390a940431090a4a0934031431090a4a07490a3a0737081403143a987a3a8938193))).map Grid.toRows)
private def box12134_2_gram172_run0 : Option (Grid 12) := box12134_2_gram172_run0Rows.map Grid.ofRows
private theorem box12134_2_gram172_run0_eq : (box12134_2_gram171_left.bind (run row12134Orientation.signs 18 0xa9434390a940431090a4a0934031431090a4a07490a3a0737081403143a987a3a8938193)) = box12134_2_gram172_run0 := by decide +kernel

private theorem box12134_2_gram172_run : box12134_2_gram171_left.bind (run row12134Orientation.signs 18 0xa9434390a940431090a4a0934031431090a4a07490a3a0737081403143a987a3a8938193) = box12134_2_gram172_run0 :=
  box12134_2_gram172_run0_eq

def box12134_2_gram172 : Tree 12 := .close 18 0xa9434390a940431090a4a0934031431090a4a07490a3a0737081403143a987a3a8938193
private theorem box12134_2_gram172_checked : box12134_2_gram172.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram171_left = true :=
  Tree.checkToFrom_close_eq box12134_2_gram172_run (by decide +kernel)

private def box12134_2_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram171_right.bind (run row12134Orientation.signs 16 0xa09490a3a0737081a041403143104031439884719031a19487a3a89381939183))).map Grid.toRows)
private def box12134_2_gram173_run0 : Option (Grid 12) := box12134_2_gram173_run0Rows.map Grid.ofRows
private theorem box12134_2_gram173_run0_eq : (box12134_2_gram171_right.bind (run row12134Orientation.signs 16 0xa09490a3a0737081a041403143104031439884719031a19487a3a89381939183)) = box12134_2_gram173_run0 := by decide +kernel

private theorem box12134_2_gram173_run : box12134_2_gram171_right.bind (run row12134Orientation.signs 16 0xa09490a3a0737081a041403143104031439884719031a19487a3a89381939183) = box12134_2_gram173_run0 :=
  box12134_2_gram173_run0_eq

def box12134_2_gram173 : Tree 12 := .close 16 0xa09490a3a0737081a041403143104031439884719031a19487a3a89381939183
private theorem box12134_2_gram173_checked : box12134_2_gram173.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram171_right = true :=
  Tree.checkToFrom_close_eq box12134_2_gram173_run (by decide +kernel)

def box12134_2_gram171 : Tree 12 := .split 0 0x0 3 9 (133967693008527) box12134_2_gram172 box12134_2_gram173
private theorem box12134_2_gram171_checked : box12134_2_gram171.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram170_left = true :=
  Tree.checkToFrom_split_eq box12134_2_gram171_run box12134_2_gram171_left_eq box12134_2_gram171_right_eq box12134_2_gram172_checked box12134_2_gram173_checked

private def box12134_2_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram170_right.bind (run row12134Orientation.signs 11 0xa39443104031431043a9439140319174978343a787a3))).map Grid.toRows)
private def box12134_2_gram174_run0 : Option (Grid 12) := box12134_2_gram174_run0Rows.map Grid.ofRows
private theorem box12134_2_gram174_run0_eq : (box12134_2_gram170_right.bind (run row12134Orientation.signs 11 0xa39443104031431043a9439140319174978343a787a3)) = box12134_2_gram174_run0 := by decide +kernel

private theorem box12134_2_gram174_run : box12134_2_gram170_right.bind (run row12134Orientation.signs 11 0xa39443104031431043a9439140319174978343a787a3) = box12134_2_gram174_run0 :=
  box12134_2_gram174_run0_eq

def box12134_2_gram174 : Tree 12 := .close 11 0xa39443104031431043a9439140319174978343a787a3
private theorem box12134_2_gram174_checked : box12134_2_gram174.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram170_right = true :=
  Tree.checkToFrom_close_eq box12134_2_gram174_run (by decide +kernel)

def box12134_2_gram170 : Tree 12 := .split 0 0x0 3 10 (-39396362540815) box12134_2_gram171 box12134_2_gram174
private theorem box12134_2_gram170_checked : box12134_2_gram170.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram169_left = true :=
  Tree.checkToFrom_split_eq box12134_2_gram170_run box12134_2_gram170_left_eq box12134_2_gram170_right_eq box12134_2_gram171_checked box12134_2_gram174_checked

private def box12134_2_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram169_right.bind (run row12134Orientation.signs 14 0x7081403181934391917497319031a8959174973195ba97a491a4a194))).map Grid.toRows)
private def box12134_2_gram175_run0 : Option (Grid 12) := box12134_2_gram175_run0Rows.map Grid.ofRows
private theorem box12134_2_gram175_run0_eq : (box12134_2_gram169_right.bind (run row12134Orientation.signs 14 0x7081403181934391917497319031a8959174973195ba97a491a4a194)) = box12134_2_gram175_run0 := by decide +kernel

private theorem box12134_2_gram175_run : box12134_2_gram169_right.bind (run row12134Orientation.signs 14 0x7081403181934391917497319031a8959174973195ba97a491a4a194) = box12134_2_gram175_run0 :=
  box12134_2_gram175_run0_eq

private def box12134_2_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram175_run0 0 0 3 10 (-39396362540815) false).map Grid.toRows)
private def box12134_2_gram175_left : Option (Grid 12) := box12134_2_gram175_leftRows.map Grid.ofRows
private theorem box12134_2_gram175_left_eq : splitChild? row12134Orientation.signs box12134_2_gram175_run0 0 0 3 10 (-39396362540815) false = box12134_2_gram175_left := by decide +kernel

private def box12134_2_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram175_run0 0 0 3 10 (-39396362540815) true).map Grid.toRows)
private def box12134_2_gram175_right : Option (Grid 12) := box12134_2_gram175_rightRows.map Grid.ofRows
private theorem box12134_2_gram175_right_eq : splitChild? row12134Orientation.signs box12134_2_gram175_run0 0 0 3 10 (-39396362540815) true = box12134_2_gram175_right := by decide +kernel

private def box12134_2_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram175_left.bind (run row12134Orientation.signs 15 0x81a7a894a194917487a381939783918381738471a89087a390a3a093a073))).map Grid.toRows)
private def box12134_2_gram176_run0 : Option (Grid 12) := box12134_2_gram176_run0Rows.map Grid.ofRows
private theorem box12134_2_gram176_run0_eq : (box12134_2_gram175_left.bind (run row12134Orientation.signs 15 0x81a7a894a194917487a381939783918381738471a89087a390a3a093a073)) = box12134_2_gram176_run0 := by decide +kernel

private theorem box12134_2_gram176_run : box12134_2_gram175_left.bind (run row12134Orientation.signs 15 0x81a7a894a194917487a381939783918381738471a89087a390a3a093a073) = box12134_2_gram176_run0 :=
  box12134_2_gram176_run0_eq

def box12134_2_gram176 : Tree 12 := .close 15 0x81a7a894a194917487a381939783918381738471a89087a390a3a093a073
private theorem box12134_2_gram176_checked : box12134_2_gram176.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram175_left = true :=
  Tree.checkToFrom_close_eq box12134_2_gram176_run (by decide +kernel)

private def box12134_2_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram175_right.bind (run row12134Orientation.signs 32 0x90baa0b9b095b0a490a440a3a0434391a03190314031431091a4a19491434031a1304310a09340314310509890a4a0939041403143104391403143109174978343914031431091a4a19487a3a983a173a07340314310))).map Grid.toRows)
private def box12134_2_gram177_run0 : Option (Grid 12) := box12134_2_gram177_run0Rows.map Grid.ofRows
private theorem box12134_2_gram177_run0_eq : (box12134_2_gram175_right.bind (run row12134Orientation.signs 32 0x90baa0b9b095b0a490a440a3a0434391a03190314031431091a4a19491434031a1304310a09340314310509890a4a0939041403143104391403143109174978343914031431091a4a19487a3a983a173a07340314310)) = box12134_2_gram177_run0 := by decide +kernel

private def box12134_2_gram177_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram177_run0.bind (run row12134Orientation.signs 11 0x90baa0b9b095b0a490a440a3a0434391a03190314031))).map Grid.toRows)
private def box12134_2_gram177_run32 : Option (Grid 12) := box12134_2_gram177_run32Rows.map Grid.ofRows
private theorem box12134_2_gram177_run32_eq : (box12134_2_gram177_run0.bind (run row12134Orientation.signs 11 0x90baa0b9b095b0a490a440a3a0434391a03190314031)) = box12134_2_gram177_run32 := by decide +kernel

private theorem box12134_2_gram177_run : box12134_2_gram175_right.bind (run row12134Orientation.signs 43 0x90baa0b9b095b0a490a440a3a0434391a03190314031431091a4a19491434031a1304310a09340314310509890a4a0939041403143104391403143109174978343914031431091a4a19487a3a983a173a07340314310) = box12134_2_gram177_run32 :=
  run_from_eq row12134Orientation.signs 32 11 0x90baa0b9b095b0a490a440a3a0434391a03190314031431091a4a19491434031a1304310a09340314310509890a4a0939041403143104391403143109174978343914031431091a4a19487a3a983a173a07340314310 box12134_2_gram177_run0_eq (box12134_2_gram177_run32_eq)

def box12134_2_gram177 : Tree 12 := .close 43 0x90baa0b9b095b0a490a440a3a0434391a03190314031431091a4a19491434031a1304310a09340314310509890a4a0939041403143104391403143109174978343914031431091a4a19487a3a983a173a07340314310
private theorem box12134_2_gram177_checked : box12134_2_gram177.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram175_right = true :=
  Tree.checkToFrom_close_eq box12134_2_gram177_run (by decide +kernel)

def box12134_2_gram175 : Tree 12 := .split 14 0x7081403181934391917497319031a8959174973195ba97a491a4a194 3 10 (-39396362540815) box12134_2_gram176 box12134_2_gram177
private theorem box12134_2_gram175_checked : box12134_2_gram175.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram169_right = true :=
  Tree.checkToFrom_split_eq box12134_2_gram175_run box12134_2_gram175_left_eq box12134_2_gram175_right_eq box12134_2_gram176_checked box12134_2_gram177_checked

def box12134_2_gram169 : Tree 12 := .split 0 0x0 9 10 (157610525625455) box12134_2_gram170 box12134_2_gram175
private theorem box12134_2_gram169_checked : box12134_2_gram169.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram161_right = true :=
  Tree.checkToFrom_split_eq box12134_2_gram169_run box12134_2_gram169_left_eq box12134_2_gram169_right_eq box12134_2_gram170_checked box12134_2_gram175_checked

def box12134_2_gram161 : Tree 12 := .split 1 0xb398 3 10 (-63039195157743) box12134_2_gram162 box12134_2_gram169
private theorem box12134_2_gram161_checked : box12134_2_gram161.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram160_left = true :=
  Tree.checkToFrom_split_eq box12134_2_gram161_run box12134_2_gram161_left_eq box12134_2_gram161_right_eq box12134_2_gram162_checked box12134_2_gram169_checked

private def box12134_2_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram160_right.bind (run row12134Orientation.signs 3 0x539881939183))).map Grid.toRows)
private def box12134_2_gram178_run0 : Option (Grid 12) := box12134_2_gram178_run0Rows.map Grid.ofRows
private theorem box12134_2_gram178_run0_eq : (box12134_2_gram160_right.bind (run row12134Orientation.signs 3 0x539881939183)) = box12134_2_gram178_run0 := by decide +kernel

private theorem box12134_2_gram178_run : box12134_2_gram160_right.bind (run row12134Orientation.signs 3 0x539881939183) = box12134_2_gram178_run0 :=
  box12134_2_gram178_run0_eq

private def box12134_2_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram178_run0 0 0 3 10 (-63039195157743) false).map Grid.toRows)
private def box12134_2_gram178_left : Option (Grid 12) := box12134_2_gram178_leftRows.map Grid.ofRows
private theorem box12134_2_gram178_left_eq : splitChild? row12134Orientation.signs box12134_2_gram178_run0 0 0 3 10 (-63039195157743) false = box12134_2_gram178_left := by decide +kernel

private def box12134_2_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram178_run0 0 0 3 10 (-63039195157743) true).map Grid.toRows)
private def box12134_2_gram178_right : Option (Grid 12) := box12134_2_gram178_rightRows.map Grid.ofRows
private theorem box12134_2_gram178_right_eq : splitChild? row12134Orientation.signs box12134_2_gram178_run0 0 0 3 10 (-63039195157743) true = box12134_2_gram178_right := by decide +kernel

private def box12134_2_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram178_left.bind (run row12134Orientation.signs 4 0xa073708187a3a983))).map Grid.toRows)
private def box12134_2_gram179_run0 : Option (Grid 12) := box12134_2_gram179_run0Rows.map Grid.ofRows
private theorem box12134_2_gram179_run0_eq : (box12134_2_gram178_left.bind (run row12134Orientation.signs 4 0xa073708187a3a983)) = box12134_2_gram179_run0 := by decide +kernel

private theorem box12134_2_gram179_run : box12134_2_gram178_left.bind (run row12134Orientation.signs 4 0xa073708187a3a983) = box12134_2_gram179_run0 :=
  box12134_2_gram179_run0_eq

private def box12134_2_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram179_run0 0 0 9 10 (153984088506578) false).map Grid.toRows)
private def box12134_2_gram179_left : Option (Grid 12) := box12134_2_gram179_leftRows.map Grid.ofRows
private theorem box12134_2_gram179_left_eq : splitChild? row12134Orientation.signs box12134_2_gram179_run0 0 0 9 10 (153984088506578) false = box12134_2_gram179_left := by decide +kernel

private def box12134_2_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram179_run0 0 0 9 10 (153984088506578) true).map Grid.toRows)
private def box12134_2_gram179_right : Option (Grid 12) := box12134_2_gram179_rightRows.map Grid.ofRows
private theorem box12134_2_gram179_right_eq : splitChild? row12134Orientation.signs box12134_2_gram179_run0 0 0 9 10 (153984088506578) true = box12134_2_gram179_right := by decide +kernel

private theorem box12134_2_gram180_run : box12134_2_gram179_left.bind (run row12134Orientation.signs 0 0x0) = box12134_2_gram179_left :=
  run_from_zero row12134Orientation.signs 0 box12134_2_gram179_left

private def box12134_2_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram179_left 0 0 3 9 (181253358242383) false).map Grid.toRows)
private def box12134_2_gram180_left : Option (Grid 12) := box12134_2_gram180_leftRows.map Grid.ofRows
private theorem box12134_2_gram180_left_eq : splitChild? row12134Orientation.signs box12134_2_gram179_left 0 0 3 9 (181253358242383) false = box12134_2_gram180_left := by decide +kernel

private def box12134_2_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram179_left 0 0 3 9 (181253358242383) true).map Grid.toRows)
private def box12134_2_gram180_right : Option (Grid 12) := box12134_2_gram180_rightRows.map Grid.ofRows
private theorem box12134_2_gram180_right_eq : splitChild? row12134Orientation.signs box12134_2_gram179_left 0 0 3 9 (181253358242383) true = box12134_2_gram180_right := by decide +kernel

private def box12134_2_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram180_left.bind (run row12134Orientation.signs 6 0x30414398847187a3a8938193))).map Grid.toRows)
private def box12134_2_gram181_run0 : Option (Grid 12) := box12134_2_gram181_run0Rows.map Grid.ofRows
private theorem box12134_2_gram181_run0_eq : (box12134_2_gram180_left.bind (run row12134Orientation.signs 6 0x30414398847187a3a8938193)) = box12134_2_gram181_run0 := by decide +kernel

private theorem box12134_2_gram181_run : box12134_2_gram180_left.bind (run row12134Orientation.signs 6 0x30414398847187a3a8938193) = box12134_2_gram181_run0 :=
  box12134_2_gram181_run0_eq

def box12134_2_gram181 : Tree 12 := .close 6 0x30414398847187a3a8938193
private theorem box12134_2_gram181_checked : box12134_2_gram181.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram180_left = true :=
  Tree.checkToFrom_close_eq box12134_2_gram181_run (by decide +kernel)

private def box12134_2_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram180_right.bind (run row12134Orientation.signs 11 0x87a1a8718731a810a19487a3a8938193a09391839031))).map Grid.toRows)
private def box12134_2_gram182_run0 : Option (Grid 12) := box12134_2_gram182_run0Rows.map Grid.ofRows
private theorem box12134_2_gram182_run0_eq : (box12134_2_gram180_right.bind (run row12134Orientation.signs 11 0x87a1a8718731a810a19487a3a8938193a09391839031)) = box12134_2_gram182_run0 := by decide +kernel

private theorem box12134_2_gram182_run : box12134_2_gram180_right.bind (run row12134Orientation.signs 11 0x87a1a8718731a810a19487a3a8938193a09391839031) = box12134_2_gram182_run0 :=
  box12134_2_gram182_run0_eq

def box12134_2_gram182 : Tree 12 := .close 11 0x87a1a8718731a810a19487a3a8938193a09391839031
private theorem box12134_2_gram182_checked : box12134_2_gram182.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram180_right = true :=
  Tree.checkToFrom_close_eq box12134_2_gram182_run (by decide +kernel)

def box12134_2_gram180 : Tree 12 := .split 0 0x0 3 9 (181253358242383) box12134_2_gram181 box12134_2_gram182
private theorem box12134_2_gram180_checked : box12134_2_gram180.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram179_left = true :=
  Tree.checkToFrom_split_eq box12134_2_gram180_run box12134_2_gram180_left_eq box12134_2_gram180_right_eq box12134_2_gram181_checked box12134_2_gram182_checked

private def box12134_2_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram179_right.bind (run row12134Orientation.signs 18 0xa583a873a85387a187919731a8b953a9539881a7a89597a491a4a19487a395a391a3a893))).map Grid.toRows)
private def box12134_2_gram183_run0 : Option (Grid 12) := box12134_2_gram183_run0Rows.map Grid.ofRows
private theorem box12134_2_gram183_run0_eq : (box12134_2_gram179_right.bind (run row12134Orientation.signs 18 0xa583a873a85387a187919731a8b953a9539881a7a89597a491a4a19487a395a391a3a893)) = box12134_2_gram183_run0 := by decide +kernel

private theorem box12134_2_gram183_run : box12134_2_gram179_right.bind (run row12134Orientation.signs 18 0xa583a873a85387a187919731a8b953a9539881a7a89597a491a4a19487a395a391a3a893) = box12134_2_gram183_run0 :=
  box12134_2_gram183_run0_eq

def box12134_2_gram183 : Tree 12 := .close 18 0xa583a873a85387a187919731a8b953a9539881a7a89597a491a4a19487a395a391a3a893
private theorem box12134_2_gram183_checked : box12134_2_gram183.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram179_right = true :=
  Tree.checkToFrom_close_eq box12134_2_gram183_run (by decide +kernel)

def box12134_2_gram179 : Tree 12 := .split 4 0xa073708187a3a983 9 10 (153984088506578) box12134_2_gram180 box12134_2_gram183
private theorem box12134_2_gram179_checked : box12134_2_gram179.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram178_left = true :=
  Tree.checkToFrom_split_eq box12134_2_gram179_run box12134_2_gram179_left_eq box12134_2_gram179_right_eq box12134_2_gram180_checked box12134_2_gram183_checked

private def box12134_2_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram178_right.bind (run row12134Orientation.signs 2 0x87a3a073))).map Grid.toRows)
private def box12134_2_gram184_run0 : Option (Grid 12) := box12134_2_gram184_run0Rows.map Grid.ofRows
private theorem box12134_2_gram184_run0_eq : (box12134_2_gram178_right.bind (run row12134Orientation.signs 2 0x87a3a073)) = box12134_2_gram184_run0 := by decide +kernel

private theorem box12134_2_gram184_run : box12134_2_gram178_right.bind (run row12134Orientation.signs 2 0x87a3a073) = box12134_2_gram184_run0 :=
  box12134_2_gram184_run0_eq

private def box12134_2_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram184_run0 0 0 9 10 (157610525625455) false).map Grid.toRows)
private def box12134_2_gram184_left : Option (Grid 12) := box12134_2_gram184_leftRows.map Grid.ofRows
private theorem box12134_2_gram184_left_eq : splitChild? row12134Orientation.signs box12134_2_gram184_run0 0 0 9 10 (157610525625455) false = box12134_2_gram184_left := by decide +kernel

private def box12134_2_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram184_run0 0 0 9 10 (157610525625455) true).map Grid.toRows)
private def box12134_2_gram184_right : Option (Grid 12) := box12134_2_gram184_rightRows.map Grid.ofRows
private theorem box12134_2_gram184_right_eq : splitChild? row12134Orientation.signs box12134_2_gram184_run0 0 0 9 10 (157610525625455) true = box12134_2_gram184_right := by decide +kernel

private theorem box12134_2_gram185_run : box12134_2_gram184_left.bind (run row12134Orientation.signs 0 0x0) = box12134_2_gram184_left :=
  run_from_zero row12134Orientation.signs 0 box12134_2_gram184_left

private def box12134_2_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram184_left 0 0 3 9 (181253358242383) false).map Grid.toRows)
private def box12134_2_gram185_left : Option (Grid 12) := box12134_2_gram185_leftRows.map Grid.ofRows
private theorem box12134_2_gram185_left_eq : splitChild? row12134Orientation.signs box12134_2_gram184_left 0 0 3 9 (181253358242383) false = box12134_2_gram185_left := by decide +kernel

private def box12134_2_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram184_left 0 0 3 9 (181253358242383) true).map Grid.toRows)
private def box12134_2_gram185_right : Option (Grid 12) := box12134_2_gram185_rightRows.map Grid.ofRows
private theorem box12134_2_gram185_right_eq : splitChild? row12134Orientation.signs box12134_2_gram184_left 0 0 3 9 (181253358242383) true = box12134_2_gram185_right := by decide +kernel

private def box12134_2_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram185_left.bind (run row12134Orientation.signs 10 0x3041439191749783879197419174819397839183))).map Grid.toRows)
private def box12134_2_gram186_run0 : Option (Grid 12) := box12134_2_gram186_run0Rows.map Grid.ofRows
private theorem box12134_2_gram186_run0_eq : (box12134_2_gram185_left.bind (run row12134Orientation.signs 10 0x3041439191749783879197419174819397839183)) = box12134_2_gram186_run0 := by decide +kernel

private theorem box12134_2_gram186_run : box12134_2_gram185_left.bind (run row12134Orientation.signs 10 0x3041439191749783879197419174819397839183) = box12134_2_gram186_run0 :=
  box12134_2_gram186_run0_eq

def box12134_2_gram186 : Tree 12 := .close 10 0x3041439191749783879197419174819397839183
private theorem box12134_2_gram186_checked : box12134_2_gram186.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram185_left = true :=
  Tree.checkToFrom_close_eq box12134_2_gram186_run (by decide +kernel)

private def box12134_2_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram185_right.bind (run row12134Orientation.signs 8 0x30a1a031a0939031a194917497839183))).map Grid.toRows)
private def box12134_2_gram187_run0 : Option (Grid 12) := box12134_2_gram187_run0Rows.map Grid.ofRows
private theorem box12134_2_gram187_run0_eq : (box12134_2_gram185_right.bind (run row12134Orientation.signs 8 0x30a1a031a0939031a194917497839183)) = box12134_2_gram187_run0 := by decide +kernel

private theorem box12134_2_gram187_run : box12134_2_gram185_right.bind (run row12134Orientation.signs 8 0x30a1a031a0939031a194917497839183) = box12134_2_gram187_run0 :=
  box12134_2_gram187_run0_eq

def box12134_2_gram187 : Tree 12 := .close 8 0x30a1a031a0939031a194917497839183
private theorem box12134_2_gram187_checked : box12134_2_gram187.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram185_right = true :=
  Tree.checkToFrom_close_eq box12134_2_gram187_run (by decide +kernel)

def box12134_2_gram185 : Tree 12 := .split 0 0x0 3 9 (181253358242383) box12134_2_gram186 box12134_2_gram187
private theorem box12134_2_gram185_checked : box12134_2_gram185.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram184_left = true :=
  Tree.checkToFrom_split_eq box12134_2_gram185_run box12134_2_gram185_left_eq box12134_2_gram185_right_eq box12134_2_gram186_checked box12134_2_gram187_checked

private def box12134_2_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram184_right.bind (run row12134Orientation.signs 15 0xa310a081a871a04187314031a194917481a343919731a8b997a491a4a194))).map Grid.toRows)
private def box12134_2_gram188_run0 : Option (Grid 12) := box12134_2_gram188_run0Rows.map Grid.ofRows
private theorem box12134_2_gram188_run0_eq : (box12134_2_gram184_right.bind (run row12134Orientation.signs 15 0xa310a081a871a04187314031a194917481a343919731a8b997a491a4a194)) = box12134_2_gram188_run0 := by decide +kernel

private theorem box12134_2_gram188_run : box12134_2_gram184_right.bind (run row12134Orientation.signs 15 0xa310a081a871a04187314031a194917481a343919731a8b997a491a4a194) = box12134_2_gram188_run0 :=
  box12134_2_gram188_run0_eq

def box12134_2_gram188 : Tree 12 := .close 15 0xa310a081a871a04187314031a194917481a343919731a8b997a491a4a194
private theorem box12134_2_gram188_checked : box12134_2_gram188.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram184_right = true :=
  Tree.checkToFrom_close_eq box12134_2_gram188_run (by decide +kernel)

def box12134_2_gram184 : Tree 12 := .split 2 0x87a3a073 9 10 (157610525625455) box12134_2_gram185 box12134_2_gram188
private theorem box12134_2_gram184_checked : box12134_2_gram184.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram178_right = true :=
  Tree.checkToFrom_split_eq box12134_2_gram184_run box12134_2_gram184_left_eq box12134_2_gram184_right_eq box12134_2_gram185_checked box12134_2_gram188_checked

def box12134_2_gram178 : Tree 12 := .split 3 0x539881939183 3 10 (-63039195157743) box12134_2_gram179 box12134_2_gram184
private theorem box12134_2_gram178_checked : box12134_2_gram178.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram160_right = true :=
  Tree.checkToFrom_split_eq box12134_2_gram178_run box12134_2_gram178_left_eq box12134_2_gram178_right_eq box12134_2_gram179_checked box12134_2_gram184_checked

def box12134_2_gram160 : Tree 12 := .split 2 0x91a4a894 3 9 (157610525625455) box12134_2_gram161 box12134_2_gram178
private theorem box12134_2_gram160_checked : box12134_2_gram160.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram122_right = true :=
  Tree.checkToFrom_split_eq box12134_2_gram160_run box12134_2_gram160_left_eq box12134_2_gram160_right_eq box12134_2_gram161_checked box12134_2_gram178_checked

def box12134_2_gram122 : Tree 12 := .split 0 0x0 9 10 (110324860391599) box12134_2_gram123 box12134_2_gram160
theorem box12134_2_gram122_checked : box12134_2_gram122.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram88_right = true :=
  Tree.checkToFrom_split_eq box12134_2_gram122_run box12134_2_gram122_left_eq box12134_2_gram122_right_eq box12134_2_gram123_checked box12134_2_gram160_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
