module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

/-! # Gram checks for row 27686 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_30_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram126_left.bind (run row27686Orientation.signs 1 0x75a3))).map Grid.toRows)
private def box27686_30_gram127_run0 : Option (Grid 12) := box27686_30_gram127_run0Rows.map Grid.ofRows
private theorem box27686_30_gram127_run0_eq : (box27686_30_gram126_left.bind (run row27686Orientation.signs 1 0x75a3)) = box27686_30_gram127_run0 := by decide +kernel

private theorem box27686_30_gram127_run : box27686_30_gram126_left.bind (run row27686Orientation.signs 1 0x75a3) = box27686_30_gram127_run0 :=
  box27686_30_gram127_run0_eq

private def box27686_30_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram127_run0 0 0 1 7 (-164604697760380) false).map Grid.toRows)
private def box27686_30_gram127_left : Option (Grid 12) := box27686_30_gram127_leftRows.map Grid.ofRows
private theorem box27686_30_gram127_left_eq : splitChild? row27686Orientation.signs box27686_30_gram127_run0 0 0 1 7 (-164604697760380) false = box27686_30_gram127_left := by decide +kernel

private def box27686_30_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram127_run0 0 0 1 7 (-164604697760380) true).map Grid.toRows)
private def box27686_30_gram127_right : Option (Grid 12) := box27686_30_gram127_rightRows.map Grid.ofRows
private theorem box27686_30_gram127_right_eq : splitChild? row27686Orientation.signs box27686_30_gram127_run0 0 0 1 7 (-164604697760380) true = box27686_30_gram127_right := by decide +kernel

private def box27686_30_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram127_left.bind (run row27686Orientation.signs 32 0x73a88793734173219870217097407130321087a380a39073a371327140717341a04173217021a4702170713073103210a0737341a041702143702170713073104391a471702191702170974071307041))).map Grid.toRows)
private def box27686_30_gram128_run0 : Option (Grid 12) := box27686_30_gram128_run0Rows.map Grid.ofRows
private theorem box27686_30_gram128_run0_eq : (box27686_30_gram127_left.bind (run row27686Orientation.signs 32 0x73a88793734173219870217097407130321087a380a39073a371327140717341a04173217021a4702170713073103210a0737341a041702143702170713073104391a471702191702170974071307041)) = box27686_30_gram128_run0 := by decide +kernel

private def box27686_30_gram128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram128_run0.bind (run row27686Orientation.signs 8 0x73a88793734173219870217097407130))).map Grid.toRows)
private def box27686_30_gram128_run32 : Option (Grid 12) := box27686_30_gram128_run32Rows.map Grid.ofRows
private theorem box27686_30_gram128_run32_eq : (box27686_30_gram128_run0.bind (run row27686Orientation.signs 8 0x73a88793734173219870217097407130)) = box27686_30_gram128_run32 := by decide +kernel

private theorem box27686_30_gram128_run : box27686_30_gram127_left.bind (run row27686Orientation.signs 40 0x73a88793734173219870217097407130321087a380a39073a371327140717341a04173217021a4702170713073103210a0737341a041702143702170713073104391a471702191702170974071307041) = box27686_30_gram128_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x73a88793734173219870217097407130321087a380a39073a371327140717341a04173217021a4702170713073103210a0737341a041702143702170713073104391a471702191702170974071307041 box27686_30_gram128_run0_eq (box27686_30_gram128_run32_eq)

def box27686_30_gram128 : Tree 12 := .close 40 0x73a88793734173219870217097407130321087a380a39073a371327140717341a04173217021a4702170713073103210a0737341a041702143702170713073104391a471702191702170974071307041
private theorem box27686_30_gram128_checked : box27686_30_gram128.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram127_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram128_run (by decide +kernel)

private theorem box27686_30_gram129_run : box27686_30_gram127_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram127_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram127_right

private def box27686_30_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram127_right 0 0 1 10 (164604697760379) false).map Grid.toRows)
private def box27686_30_gram129_left : Option (Grid 12) := box27686_30_gram129_leftRows.map Grid.ofRows
private theorem box27686_30_gram129_left_eq : splitChild? row27686Orientation.signs box27686_30_gram127_right 0 0 1 10 (164604697760379) false = box27686_30_gram129_left := by decide +kernel

private def box27686_30_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram127_right 0 0 1 10 (164604697760379) true).map Grid.toRows)
private def box27686_30_gram129_right : Option (Grid 12) := box27686_30_gram129_rightRows.map Grid.ofRows
private theorem box27686_30_gram129_right_eq : splitChild? row27686Orientation.signs box27686_30_gram127_right 0 0 1 10 (164604697760379) true = box27686_30_gram129_right := by decide +kernel

private def box27686_30_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram129_left.bind (run row27686Orientation.signs 3 0x75a154a1a471))).map Grid.toRows)
private def box27686_30_gram130_run0 : Option (Grid 12) := box27686_30_gram130_run0Rows.map Grid.ofRows
private theorem box27686_30_gram130_run0_eq : (box27686_30_gram129_left.bind (run row27686Orientation.signs 3 0x75a154a1a471)) = box27686_30_gram130_run0 := by decide +kernel

private theorem box27686_30_gram130_run : box27686_30_gram129_left.bind (run row27686Orientation.signs 3 0x75a154a1a471) = box27686_30_gram130_run0 :=
  box27686_30_gram130_run0_eq

private def box27686_30_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram130_run0 0 0 3 7 (-48581038289651) false).map Grid.toRows)
private def box27686_30_gram130_left : Option (Grid 12) := box27686_30_gram130_leftRows.map Grid.ofRows
private theorem box27686_30_gram130_left_eq : splitChild? row27686Orientation.signs box27686_30_gram130_run0 0 0 3 7 (-48581038289651) false = box27686_30_gram130_left := by decide +kernel

private def box27686_30_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram130_run0 0 0 3 7 (-48581038289651) true).map Grid.toRows)
private def box27686_30_gram130_right : Option (Grid 12) := box27686_30_gram130_rightRows.map Grid.ofRows
private theorem box27686_30_gram130_right_eq : splitChild? row27686Orientation.signs box27686_30_gram130_run0 0 0 3 7 (-48581038289651) true = box27686_30_gram130_right := by decide +kernel

private def box27686_30_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram130_left.bind (run row27686Orientation.signs 3 0x4371437575a3))).map Grid.toRows)
private def box27686_30_gram131_run0 : Option (Grid 12) := box27686_30_gram131_run0Rows.map Grid.ofRows
private theorem box27686_30_gram131_run0_eq : (box27686_30_gram130_left.bind (run row27686Orientation.signs 3 0x4371437575a3)) = box27686_30_gram131_run0 := by decide +kernel

private theorem box27686_30_gram131_run : box27686_30_gram130_left.bind (run row27686Orientation.signs 3 0x4371437575a3) = box27686_30_gram131_run0 :=
  box27686_30_gram131_run0_eq

private def box27686_30_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram131_run0 0 0 1 7 (-142149976792584) false).map Grid.toRows)
private def box27686_30_gram131_left : Option (Grid 12) := box27686_30_gram131_leftRows.map Grid.ofRows
private theorem box27686_30_gram131_left_eq : splitChild? row27686Orientation.signs box27686_30_gram131_run0 0 0 1 7 (-142149976792584) false = box27686_30_gram131_left := by decide +kernel

private def box27686_30_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram131_run0 0 0 1 7 (-142149976792584) true).map Grid.toRows)
private def box27686_30_gram131_right : Option (Grid 12) := box27686_30_gram131_rightRows.map Grid.ofRows
private theorem box27686_30_gram131_right_eq : splitChild? row27686Orientation.signs box27686_30_gram131_run0 0 0 1 7 (-142149976792584) true = box27686_30_gram131_right := by decide +kernel

private def box27686_30_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram131_left.bind (run row27686Orientation.signs 3 0x417343717341))).map Grid.toRows)
private def box27686_30_gram132_run0 : Option (Grid 12) := box27686_30_gram132_run0Rows.map Grid.ofRows
private theorem box27686_30_gram132_run0_eq : (box27686_30_gram131_left.bind (run row27686Orientation.signs 3 0x417343717341)) = box27686_30_gram132_run0 := by decide +kernel

private theorem box27686_30_gram132_run : box27686_30_gram131_left.bind (run row27686Orientation.signs 3 0x417343717341) = box27686_30_gram132_run0 :=
  box27686_30_gram132_run0_eq

def box27686_30_gram132 : Tree 12 := .close 3 0x417343717341
private theorem box27686_30_gram132_checked : box27686_30_gram132.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram131_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram132_run (by decide +kernel)

private def box27686_30_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram131_right.bind (run row27686Orientation.signs 2 0x71434371))).map Grid.toRows)
private def box27686_30_gram133_run0 : Option (Grid 12) := box27686_30_gram133_run0Rows.map Grid.ofRows
private theorem box27686_30_gram133_run0_eq : (box27686_30_gram131_right.bind (run row27686Orientation.signs 2 0x71434371)) = box27686_30_gram133_run0 := by decide +kernel

private theorem box27686_30_gram133_run : box27686_30_gram131_right.bind (run row27686Orientation.signs 2 0x71434371) = box27686_30_gram133_run0 :=
  box27686_30_gram133_run0_eq

def box27686_30_gram133 : Tree 12 := .close 2 0x71434371
private theorem box27686_30_gram133_checked : box27686_30_gram133.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram131_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram133_run (by decide +kernel)

def box27686_30_gram131 : Tree 12 := .split 3 0x4371437575a3 1 7 (-142149976792584) box27686_30_gram132 box27686_30_gram133
private theorem box27686_30_gram131_checked : box27686_30_gram131.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram130_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram131_run box27686_30_gram131_left_eq box27686_30_gram131_right_eq box27686_30_gram132_checked box27686_30_gram133_checked

private def box27686_30_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram130_right.bind (run row27686Orientation.signs 1 0x4375))).map Grid.toRows)
private def box27686_30_gram134_run0 : Option (Grid 12) := box27686_30_gram134_run0Rows.map Grid.ofRows
private theorem box27686_30_gram134_run0_eq : (box27686_30_gram130_right.bind (run row27686Orientation.signs 1 0x4375)) = box27686_30_gram134_run0 := by decide +kernel

private theorem box27686_30_gram134_run : box27686_30_gram130_right.bind (run row27686Orientation.signs 1 0x4375) = box27686_30_gram134_run0 :=
  box27686_30_gram134_run0_eq

private def box27686_30_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram134_run0 0 0 1 7 (-142149976792584) false).map Grid.toRows)
private def box27686_30_gram134_left : Option (Grid 12) := box27686_30_gram134_leftRows.map Grid.ofRows
private theorem box27686_30_gram134_left_eq : splitChild? row27686Orientation.signs box27686_30_gram134_run0 0 0 1 7 (-142149976792584) false = box27686_30_gram134_left := by decide +kernel

private def box27686_30_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram134_run0 0 0 1 7 (-142149976792584) true).map Grid.toRows)
private def box27686_30_gram134_right : Option (Grid 12) := box27686_30_gram134_rightRows.map Grid.ofRows
private theorem box27686_30_gram134_right_eq : splitChild? row27686Orientation.signs box27686_30_gram134_run0 0 0 1 7 (-142149976792584) true = box27686_30_gram134_right := by decide +kernel

private def box27686_30_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram134_left.bind (run row27686Orientation.signs 7 0x40319740a974a471437197417031))).map Grid.toRows)
private def box27686_30_gram135_run0 : Option (Grid 12) := box27686_30_gram135_run0Rows.map Grid.ofRows
private theorem box27686_30_gram135_run0_eq : (box27686_30_gram134_left.bind (run row27686Orientation.signs 7 0x40319740a974a471437197417031)) = box27686_30_gram135_run0 := by decide +kernel

private theorem box27686_30_gram135_run : box27686_30_gram134_left.bind (run row27686Orientation.signs 7 0x40319740a974a471437197417031) = box27686_30_gram135_run0 :=
  box27686_30_gram135_run0_eq

private def box27686_30_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram135_run0 0 0 1 10 (142149976792583) false).map Grid.toRows)
private def box27686_30_gram135_left : Option (Grid 12) := box27686_30_gram135_leftRows.map Grid.ofRows
private theorem box27686_30_gram135_left_eq : splitChild? row27686Orientation.signs box27686_30_gram135_run0 0 0 1 10 (142149976792583) false = box27686_30_gram135_left := by decide +kernel

private def box27686_30_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram135_run0 0 0 1 10 (142149976792583) true).map Grid.toRows)
private def box27686_30_gram135_right : Option (Grid 12) := box27686_30_gram135_rightRows.map Grid.ofRows
private theorem box27686_30_gram135_right_eq : splitChild? row27686Orientation.signs box27686_30_gram135_run0 0 0 1 10 (142149976792583) true = box27686_30_gram135_right := by decide +kernel

private def box27686_30_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram135_left.bind (run row27686Orientation.signs 2 0xa041a471))).map Grid.toRows)
private def box27686_30_gram136_run0 : Option (Grid 12) := box27686_30_gram136_run0Rows.map Grid.ofRows
private theorem box27686_30_gram136_run0_eq : (box27686_30_gram135_left.bind (run row27686Orientation.signs 2 0xa041a471)) = box27686_30_gram136_run0 := by decide +kernel

private theorem box27686_30_gram136_run : box27686_30_gram135_left.bind (run row27686Orientation.signs 2 0xa041a471) = box27686_30_gram136_run0 :=
  box27686_30_gram136_run0_eq

private def box27686_30_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram136_run0 0 0 3 7 (-36849439290305) false).map Grid.toRows)
private def box27686_30_gram136_left : Option (Grid 12) := box27686_30_gram136_leftRows.map Grid.ofRows
private theorem box27686_30_gram136_left_eq : splitChild? row27686Orientation.signs box27686_30_gram136_run0 0 0 3 7 (-36849439290305) false = box27686_30_gram136_left := by decide +kernel

private def box27686_30_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram136_run0 0 0 3 7 (-36849439290305) true).map Grid.toRows)
private def box27686_30_gram136_right : Option (Grid 12) := box27686_30_gram136_rightRows.map Grid.ofRows
private theorem box27686_30_gram136_right_eq : splitChild? row27686Orientation.signs box27686_30_gram136_run0 0 0 3 7 (-36849439290305) true = box27686_30_gram136_right := by decide +kernel

private def box27686_30_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram136_left.bind (run row27686Orientation.signs 2 0x40314371))).map Grid.toRows)
private def box27686_30_gram137_run0 : Option (Grid 12) := box27686_30_gram137_run0Rows.map Grid.ofRows
private theorem box27686_30_gram137_run0_eq : (box27686_30_gram136_left.bind (run row27686Orientation.signs 2 0x40314371)) = box27686_30_gram137_run0 := by decide +kernel

private theorem box27686_30_gram137_run : box27686_30_gram136_left.bind (run row27686Orientation.signs 2 0x40314371) = box27686_30_gram137_run0 :=
  box27686_30_gram137_run0_eq

private def box27686_30_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram137_run0 0 0 1 7 (-153377337276482) false).map Grid.toRows)
private def box27686_30_gram137_left : Option (Grid 12) := box27686_30_gram137_leftRows.map Grid.ofRows
private theorem box27686_30_gram137_left_eq : splitChild? row27686Orientation.signs box27686_30_gram137_run0 0 0 1 7 (-153377337276482) false = box27686_30_gram137_left := by decide +kernel

private def box27686_30_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram137_run0 0 0 1 7 (-153377337276482) true).map Grid.toRows)
private def box27686_30_gram137_right : Option (Grid 12) := box27686_30_gram137_rightRows.map Grid.ofRows
private theorem box27686_30_gram137_right_eq : splitChild? row27686Orientation.signs box27686_30_gram137_run0 0 0 1 7 (-153377337276482) true = box27686_30_gram137_right := by decide +kernel

private def box27686_30_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram137_left.bind (run row27686Orientation.signs 8 0x73a887939870974087a380a3a3717031))).map Grid.toRows)
private def box27686_30_gram138_run0 : Option (Grid 12) := box27686_30_gram138_run0Rows.map Grid.ofRows
private theorem box27686_30_gram138_run0_eq : (box27686_30_gram137_left.bind (run row27686Orientation.signs 8 0x73a887939870974087a380a3a3717031)) = box27686_30_gram138_run0 := by decide +kernel

private theorem box27686_30_gram138_run : box27686_30_gram137_left.bind (run row27686Orientation.signs 8 0x73a887939870974087a380a3a3717031) = box27686_30_gram138_run0 :=
  box27686_30_gram138_run0_eq

def box27686_30_gram138 : Tree 12 := .close 8 0x73a887939870974087a380a3a3717031
private theorem box27686_30_gram138_checked : box27686_30_gram138.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram137_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram138_run (by decide +kernel)

private def box27686_30_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram137_right.bind (run row27686Orientation.signs 10 0x73a887939870974087a380a39073a37173417031))).map Grid.toRows)
private def box27686_30_gram139_run0 : Option (Grid 12) := box27686_30_gram139_run0Rows.map Grid.ofRows
private theorem box27686_30_gram139_run0_eq : (box27686_30_gram137_right.bind (run row27686Orientation.signs 10 0x73a887939870974087a380a39073a37173417031)) = box27686_30_gram139_run0 := by decide +kernel

private theorem box27686_30_gram139_run : box27686_30_gram137_right.bind (run row27686Orientation.signs 10 0x73a887939870974087a380a39073a37173417031) = box27686_30_gram139_run0 :=
  box27686_30_gram139_run0_eq

def box27686_30_gram139 : Tree 12 := .close 10 0x73a887939870974087a380a39073a37173417031
private theorem box27686_30_gram139_checked : box27686_30_gram139.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram137_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram139_run (by decide +kernel)

def box27686_30_gram137 : Tree 12 := .split 2 0x40314371 1 7 (-153377337276482) box27686_30_gram138 box27686_30_gram139
private theorem box27686_30_gram137_checked : box27686_30_gram137.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram136_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram137_run box27686_30_gram137_left_eq box27686_30_gram137_right_eq box27686_30_gram138_checked box27686_30_gram139_checked

private def box27686_30_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram136_right.bind (run row27686Orientation.signs 2 0x80919173))).map Grid.toRows)
private def box27686_30_gram140_run0 : Option (Grid 12) := box27686_30_gram140_run0Rows.map Grid.ofRows
private theorem box27686_30_gram140_run0_eq : (box27686_30_gram136_right.bind (run row27686Orientation.signs 2 0x80919173)) = box27686_30_gram140_run0 := by decide +kernel

private theorem box27686_30_gram140_run : box27686_30_gram136_right.bind (run row27686Orientation.signs 2 0x80919173) = box27686_30_gram140_run0 :=
  box27686_30_gram140_run0_eq

private def box27686_30_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram140_run0 0 0 1 7 (-153377337276482) false).map Grid.toRows)
private def box27686_30_gram140_left : Option (Grid 12) := box27686_30_gram140_leftRows.map Grid.ofRows
private theorem box27686_30_gram140_left_eq : splitChild? row27686Orientation.signs box27686_30_gram140_run0 0 0 1 7 (-153377337276482) false = box27686_30_gram140_left := by decide +kernel

private def box27686_30_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram140_run0 0 0 1 7 (-153377337276482) true).map Grid.toRows)
private def box27686_30_gram140_right : Option (Grid 12) := box27686_30_gram140_rightRows.map Grid.ofRows
private theorem box27686_30_gram140_right_eq : splitChild? row27686Orientation.signs box27686_30_gram140_run0 0 0 1 7 (-153377337276482) true = box27686_30_gram140_right := by decide +kernel

private def box27686_30_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram140_left.bind (run row27686Orientation.signs 8 0x73a887939870974087a380a3a3717031))).map Grid.toRows)
private def box27686_30_gram141_run0 : Option (Grid 12) := box27686_30_gram141_run0Rows.map Grid.ofRows
private theorem box27686_30_gram141_run0_eq : (box27686_30_gram140_left.bind (run row27686Orientation.signs 8 0x73a887939870974087a380a3a3717031)) = box27686_30_gram141_run0 := by decide +kernel

private theorem box27686_30_gram141_run : box27686_30_gram140_left.bind (run row27686Orientation.signs 8 0x73a887939870974087a380a3a3717031) = box27686_30_gram141_run0 :=
  box27686_30_gram141_run0_eq

def box27686_30_gram141 : Tree 12 := .close 8 0x73a887939870974087a380a3a3717031
private theorem box27686_30_gram141_checked : box27686_30_gram141.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram140_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram141_run (by decide +kernel)

private def box27686_30_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram140_right.bind (run row27686Orientation.signs 13 0x73a88793a371987073a887939870974087a380a39073a3717031))).map Grid.toRows)
private def box27686_30_gram142_run0 : Option (Grid 12) := box27686_30_gram142_run0Rows.map Grid.ofRows
private theorem box27686_30_gram142_run0_eq : (box27686_30_gram140_right.bind (run row27686Orientation.signs 13 0x73a88793a371987073a887939870974087a380a39073a3717031)) = box27686_30_gram142_run0 := by decide +kernel

private theorem box27686_30_gram142_run : box27686_30_gram140_right.bind (run row27686Orientation.signs 13 0x73a88793a371987073a887939870974087a380a39073a3717031) = box27686_30_gram142_run0 :=
  box27686_30_gram142_run0_eq

def box27686_30_gram142 : Tree 12 := .close 13 0x73a88793a371987073a887939870974087a380a39073a3717031
private theorem box27686_30_gram142_checked : box27686_30_gram142.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram140_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram142_run (by decide +kernel)

def box27686_30_gram140 : Tree 12 := .split 2 0x80919173 1 7 (-153377337276482) box27686_30_gram141 box27686_30_gram142
private theorem box27686_30_gram140_checked : box27686_30_gram140.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram136_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram140_run box27686_30_gram140_left_eq box27686_30_gram140_right_eq box27686_30_gram141_checked box27686_30_gram142_checked

def box27686_30_gram136 : Tree 12 := .split 2 0xa041a471 3 7 (-36849439290305) box27686_30_gram137 box27686_30_gram140
private theorem box27686_30_gram136_checked : box27686_30_gram136.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram135_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram136_run box27686_30_gram136_left_eq box27686_30_gram136_right_eq box27686_30_gram137_checked box27686_30_gram140_checked

private def box27686_30_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram135_right.bind (run row27686Orientation.signs 14 0x879380739870879380739870a94087a380a3a051a341a0415041a471))).map Grid.toRows)
private def box27686_30_gram143_run0 : Option (Grid 12) := box27686_30_gram143_run0Rows.map Grid.ofRows
private theorem box27686_30_gram143_run0_eq : (box27686_30_gram135_right.bind (run row27686Orientation.signs 14 0x879380739870879380739870a94087a380a3a051a341a0415041a471)) = box27686_30_gram143_run0 := by decide +kernel

private theorem box27686_30_gram143_run : box27686_30_gram135_right.bind (run row27686Orientation.signs 14 0x879380739870879380739870a94087a380a3a051a341a0415041a471) = box27686_30_gram143_run0 :=
  box27686_30_gram143_run0_eq

private def box27686_30_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram143_run0 0 0 3 7 (-36849439290305) false).map Grid.toRows)
private def box27686_30_gram143_left : Option (Grid 12) := box27686_30_gram143_leftRows.map Grid.ofRows
private theorem box27686_30_gram143_left_eq : splitChild? row27686Orientation.signs box27686_30_gram143_run0 0 0 3 7 (-36849439290305) false = box27686_30_gram143_left := by decide +kernel

private def box27686_30_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram143_run0 0 0 3 7 (-36849439290305) true).map Grid.toRows)
private def box27686_30_gram143_right : Option (Grid 12) := box27686_30_gram143_rightRows.map Grid.ofRows
private theorem box27686_30_gram143_right_eq : splitChild? row27686Orientation.signs box27686_30_gram143_run0 0 0 3 7 (-36849439290305) true = box27686_30_gram143_right := by decide +kernel

private def box27686_30_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram143_left.bind (run row27686Orientation.signs 32 0x73a9a9b8ba93a9739873a397b38797a387a3a973a341a490a9b8b7a8ba81b198b193b398987391739870974087a3879390738073a341403198709740a07343717031))).map Grid.toRows)
private def box27686_30_gram144_run0 : Option (Grid 12) := box27686_30_gram144_run0Rows.map Grid.ofRows
private theorem box27686_30_gram144_run0_eq : (box27686_30_gram143_left.bind (run row27686Orientation.signs 32 0x73a9a9b8ba93a9739873a397b38797a387a3a973a341a490a9b8b7a8ba81b198b193b398987391739870974087a3879390738073a341403198709740a07343717031)) = box27686_30_gram144_run0 := by decide +kernel

private def box27686_30_gram144_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram144_run0.bind (run row27686Orientation.signs 1 0x73a9))).map Grid.toRows)
private def box27686_30_gram144_run32 : Option (Grid 12) := box27686_30_gram144_run32Rows.map Grid.ofRows
private theorem box27686_30_gram144_run32_eq : (box27686_30_gram144_run0.bind (run row27686Orientation.signs 1 0x73a9)) = box27686_30_gram144_run32 := by decide +kernel

private theorem box27686_30_gram144_run : box27686_30_gram143_left.bind (run row27686Orientation.signs 33 0x73a9a9b8ba93a9739873a397b38797a387a3a973a341a490a9b8b7a8ba81b198b193b398987391739870974087a3879390738073a341403198709740a07343717031) = box27686_30_gram144_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x73a9a9b8ba93a9739873a397b38797a387a3a973a341a490a9b8b7a8ba81b198b193b398987391739870974087a3879390738073a341403198709740a07343717031 box27686_30_gram144_run0_eq (box27686_30_gram144_run32_eq)

def box27686_30_gram144 : Tree 12 := .close 33 0x73a9a9b8ba93a9739873a397b38797a387a3a973a341a490a9b8b7a8ba81b198b193b398987391739870974087a3879390738073a341403198709740a07343717031
private theorem box27686_30_gram144_checked : box27686_30_gram144.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram143_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram144_run (by decide +kernel)

private def box27686_30_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram143_right.bind (run row27686Orientation.signs 10 0xb39898739870974087a387939073807370319870))).map Grid.toRows)
private def box27686_30_gram145_run0 : Option (Grid 12) := box27686_30_gram145_run0Rows.map Grid.ofRows
private theorem box27686_30_gram145_run0_eq : (box27686_30_gram143_right.bind (run row27686Orientation.signs 10 0xb39898739870974087a387939073807370319870)) = box27686_30_gram145_run0 := by decide +kernel

private theorem box27686_30_gram145_run : box27686_30_gram143_right.bind (run row27686Orientation.signs 10 0xb39898739870974087a387939073807370319870) = box27686_30_gram145_run0 :=
  box27686_30_gram145_run0_eq

private def box27686_30_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram145_run0 0 0 1 7 (-153377337276482) false).map Grid.toRows)
private def box27686_30_gram145_left : Option (Grid 12) := box27686_30_gram145_leftRows.map Grid.ofRows
private theorem box27686_30_gram145_left_eq : splitChild? row27686Orientation.signs box27686_30_gram145_run0 0 0 1 7 (-153377337276482) false = box27686_30_gram145_left := by decide +kernel

private def box27686_30_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram145_run0 0 0 1 7 (-153377337276482) true).map Grid.toRows)
private def box27686_30_gram145_right : Option (Grid 12) := box27686_30_gram145_rightRows.map Grid.ofRows
private theorem box27686_30_gram145_right_eq : splitChild? row27686Orientation.signs box27686_30_gram145_run0 0 0 1 7 (-153377337276482) true = box27686_30_gram145_right := by decide +kernel

private def box27686_30_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram145_left.bind (run row27686Orientation.signs 14 0x40a9a9b8ba81b198b193a97398739173a041974087a3a471a3717031))).map Grid.toRows)
private def box27686_30_gram146_run0 : Option (Grid 12) := box27686_30_gram146_run0Rows.map Grid.ofRows
private theorem box27686_30_gram146_run0_eq : (box27686_30_gram145_left.bind (run row27686Orientation.signs 14 0x40a9a9b8ba81b198b193a97398739173a041974087a3a471a3717031)) = box27686_30_gram146_run0 := by decide +kernel

private theorem box27686_30_gram146_run : box27686_30_gram145_left.bind (run row27686Orientation.signs 14 0x40a9a9b8ba81b198b193a97398739173a041974087a3a471a3717031) = box27686_30_gram146_run0 :=
  box27686_30_gram146_run0_eq

def box27686_30_gram146 : Tree 12 := .close 14 0x40a9a9b8ba81b198b193a97398739173a041974087a3a471a3717031
private theorem box27686_30_gram146_checked : box27686_30_gram146.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram145_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram146_run (by decide +kernel)

private def box27686_30_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram145_right.bind (run row27686Orientation.signs 23 0x30a7a397a094a0739073703173a9a9b8ba819740b198b193a9739873917381734031974087a3a471a37143717031))).map Grid.toRows)
private def box27686_30_gram147_run0 : Option (Grid 12) := box27686_30_gram147_run0Rows.map Grid.ofRows
private theorem box27686_30_gram147_run0_eq : (box27686_30_gram145_right.bind (run row27686Orientation.signs 23 0x30a7a397a094a0739073703173a9a9b8ba819740b198b193a9739873917381734031974087a3a471a37143717031)) = box27686_30_gram147_run0 := by decide +kernel

private theorem box27686_30_gram147_run : box27686_30_gram145_right.bind (run row27686Orientation.signs 23 0x30a7a397a094a0739073703173a9a9b8ba819740b198b193a9739873917381734031974087a3a471a37143717031) = box27686_30_gram147_run0 :=
  box27686_30_gram147_run0_eq

def box27686_30_gram147 : Tree 12 := .close 23 0x30a7a397a094a0739073703173a9a9b8ba819740b198b193a9739873917381734031974087a3a471a37143717031
private theorem box27686_30_gram147_checked : box27686_30_gram147.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram145_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram147_run (by decide +kernel)

def box27686_30_gram145 : Tree 12 := .split 10 0xb39898739870974087a387939073807370319870 1 7 (-153377337276482) box27686_30_gram146 box27686_30_gram147
private theorem box27686_30_gram145_checked : box27686_30_gram145.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram143_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram145_run box27686_30_gram145_left_eq box27686_30_gram145_right_eq box27686_30_gram146_checked box27686_30_gram147_checked

def box27686_30_gram143 : Tree 12 := .split 14 0x879380739870879380739870a94087a380a3a051a341a0415041a471 3 7 (-36849439290305) box27686_30_gram144 box27686_30_gram145
private theorem box27686_30_gram143_checked : box27686_30_gram143.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram135_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram143_run box27686_30_gram143_left_eq box27686_30_gram143_right_eq box27686_30_gram144_checked box27686_30_gram145_checked

def box27686_30_gram135 : Tree 12 := .split 7 0x40319740a974a471437197417031 1 10 (142149976792583) box27686_30_gram136 box27686_30_gram143
private theorem box27686_30_gram135_checked : box27686_30_gram135.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram134_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram135_run box27686_30_gram135_left_eq box27686_30_gram135_right_eq box27686_30_gram136_checked box27686_30_gram143_checked

private def box27686_30_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram134_right.bind (run row27686Orientation.signs 7 0x9740a94197414031914343717031))).map Grid.toRows)
private def box27686_30_gram148_run0 : Option (Grid 12) := box27686_30_gram148_run0Rows.map Grid.ofRows
private theorem box27686_30_gram148_run0_eq : (box27686_30_gram134_right.bind (run row27686Orientation.signs 7 0x9740a94197414031914343717031)) = box27686_30_gram148_run0 := by decide +kernel

private theorem box27686_30_gram148_run : box27686_30_gram134_right.bind (run row27686Orientation.signs 7 0x9740a94197414031914343717031) = box27686_30_gram148_run0 :=
  box27686_30_gram148_run0_eq

private def box27686_30_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram148_run0 0 0 1 10 (142149976792583) false).map Grid.toRows)
private def box27686_30_gram148_left : Option (Grid 12) := box27686_30_gram148_leftRows.map Grid.ofRows
private theorem box27686_30_gram148_left_eq : splitChild? row27686Orientation.signs box27686_30_gram148_run0 0 0 1 10 (142149976792583) false = box27686_30_gram148_left := by decide +kernel

private def box27686_30_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram148_run0 0 0 1 10 (142149976792583) true).map Grid.toRows)
private def box27686_30_gram148_right : Option (Grid 12) := box27686_30_gram148_rightRows.map Grid.ofRows
private theorem box27686_30_gram148_right_eq : splitChild? row27686Orientation.signs box27686_30_gram148_run0 0 0 1 10 (142149976792583) true = box27686_30_gram148_right := by decide +kernel

private theorem box27686_30_gram149_run : box27686_30_gram148_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram148_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram148_left

private def box27686_30_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram148_left 0 0 3 7 (-36849439290305) false).map Grid.toRows)
private def box27686_30_gram149_left : Option (Grid 12) := box27686_30_gram149_leftRows.map Grid.ofRows
private theorem box27686_30_gram149_left_eq : splitChild? row27686Orientation.signs box27686_30_gram148_left 0 0 3 7 (-36849439290305) false = box27686_30_gram149_left := by decide +kernel

private def box27686_30_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram148_left 0 0 3 7 (-36849439290305) true).map Grid.toRows)
private def box27686_30_gram149_right : Option (Grid 12) := box27686_30_gram149_rightRows.map Grid.ofRows
private theorem box27686_30_gram149_right_eq : splitChild? row27686Orientation.signs box27686_30_gram148_left 0 0 3 7 (-36849439290305) true = box27686_30_gram149_right := by decide +kernel

private theorem box27686_30_gram150_run : box27686_30_gram149_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram149_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram149_left

private def box27686_30_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram149_left 0 0 1 7 (-130922616308686) false).map Grid.toRows)
private def box27686_30_gram150_left : Option (Grid 12) := box27686_30_gram150_leftRows.map Grid.ofRows
private theorem box27686_30_gram150_left_eq : splitChild? row27686Orientation.signs box27686_30_gram149_left 0 0 1 7 (-130922616308686) false = box27686_30_gram150_left := by decide +kernel

private def box27686_30_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram149_left 0 0 1 7 (-130922616308686) true).map Grid.toRows)
private def box27686_30_gram150_right : Option (Grid 12) := box27686_30_gram150_rightRows.map Grid.ofRows
private theorem box27686_30_gram150_right_eq : splitChild? row27686Orientation.signs box27686_30_gram149_left 0 0 1 7 (-130922616308686) true = box27686_30_gram150_right := by decide +kernel

private def box27686_30_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram150_left.bind (run row27686Orientation.signs 10 0x73a8879373a88793987187a39743a37143717341))).map Grid.toRows)
private def box27686_30_gram151_run0 : Option (Grid 12) := box27686_30_gram151_run0Rows.map Grid.ofRows
private theorem box27686_30_gram151_run0_eq : (box27686_30_gram150_left.bind (run row27686Orientation.signs 10 0x73a8879373a88793987187a39743a37143717341)) = box27686_30_gram151_run0 := by decide +kernel

private theorem box27686_30_gram151_run : box27686_30_gram150_left.bind (run row27686Orientation.signs 10 0x73a8879373a88793987187a39743a37143717341) = box27686_30_gram151_run0 :=
  box27686_30_gram151_run0_eq

def box27686_30_gram151 : Tree 12 := .close 10 0x73a8879373a88793987187a39743a37143717341
private theorem box27686_30_gram151_checked : box27686_30_gram151.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram150_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram151_run (by decide +kernel)

private def box27686_30_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram150_right.bind (run row27686Orientation.signs 2 0x41734371))).map Grid.toRows)
private def box27686_30_gram152_run0 : Option (Grid 12) := box27686_30_gram152_run0Rows.map Grid.ofRows
private theorem box27686_30_gram152_run0_eq : (box27686_30_gram150_right.bind (run row27686Orientation.signs 2 0x41734371)) = box27686_30_gram152_run0 := by decide +kernel

private theorem box27686_30_gram152_run : box27686_30_gram150_right.bind (run row27686Orientation.signs 2 0x41734371) = box27686_30_gram152_run0 :=
  box27686_30_gram152_run0_eq

def box27686_30_gram152 : Tree 12 := .close 2 0x41734371
private theorem box27686_30_gram152_checked : box27686_30_gram152.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram150_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram152_run (by decide +kernel)

def box27686_30_gram150 : Tree 12 := .split 0 0x0 1 7 (-130922616308686) box27686_30_gram151 box27686_30_gram152
private theorem box27686_30_gram150_checked : box27686_30_gram150.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram149_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram150_run box27686_30_gram150_left_eq box27686_30_gram150_right_eq box27686_30_gram151_checked box27686_30_gram152_checked

private def box27686_30_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram149_right.bind (run row27686Orientation.signs 2 0x98319173))).map Grid.toRows)
private def box27686_30_gram153_run0 : Option (Grid 12) := box27686_30_gram153_run0Rows.map Grid.ofRows
private theorem box27686_30_gram153_run0_eq : (box27686_30_gram149_right.bind (run row27686Orientation.signs 2 0x98319173)) = box27686_30_gram153_run0 := by decide +kernel

private theorem box27686_30_gram153_run : box27686_30_gram149_right.bind (run row27686Orientation.signs 2 0x98319173) = box27686_30_gram153_run0 :=
  box27686_30_gram153_run0_eq

private def box27686_30_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram153_run0 0 0 1 7 (-130922616308686) false).map Grid.toRows)
private def box27686_30_gram153_left : Option (Grid 12) := box27686_30_gram153_leftRows.map Grid.ofRows
private theorem box27686_30_gram153_left_eq : splitChild? row27686Orientation.signs box27686_30_gram153_run0 0 0 1 7 (-130922616308686) false = box27686_30_gram153_left := by decide +kernel

private def box27686_30_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram153_run0 0 0 1 7 (-130922616308686) true).map Grid.toRows)
private def box27686_30_gram153_right : Option (Grid 12) := box27686_30_gram153_rightRows.map Grid.ofRows
private theorem box27686_30_gram153_right_eq : splitChild? row27686Orientation.signs box27686_30_gram153_run0 0 0 1 7 (-130922616308686) true = box27686_30_gram153_right := by decide +kernel

private def box27686_30_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram153_left.bind (run row27686Orientation.signs 18 0x9840879384939840974080a39073809198718471a041403187a38493a471a37143717031))).map Grid.toRows)
private def box27686_30_gram154_run0 : Option (Grid 12) := box27686_30_gram154_run0Rows.map Grid.ofRows
private theorem box27686_30_gram154_run0_eq : (box27686_30_gram153_left.bind (run row27686Orientation.signs 18 0x9840879384939840974080a39073809198718471a041403187a38493a471a37143717031)) = box27686_30_gram154_run0 := by decide +kernel

private theorem box27686_30_gram154_run : box27686_30_gram153_left.bind (run row27686Orientation.signs 18 0x9840879384939840974080a39073809198718471a041403187a38493a471a37143717031) = box27686_30_gram154_run0 :=
  box27686_30_gram154_run0_eq

private def box27686_30_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram154_run0 0 0 1 10 (130922616308685) false).map Grid.toRows)
private def box27686_30_gram154_left : Option (Grid 12) := box27686_30_gram154_leftRows.map Grid.ofRows
private theorem box27686_30_gram154_left_eq : splitChild? row27686Orientation.signs box27686_30_gram154_run0 0 0 1 10 (130922616308685) false = box27686_30_gram154_left := by decide +kernel

private def box27686_30_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram154_run0 0 0 1 10 (130922616308685) true).map Grid.toRows)
private def box27686_30_gram154_right : Option (Grid 12) := box27686_30_gram154_rightRows.map Grid.ofRows
private theorem box27686_30_gram154_right_eq : splitChild? row27686Orientation.signs box27686_30_gram154_run0 0 0 1 10 (130922616308685) true = box27686_30_gram154_right := by decide +kernel

private def box27686_30_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram154_left.bind (run row27686Orientation.signs 7 0xa09790a4a094a983a083a471a371))).map Grid.toRows)
private def box27686_30_gram155_run0 : Option (Grid 12) := box27686_30_gram155_run0Rows.map Grid.ofRows
private theorem box27686_30_gram155_run0_eq : (box27686_30_gram154_left.bind (run row27686Orientation.signs 7 0xa09790a4a094a983a083a471a371)) = box27686_30_gram155_run0 := by decide +kernel

private theorem box27686_30_gram155_run : box27686_30_gram154_left.bind (run row27686Orientation.signs 7 0xa09790a4a094a983a083a471a371) = box27686_30_gram155_run0 :=
  box27686_30_gram155_run0_eq

def box27686_30_gram155 : Tree 12 := .close 7 0xa09790a4a094a983a083a471a371
private theorem box27686_30_gram155_checked : box27686_30_gram155.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram154_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram155_run (by decide +kernel)

private def box27686_30_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram154_right.bind (run row27686Orientation.signs 10 0x73a88793a371974073a88793703173a8a341a471))).map Grid.toRows)
private def box27686_30_gram156_run0 : Option (Grid 12) := box27686_30_gram156_run0Rows.map Grid.ofRows
private theorem box27686_30_gram156_run0_eq : (box27686_30_gram154_right.bind (run row27686Orientation.signs 10 0x73a88793a371974073a88793703173a8a341a471)) = box27686_30_gram156_run0 := by decide +kernel

private theorem box27686_30_gram156_run : box27686_30_gram154_right.bind (run row27686Orientation.signs 10 0x73a88793a371974073a88793703173a8a341a471) = box27686_30_gram156_run0 :=
  box27686_30_gram156_run0_eq

def box27686_30_gram156 : Tree 12 := .close 10 0x73a88793a371974073a88793703173a8a341a471
private theorem box27686_30_gram156_checked : box27686_30_gram156.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram154_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram156_run (by decide +kernel)

def box27686_30_gram154 : Tree 12 := .split 18 0x9840879384939840974080a39073809198718471a041403187a38493a471a37143717031 1 10 (130922616308685) box27686_30_gram155 box27686_30_gram156
private theorem box27686_30_gram154_checked : box27686_30_gram154.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram153_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram154_run box27686_30_gram154_left_eq box27686_30_gram154_right_eq box27686_30_gram155_checked box27686_30_gram156_checked

private def box27686_30_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram153_right.bind (run row27686Orientation.signs 17 0x879391739840974080a3849398718471a041403187a384938091a471a37143717031))).map Grid.toRows)
private def box27686_30_gram157_run0 : Option (Grid 12) := box27686_30_gram157_run0Rows.map Grid.ofRows
private theorem box27686_30_gram157_run0_eq : (box27686_30_gram153_right.bind (run row27686Orientation.signs 17 0x879391739840974080a3849398718471a041403187a384938091a471a37143717031)) = box27686_30_gram157_run0 := by decide +kernel

private theorem box27686_30_gram157_run : box27686_30_gram153_right.bind (run row27686Orientation.signs 17 0x879391739840974080a3849398718471a041403187a384938091a471a37143717031) = box27686_30_gram157_run0 :=
  box27686_30_gram157_run0_eq

private def box27686_30_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram157_run0 0 0 1 10 (130922616308685) false).map Grid.toRows)
private def box27686_30_gram157_left : Option (Grid 12) := box27686_30_gram157_leftRows.map Grid.ofRows
private theorem box27686_30_gram157_left_eq : splitChild? row27686Orientation.signs box27686_30_gram157_run0 0 0 1 10 (130922616308685) false = box27686_30_gram157_left := by decide +kernel

private def box27686_30_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram157_run0 0 0 1 10 (130922616308685) true).map Grid.toRows)
private def box27686_30_gram157_right : Option (Grid 12) := box27686_30_gram157_rightRows.map Grid.ofRows
private theorem box27686_30_gram157_right_eq : splitChild? row27686Orientation.signs box27686_30_gram157_run0 0 0 1 10 (130922616308685) true = box27686_30_gram157_right := by decide +kernel

private def box27686_30_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram157_left.bind (run row27686Orientation.signs 2 0x73a8a371))).map Grid.toRows)
private def box27686_30_gram158_run0 : Option (Grid 12) := box27686_30_gram158_run0Rows.map Grid.ofRows
private theorem box27686_30_gram158_run0_eq : (box27686_30_gram157_left.bind (run row27686Orientation.signs 2 0x73a8a371)) = box27686_30_gram158_run0 := by decide +kernel

private theorem box27686_30_gram158_run : box27686_30_gram157_left.bind (run row27686Orientation.signs 2 0x73a8a371) = box27686_30_gram158_run0 :=
  box27686_30_gram158_run0_eq

def box27686_30_gram158 : Tree 12 := .close 2 0x73a8a371
private theorem box27686_30_gram158_checked : box27686_30_gram158.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram157_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram158_run (by decide +kernel)

private def box27686_30_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram157_right.bind (run row27686Orientation.signs 32 0xb793b753b3a9a9b8b7a8b375ba93b793b573b375b783b573b3a9a9b8b7a8ba81b781a940b198b19390838091a0515031b398987381735371a341a0415041984087a380a375a154a1a471a371a041))).map Grid.toRows)
private def box27686_30_gram159_run0 : Option (Grid 12) := box27686_30_gram159_run0Rows.map Grid.ofRows
private theorem box27686_30_gram159_run0_eq : (box27686_30_gram157_right.bind (run row27686Orientation.signs 32 0xb793b753b3a9a9b8b7a8b375ba93b793b573b375b783b573b3a9a9b8b7a8ba81b781a940b198b19390838091a0515031b398987381735371a341a0415041984087a380a375a154a1a471a371a041)) = box27686_30_gram159_run0 := by decide +kernel

private def box27686_30_gram159_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram159_run0.bind (run row27686Orientation.signs 7 0xb793b753b3a9a9b8b7a8b375ba93))).map Grid.toRows)
private def box27686_30_gram159_run32 : Option (Grid 12) := box27686_30_gram159_run32Rows.map Grid.ofRows
private theorem box27686_30_gram159_run32_eq : (box27686_30_gram159_run0.bind (run row27686Orientation.signs 7 0xb793b753b3a9a9b8b7a8b375ba93)) = box27686_30_gram159_run32 := by decide +kernel

private theorem box27686_30_gram159_run : box27686_30_gram157_right.bind (run row27686Orientation.signs 39 0xb793b753b3a9a9b8b7a8b375ba93b793b573b375b783b573b3a9a9b8b7a8ba81b781a940b198b19390838091a0515031b398987381735371a341a0415041984087a380a375a154a1a471a371a041) = box27686_30_gram159_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0xb793b753b3a9a9b8b7a8b375ba93b793b573b375b783b573b3a9a9b8b7a8ba81b781a940b198b19390838091a0515031b398987381735371a341a0415041984087a380a375a154a1a471a371a041 box27686_30_gram159_run0_eq (box27686_30_gram159_run32_eq)

def box27686_30_gram159 : Tree 12 := .close 39 0xb793b753b3a9a9b8b7a8b375ba93b793b573b375b783b573b3a9a9b8b7a8ba81b781a940b198b19390838091a0515031b398987381735371a341a0415041984087a380a375a154a1a471a371a041
private theorem box27686_30_gram159_checked : box27686_30_gram159.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram157_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram159_run (by decide +kernel)

def box27686_30_gram157 : Tree 12 := .split 17 0x879391739840974080a3849398718471a041403187a384938091a471a37143717031 1 10 (130922616308685) box27686_30_gram158 box27686_30_gram159
private theorem box27686_30_gram157_checked : box27686_30_gram157.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram153_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram157_run box27686_30_gram157_left_eq box27686_30_gram157_right_eq box27686_30_gram158_checked box27686_30_gram159_checked

def box27686_30_gram153 : Tree 12 := .split 2 0x98319173 1 7 (-130922616308686) box27686_30_gram154 box27686_30_gram157
private theorem box27686_30_gram153_checked : box27686_30_gram153.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram149_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram153_run box27686_30_gram153_left_eq box27686_30_gram153_right_eq box27686_30_gram154_checked box27686_30_gram157_checked

def box27686_30_gram149 : Tree 12 := .split 0 0x0 3 7 (-36849439290305) box27686_30_gram150 box27686_30_gram153
private theorem box27686_30_gram149_checked : box27686_30_gram149.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram148_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram149_run box27686_30_gram149_left_eq box27686_30_gram149_right_eq box27686_30_gram150_checked box27686_30_gram153_checked

private def box27686_30_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram148_right.bind (run row27686Orientation.signs 8 0x981080a38091a341a04175a1a971a471))).map Grid.toRows)
private def box27686_30_gram160_run0 : Option (Grid 12) := box27686_30_gram160_run0Rows.map Grid.ofRows
private theorem box27686_30_gram160_run0_eq : (box27686_30_gram148_right.bind (run row27686Orientation.signs 8 0x981080a38091a341a04175a1a971a471)) = box27686_30_gram160_run0 := by decide +kernel

private theorem box27686_30_gram160_run : box27686_30_gram148_right.bind (run row27686Orientation.signs 8 0x981080a38091a341a04175a1a971a471) = box27686_30_gram160_run0 :=
  box27686_30_gram160_run0_eq

private def box27686_30_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram160_run0 0 0 3 7 (-36849439290305) false).map Grid.toRows)
private def box27686_30_gram160_left : Option (Grid 12) := box27686_30_gram160_leftRows.map Grid.ofRows
private theorem box27686_30_gram160_left_eq : splitChild? row27686Orientation.signs box27686_30_gram160_run0 0 0 3 7 (-36849439290305) false = box27686_30_gram160_left := by decide +kernel

private def box27686_30_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram160_run0 0 0 3 7 (-36849439290305) true).map Grid.toRows)
private def box27686_30_gram160_right : Option (Grid 12) := box27686_30_gram160_rightRows.map Grid.ofRows
private theorem box27686_30_gram160_right_eq : splitChild? row27686Orientation.signs box27686_30_gram160_run0 0 0 3 7 (-36849439290305) true = box27686_30_gram160_right := by decide +kernel

private def box27686_30_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram160_left.bind (run row27686Orientation.signs 17 0xa9b8ba81b198b193b39898739840849380918471981087a3849391739743a3714371))).map Grid.toRows)
private def box27686_30_gram161_run0 : Option (Grid 12) := box27686_30_gram161_run0Rows.map Grid.ofRows
private theorem box27686_30_gram161_run0_eq : (box27686_30_gram160_left.bind (run row27686Orientation.signs 17 0xa9b8ba81b198b193b39898739840849380918471981087a3849391739743a3714371)) = box27686_30_gram161_run0 := by decide +kernel

private theorem box27686_30_gram161_run : box27686_30_gram160_left.bind (run row27686Orientation.signs 17 0xa9b8ba81b198b193b39898739840849380918471981087a3849391739743a3714371) = box27686_30_gram161_run0 :=
  box27686_30_gram161_run0_eq

private def box27686_30_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram161_run0 0 0 1 7 (-130922616308686) false).map Grid.toRows)
private def box27686_30_gram161_left : Option (Grid 12) := box27686_30_gram161_leftRows.map Grid.ofRows
private theorem box27686_30_gram161_left_eq : splitChild? row27686Orientation.signs box27686_30_gram161_run0 0 0 1 7 (-130922616308686) false = box27686_30_gram161_left := by decide +kernel

private def box27686_30_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram161_run0 0 0 1 7 (-130922616308686) true).map Grid.toRows)
private def box27686_30_gram161_right : Option (Grid 12) := box27686_30_gram161_rightRows.map Grid.ofRows
private theorem box27686_30_gram161_right_eq : splitChild? row27686Orientation.signs box27686_30_gram161_run0 0 0 1 7 (-130922616308686) true = box27686_30_gram161_right := by decide +kernel

private def box27686_30_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram161_left.bind (run row27686Orientation.signs 16 0xb873b7535371b3a9a9b8b7a8a39797a38793a9739873974375a1a37143717341))).map Grid.toRows)
private def box27686_30_gram162_run0 : Option (Grid 12) := box27686_30_gram162_run0Rows.map Grid.ofRows
private theorem box27686_30_gram162_run0_eq : (box27686_30_gram161_left.bind (run row27686Orientation.signs 16 0xb873b7535371b3a9a9b8b7a8a39797a38793a9739873974375a1a37143717341)) = box27686_30_gram162_run0 := by decide +kernel

private theorem box27686_30_gram162_run : box27686_30_gram161_left.bind (run row27686Orientation.signs 16 0xb873b7535371b3a9a9b8b7a8a39797a38793a9739873974375a1a37143717341) = box27686_30_gram162_run0 :=
  box27686_30_gram162_run0_eq

def box27686_30_gram162 : Tree 12 := .close 16 0xb873b7535371b3a9a9b8b7a8a39797a38793a9739873974375a1a37143717341
private theorem box27686_30_gram162_checked : box27686_30_gram162.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram161_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram162_run (by decide +kernel)

private def box27686_30_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram161_right.bind (run row27686Orientation.signs 1 0x4173))).map Grid.toRows)
private def box27686_30_gram163_run0 : Option (Grid 12) := box27686_30_gram163_run0Rows.map Grid.ofRows
private theorem box27686_30_gram163_run0_eq : (box27686_30_gram161_right.bind (run row27686Orientation.signs 1 0x4173)) = box27686_30_gram163_run0 := by decide +kernel

private theorem box27686_30_gram163_run : box27686_30_gram161_right.bind (run row27686Orientation.signs 1 0x4173) = box27686_30_gram163_run0 :=
  box27686_30_gram163_run0_eq

def box27686_30_gram163 : Tree 12 := .close 1 0x4173
private theorem box27686_30_gram163_checked : box27686_30_gram163.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram161_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram163_run (by decide +kernel)

def box27686_30_gram161 : Tree 12 := .split 17 0xa9b8ba81b198b193b39898739840849380918471981087a3849391739743a3714371 1 7 (-130922616308686) box27686_30_gram162 box27686_30_gram163
private theorem box27686_30_gram161_checked : box27686_30_gram161.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram160_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram161_run box27686_30_gram161_left_eq box27686_30_gram161_right_eq box27686_30_gram162_checked box27686_30_gram163_checked

private def box27686_30_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram160_right.bind (run row27686Orientation.signs 12 0x87939840974090738091974091408493917387a3a3717031))).map Grid.toRows)
private def box27686_30_gram164_run0 : Option (Grid 12) := box27686_30_gram164_run0Rows.map Grid.ofRows
private theorem box27686_30_gram164_run0_eq : (box27686_30_gram160_right.bind (run row27686Orientation.signs 12 0x87939840974090738091974091408493917387a3a3717031)) = box27686_30_gram164_run0 := by decide +kernel

private theorem box27686_30_gram164_run : box27686_30_gram160_right.bind (run row27686Orientation.signs 12 0x87939840974090738091974091408493917387a3a3717031) = box27686_30_gram164_run0 :=
  box27686_30_gram164_run0_eq

private def box27686_30_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram164_run0 0 0 1 7 (-130922616308686) false).map Grid.toRows)
private def box27686_30_gram164_left : Option (Grid 12) := box27686_30_gram164_leftRows.map Grid.ofRows
private theorem box27686_30_gram164_left_eq : splitChild? row27686Orientation.signs box27686_30_gram164_run0 0 0 1 7 (-130922616308686) false = box27686_30_gram164_left := by decide +kernel

private def box27686_30_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram164_run0 0 0 1 7 (-130922616308686) true).map Grid.toRows)
private def box27686_30_gram164_right : Option (Grid 12) := box27686_30_gram164_rightRows.map Grid.ofRows
private theorem box27686_30_gram164_right_eq : splitChild? row27686Orientation.signs box27686_30_gram164_run0 0 0 1 7 (-130922616308686) true = box27686_30_gram164_right := by decide +kernel

private def box27686_30_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram164_left.bind (run row27686Orientation.signs 32 0xb753b791b397b1a5917497a3b783b573b781b3a9a9b8b7a8ba81b1988793b193a9739873917381739740b3988793987340319840974087a375a18471a37143717031))).map Grid.toRows)
private def box27686_30_gram165_run0 : Option (Grid 12) := box27686_30_gram165_run0Rows.map Grid.ofRows
private theorem box27686_30_gram165_run0_eq : (box27686_30_gram164_left.bind (run row27686Orientation.signs 32 0xb753b791b397b1a5917497a3b783b573b781b3a9a9b8b7a8ba81b1988793b193a9739873917381739740b3988793987340319840974087a375a18471a37143717031)) = box27686_30_gram165_run0 := by decide +kernel

private def box27686_30_gram165_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram165_run0.bind (run row27686Orientation.signs 1 0xb753))).map Grid.toRows)
private def box27686_30_gram165_run32 : Option (Grid 12) := box27686_30_gram165_run32Rows.map Grid.ofRows
private theorem box27686_30_gram165_run32_eq : (box27686_30_gram165_run0.bind (run row27686Orientation.signs 1 0xb753)) = box27686_30_gram165_run32 := by decide +kernel

private theorem box27686_30_gram165_run : box27686_30_gram164_left.bind (run row27686Orientation.signs 33 0xb753b791b397b1a5917497a3b783b573b781b3a9a9b8b7a8ba81b1988793b193a9739873917381739740b3988793987340319840974087a375a18471a37143717031) = box27686_30_gram165_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0xb753b791b397b1a5917497a3b783b573b781b3a9a9b8b7a8ba81b1988793b193a9739873917381739740b3988793987340319840974087a375a18471a37143717031 box27686_30_gram165_run0_eq (box27686_30_gram165_run32_eq)

def box27686_30_gram165 : Tree 12 := .close 33 0xb753b791b397b1a5917497a3b783b573b781b3a9a9b8b7a8ba81b1988793b193a9739873917381739740b3988793987340319840974087a375a18471a37143717031
private theorem box27686_30_gram165_checked : box27686_30_gram165.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram164_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram165_run (by decide +kernel)

private def box27686_30_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram164_right.bind (run row27686Orientation.signs 32 0x71b991b7b1a5b793ba73b573b173b791b1a5b375b793b573b173b397b375b793b375b793b573b37597a3b783b5739140b3a9a9b8b7a8ba81b781b1988793b193a9739873917381739740b3988793987340319840974087a375a18471a371537143717031))).map Grid.toRows)
private def box27686_30_gram166_run0 : Option (Grid 12) := box27686_30_gram166_run0Rows.map Grid.ofRows
private theorem box27686_30_gram166_run0_eq : (box27686_30_gram164_right.bind (run row27686Orientation.signs 32 0x71b991b7b1a5b793ba73b573b173b791b1a5b375b793b573b173b397b375b793b375b793b573b37597a3b783b5739140b3a9a9b8b7a8ba81b781b1988793b193a9739873917381739740b3988793987340319840974087a375a18471a371537143717031)) = box27686_30_gram166_run0 := by decide +kernel

private def box27686_30_gram166_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram166_run0.bind (run row27686Orientation.signs 18 0x71b991b7b1a5b793ba73b573b173b791b1a5b375b793b573b173b397b375b793b375b793))).map Grid.toRows)
private def box27686_30_gram166_run32 : Option (Grid 12) := box27686_30_gram166_run32Rows.map Grid.ofRows
private theorem box27686_30_gram166_run32_eq : (box27686_30_gram166_run0.bind (run row27686Orientation.signs 18 0x71b991b7b1a5b793ba73b573b173b791b1a5b375b793b573b173b397b375b793b375b793)) = box27686_30_gram166_run32 := by decide +kernel

private theorem box27686_30_gram166_run : box27686_30_gram164_right.bind (run row27686Orientation.signs 50 0x71b991b7b1a5b793ba73b573b173b791b1a5b375b793b573b173b397b375b793b375b793b573b37597a3b783b5739140b3a9a9b8b7a8ba81b781b1988793b193a9739873917381739740b3988793987340319840974087a375a18471a371537143717031) = box27686_30_gram166_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x71b991b7b1a5b793ba73b573b173b791b1a5b375b793b573b173b397b375b793b375b793b573b37597a3b783b5739140b3a9a9b8b7a8ba81b781b1988793b193a9739873917381739740b3988793987340319840974087a375a18471a371537143717031 box27686_30_gram166_run0_eq (box27686_30_gram166_run32_eq)

def box27686_30_gram166 : Tree 12 := .close 50 0x71b991b7b1a5b793ba73b573b173b791b1a5b375b793b573b173b397b375b793b375b793b573b37597a3b783b5739140b3a9a9b8b7a8ba81b781b1988793b193a9739873917381739740b3988793987340319840974087a375a18471a371537143717031
private theorem box27686_30_gram166_checked : box27686_30_gram166.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram164_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram166_run (by decide +kernel)

def box27686_30_gram164 : Tree 12 := .split 12 0x87939840974090738091974091408493917387a3a3717031 1 7 (-130922616308686) box27686_30_gram165 box27686_30_gram166
private theorem box27686_30_gram164_checked : box27686_30_gram164.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram160_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram164_run box27686_30_gram164_left_eq box27686_30_gram164_right_eq box27686_30_gram165_checked box27686_30_gram166_checked

def box27686_30_gram160 : Tree 12 := .split 8 0x981080a38091a341a04175a1a971a471 3 7 (-36849439290305) box27686_30_gram161 box27686_30_gram164
private theorem box27686_30_gram160_checked : box27686_30_gram160.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram148_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram160_run box27686_30_gram160_left_eq box27686_30_gram160_right_eq box27686_30_gram161_checked box27686_30_gram164_checked

def box27686_30_gram148 : Tree 12 := .split 7 0x9740a94197414031914343717031 1 10 (142149976792583) box27686_30_gram149 box27686_30_gram160
private theorem box27686_30_gram148_checked : box27686_30_gram148.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram134_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram148_run box27686_30_gram148_left_eq box27686_30_gram148_right_eq box27686_30_gram149_checked box27686_30_gram160_checked

def box27686_30_gram134 : Tree 12 := .split 1 0x4375 1 7 (-142149976792584) box27686_30_gram135 box27686_30_gram148
private theorem box27686_30_gram134_checked : box27686_30_gram134.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram130_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram134_run box27686_30_gram134_left_eq box27686_30_gram134_right_eq box27686_30_gram135_checked box27686_30_gram148_checked

def box27686_30_gram130 : Tree 12 := .split 3 0x75a154a1a471 3 7 (-48581038289651) box27686_30_gram131 box27686_30_gram134
private theorem box27686_30_gram130_checked : box27686_30_gram130.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram129_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram130_run box27686_30_gram130_left_eq box27686_30_gram130_right_eq box27686_30_gram131_checked box27686_30_gram134_checked

private def box27686_30_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram129_right.bind (run row27686Orientation.signs 1 0xa531))).map Grid.toRows)
private def box27686_30_gram167_run0 : Option (Grid 12) := box27686_30_gram167_run0Rows.map Grid.ofRows
private theorem box27686_30_gram167_run0_eq : (box27686_30_gram129_right.bind (run row27686Orientation.signs 1 0xa531)) = box27686_30_gram167_run0 := by decide +kernel

private theorem box27686_30_gram167_run : box27686_30_gram129_right.bind (run row27686Orientation.signs 1 0xa531) = box27686_30_gram167_run0 :=
  box27686_30_gram167_run0_eq

def box27686_30_gram167 : Tree 12 := .close 1 0xa531
private theorem box27686_30_gram167_checked : box27686_30_gram167.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram129_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram167_run (by decide +kernel)

def box27686_30_gram129 : Tree 12 := .split 0 0x0 1 10 (164604697760379) box27686_30_gram130 box27686_30_gram167
private theorem box27686_30_gram129_checked : box27686_30_gram129.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram127_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram129_run box27686_30_gram129_left_eq box27686_30_gram129_right_eq box27686_30_gram130_checked box27686_30_gram167_checked

def box27686_30_gram127 : Tree 12 := .split 1 0x75a3 1 7 (-164604697760380) box27686_30_gram128 box27686_30_gram129
theorem box27686_30_gram127_checked : box27686_30_gram127.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram126_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram127_run box27686_30_gram127_left_eq box27686_30_gram127_right_eq box27686_30_gram128_checked box27686_30_gram129_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
