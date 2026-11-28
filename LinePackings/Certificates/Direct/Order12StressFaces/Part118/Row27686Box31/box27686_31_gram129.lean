module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

/-! # Gram checks for row 27686 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_31_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram128_left.bind (run row27686Orientation.signs 1 0x75a3))).map Grid.toRows)
private def box27686_31_gram129_run0 : Option (Grid 12) := box27686_31_gram129_run0Rows.map Grid.ofRows
private theorem box27686_31_gram129_run0_eq : (box27686_31_gram128_left.bind (run row27686Orientation.signs 1 0x75a3)) = box27686_31_gram129_run0 := by decide +kernel

private theorem box27686_31_gram129_run : box27686_31_gram128_left.bind (run row27686Orientation.signs 1 0x75a3) = box27686_31_gram129_run0 :=
  box27686_31_gram129_run0_eq

private def box27686_31_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram129_run0 0 0 1 10 (164880669269076) false).map Grid.toRows)
private def box27686_31_gram129_left : Option (Grid 12) := box27686_31_gram129_leftRows.map Grid.ofRows
private theorem box27686_31_gram129_left_eq : splitChild? row27686Orientation.signs box27686_31_gram129_run0 0 0 1 10 (164880669269076) false = box27686_31_gram129_left := by decide +kernel

private def box27686_31_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram129_run0 0 0 1 10 (164880669269076) true).map Grid.toRows)
private def box27686_31_gram129_right : Option (Grid 12) := box27686_31_gram129_rightRows.map Grid.ofRows
private theorem box27686_31_gram129_right_eq : splitChild? row27686Orientation.signs box27686_31_gram129_run0 0 0 1 10 (164880669269076) true = box27686_31_gram129_right := by decide +kernel

private theorem box27686_31_gram130_run : box27686_31_gram129_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram129_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram129_left

private def box27686_31_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram129_left 0 0 1 7 (-164880669269077) false).map Grid.toRows)
private def box27686_31_gram130_left : Option (Grid 12) := box27686_31_gram130_leftRows.map Grid.ofRows
private theorem box27686_31_gram130_left_eq : splitChild? row27686Orientation.signs box27686_31_gram129_left 0 0 1 7 (-164880669269077) false = box27686_31_gram130_left := by decide +kernel

private def box27686_31_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram129_left 0 0 1 7 (-164880669269077) true).map Grid.toRows)
private def box27686_31_gram130_right : Option (Grid 12) := box27686_31_gram130_rightRows.map Grid.ofRows
private theorem box27686_31_gram130_right_eq : splitChild? row27686Orientation.signs box27686_31_gram129_left 0 0 1 7 (-164880669269077) true = box27686_31_gram130_right := by decide +kernel

private def box27686_31_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram130_left.bind (run row27686Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27686_31_gram131_run0 : Option (Grid 12) := box27686_31_gram131_run0Rows.map Grid.ofRows
private theorem box27686_31_gram131_run0_eq : (box27686_31_gram130_left.bind (run row27686Orientation.signs 1 0x7210)) = box27686_31_gram131_run0 := by decide +kernel

private theorem box27686_31_gram131_run : box27686_31_gram130_left.bind (run row27686Orientation.signs 1 0x7210) = box27686_31_gram131_run0 :=
  box27686_31_gram131_run0_eq

def box27686_31_gram131 : Tree 12 := .close 1 0x7210
private theorem box27686_31_gram131_checked : box27686_31_gram131.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram130_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram131_run (by decide +kernel)

private def box27686_31_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram130_right.bind (run row27686Orientation.signs 3 0x75a154a1a471))).map Grid.toRows)
private def box27686_31_gram132_run0 : Option (Grid 12) := box27686_31_gram132_run0Rows.map Grid.ofRows
private theorem box27686_31_gram132_run0_eq : (box27686_31_gram130_right.bind (run row27686Orientation.signs 3 0x75a154a1a471)) = box27686_31_gram132_run0 := by decide +kernel

private theorem box27686_31_gram132_run : box27686_31_gram130_right.bind (run row27686Orientation.signs 3 0x75a154a1a471) = box27686_31_gram132_run0 :=
  box27686_31_gram132_run0_eq

private def box27686_31_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram132_run0 0 0 3 7 (-48061712914222) false).map Grid.toRows)
private def box27686_31_gram132_left : Option (Grid 12) := box27686_31_gram132_leftRows.map Grid.ofRows
private theorem box27686_31_gram132_left_eq : splitChild? row27686Orientation.signs box27686_31_gram132_run0 0 0 3 7 (-48061712914222) false = box27686_31_gram132_left := by decide +kernel

private def box27686_31_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram132_run0 0 0 3 7 (-48061712914222) true).map Grid.toRows)
private def box27686_31_gram132_right : Option (Grid 12) := box27686_31_gram132_rightRows.map Grid.ofRows
private theorem box27686_31_gram132_right_eq : splitChild? row27686Orientation.signs box27686_31_gram132_run0 0 0 3 7 (-48061712914222) true = box27686_31_gram132_right := by decide +kernel

private def box27686_31_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram132_left.bind (run row27686Orientation.signs 8 0x974097417031403191434371437575a3))).map Grid.toRows)
private def box27686_31_gram133_run0 : Option (Grid 12) := box27686_31_gram133_run0Rows.map Grid.ofRows
private theorem box27686_31_gram133_run0_eq : (box27686_31_gram132_left.bind (run row27686Orientation.signs 8 0x974097417031403191434371437575a3)) = box27686_31_gram133_run0 := by decide +kernel

private theorem box27686_31_gram133_run : box27686_31_gram132_left.bind (run row27686Orientation.signs 8 0x974097417031403191434371437575a3) = box27686_31_gram133_run0 :=
  box27686_31_gram133_run0_eq

private def box27686_31_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram133_run0 0 0 1 7 (-142471575078896) false).map Grid.toRows)
private def box27686_31_gram133_left : Option (Grid 12) := box27686_31_gram133_leftRows.map Grid.ofRows
private theorem box27686_31_gram133_left_eq : splitChild? row27686Orientation.signs box27686_31_gram133_run0 0 0 1 7 (-142471575078896) false = box27686_31_gram133_left := by decide +kernel

private def box27686_31_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram133_run0 0 0 1 7 (-142471575078896) true).map Grid.toRows)
private def box27686_31_gram133_right : Option (Grid 12) := box27686_31_gram133_rightRows.map Grid.ofRows
private theorem box27686_31_gram133_right_eq : splitChild? row27686Orientation.signs box27686_31_gram133_run0 0 0 1 7 (-142471575078896) true = box27686_31_gram133_right := by decide +kernel

private def box27686_31_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram133_left.bind (run row27686Orientation.signs 19 0x8793987080a38091a041a4709740a0417031403187a39173a07390739743a371437173417031))).map Grid.toRows)
private def box27686_31_gram134_run0 : Option (Grid 12) := box27686_31_gram134_run0Rows.map Grid.ofRows
private theorem box27686_31_gram134_run0_eq : (box27686_31_gram133_left.bind (run row27686Orientation.signs 19 0x8793987080a38091a041a4709740a0417031403187a39173a07390739743a371437173417031)) = box27686_31_gram134_run0 := by decide +kernel

private theorem box27686_31_gram134_run : box27686_31_gram133_left.bind (run row27686Orientation.signs 19 0x8793987080a38091a041a4709740a0417031403187a39173a07390739743a371437173417031) = box27686_31_gram134_run0 :=
  box27686_31_gram134_run0_eq

private def box27686_31_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram134_run0 0 0 1 10 (142471575078895) false).map Grid.toRows)
private def box27686_31_gram134_left : Option (Grid 12) := box27686_31_gram134_leftRows.map Grid.ofRows
private theorem box27686_31_gram134_left_eq : splitChild? row27686Orientation.signs box27686_31_gram134_run0 0 0 1 10 (142471575078895) false = box27686_31_gram134_left := by decide +kernel

private def box27686_31_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram134_run0 0 0 1 10 (142471575078895) true).map Grid.toRows)
private def box27686_31_gram134_right : Option (Grid 12) := box27686_31_gram134_rightRows.map Grid.ofRows
private theorem box27686_31_gram134_right_eq : splitChild? row27686Orientation.signs box27686_31_gram134_run0 0 0 1 10 (142471575078895) true = box27686_31_gram134_right := by decide +kernel

private theorem box27686_31_gram135_run : box27686_31_gram134_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram134_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram134_left

private def box27686_31_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram134_left 0 0 1 7 (-153676122173987) false).map Grid.toRows)
private def box27686_31_gram135_left : Option (Grid 12) := box27686_31_gram135_leftRows.map Grid.ofRows
private theorem box27686_31_gram135_left_eq : splitChild? row27686Orientation.signs box27686_31_gram134_left 0 0 1 7 (-153676122173987) false = box27686_31_gram135_left := by decide +kernel

private def box27686_31_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram134_left 0 0 1 7 (-153676122173987) true).map Grid.toRows)
private def box27686_31_gram135_right : Option (Grid 12) := box27686_31_gram135_rightRows.map Grid.ofRows
private theorem box27686_31_gram135_right_eq : splitChild? row27686Orientation.signs box27686_31_gram134_left 0 0 1 7 (-153676122173987) true = box27686_31_gram135_right := by decide +kernel

private def box27686_31_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram135_left.bind (run row27686Orientation.signs 3 0x417343717341))).map Grid.toRows)
private def box27686_31_gram136_run0 : Option (Grid 12) := box27686_31_gram136_run0Rows.map Grid.ofRows
private theorem box27686_31_gram136_run0_eq : (box27686_31_gram135_left.bind (run row27686Orientation.signs 3 0x417343717341)) = box27686_31_gram136_run0 := by decide +kernel

private theorem box27686_31_gram136_run : box27686_31_gram135_left.bind (run row27686Orientation.signs 3 0x417343717341) = box27686_31_gram136_run0 :=
  box27686_31_gram136_run0_eq

def box27686_31_gram136 : Tree 12 := .close 3 0x417343717341
private theorem box27686_31_gram136_checked : box27686_31_gram136.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram135_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram136_run (by decide +kernel)

private def box27686_31_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram135_right.bind (run row27686Orientation.signs 1 0x7341))).map Grid.toRows)
private def box27686_31_gram137_run0 : Option (Grid 12) := box27686_31_gram137_run0Rows.map Grid.ofRows
private theorem box27686_31_gram137_run0_eq : (box27686_31_gram135_right.bind (run row27686Orientation.signs 1 0x7341)) = box27686_31_gram137_run0 := by decide +kernel

private theorem box27686_31_gram137_run : box27686_31_gram135_right.bind (run row27686Orientation.signs 1 0x7341) = box27686_31_gram137_run0 :=
  box27686_31_gram137_run0_eq

def box27686_31_gram137 : Tree 12 := .close 1 0x7341
private theorem box27686_31_gram137_checked : box27686_31_gram137.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram135_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram137_run (by decide +kernel)

def box27686_31_gram135 : Tree 12 := .split 0 0x0 1 7 (-153676122173987) box27686_31_gram136 box27686_31_gram137
private theorem box27686_31_gram135_checked : box27686_31_gram135.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram134_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram135_run box27686_31_gram135_left_eq box27686_31_gram135_right_eq box27686_31_gram136_checked box27686_31_gram137_checked

private def box27686_31_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram134_right.bind (run row27686Orientation.signs 17 0x40a9a9b8a473ba81b198a38787a3b193b398a38787a398739870a38787a3a371a041))).map Grid.toRows)
private def box27686_31_gram138_run0 : Option (Grid 12) := box27686_31_gram138_run0Rows.map Grid.ofRows
private theorem box27686_31_gram138_run0_eq : (box27686_31_gram134_right.bind (run row27686Orientation.signs 17 0x40a9a9b8a473ba81b198a38787a3b193b398a38787a398739870a38787a3a371a041)) = box27686_31_gram138_run0 := by decide +kernel

private theorem box27686_31_gram138_run : box27686_31_gram134_right.bind (run row27686Orientation.signs 17 0x40a9a9b8a473ba81b198a38787a3b193b398a38787a398739870a38787a3a371a041) = box27686_31_gram138_run0 :=
  box27686_31_gram138_run0_eq

def box27686_31_gram138 : Tree 12 := .close 17 0x40a9a9b8a473ba81b198a38787a3b193b398a38787a398739870a38787a3a371a041
private theorem box27686_31_gram138_checked : box27686_31_gram138.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram134_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram138_run (by decide +kernel)

def box27686_31_gram134 : Tree 12 := .split 19 0x8793987080a38091a041a4709740a0417031403187a39173a07390739743a371437173417031 1 10 (142471575078895) box27686_31_gram135 box27686_31_gram138
private theorem box27686_31_gram134_checked : box27686_31_gram134.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram133_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram134_run box27686_31_gram134_left_eq box27686_31_gram134_right_eq box27686_31_gram135_checked box27686_31_gram138_checked

private def box27686_31_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram133_right.bind (run row27686Orientation.signs 3 0x714343717341))).map Grid.toRows)
private def box27686_31_gram139_run0 : Option (Grid 12) := box27686_31_gram139_run0Rows.map Grid.ofRows
private theorem box27686_31_gram139_run0_eq : (box27686_31_gram133_right.bind (run row27686Orientation.signs 3 0x714343717341)) = box27686_31_gram139_run0 := by decide +kernel

private theorem box27686_31_gram139_run : box27686_31_gram133_right.bind (run row27686Orientation.signs 3 0x714343717341) = box27686_31_gram139_run0 :=
  box27686_31_gram139_run0_eq

def box27686_31_gram139 : Tree 12 := .close 3 0x714343717341
private theorem box27686_31_gram139_checked : box27686_31_gram139.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram133_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram139_run (by decide +kernel)

def box27686_31_gram133 : Tree 12 := .split 8 0x974097417031403191434371437575a3 1 7 (-142471575078896) box27686_31_gram134 box27686_31_gram139
private theorem box27686_31_gram133_checked : box27686_31_gram133.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram132_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram133_run box27686_31_gram133_left_eq box27686_31_gram133_right_eq box27686_31_gram134_checked box27686_31_gram139_checked

private def box27686_31_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram132_right.bind (run row27686Orientation.signs 1 0x4375))).map Grid.toRows)
private def box27686_31_gram140_run0 : Option (Grid 12) := box27686_31_gram140_run0Rows.map Grid.ofRows
private theorem box27686_31_gram140_run0_eq : (box27686_31_gram132_right.bind (run row27686Orientation.signs 1 0x4375)) = box27686_31_gram140_run0 := by decide +kernel

private theorem box27686_31_gram140_run : box27686_31_gram132_right.bind (run row27686Orientation.signs 1 0x4375) = box27686_31_gram140_run0 :=
  box27686_31_gram140_run0_eq

private def box27686_31_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram140_run0 0 0 1 7 (-142471575078896) false).map Grid.toRows)
private def box27686_31_gram140_left : Option (Grid 12) := box27686_31_gram140_leftRows.map Grid.ofRows
private theorem box27686_31_gram140_left_eq : splitChild? row27686Orientation.signs box27686_31_gram140_run0 0 0 1 7 (-142471575078896) false = box27686_31_gram140_left := by decide +kernel

private def box27686_31_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram140_run0 0 0 1 7 (-142471575078896) true).map Grid.toRows)
private def box27686_31_gram140_right : Option (Grid 12) := box27686_31_gram140_rightRows.map Grid.ofRows
private theorem box27686_31_gram140_right_eq : splitChild? row27686Orientation.signs box27686_31_gram140_run0 0 0 1 7 (-142471575078896) true = box27686_31_gram140_right := by decide +kernel

private def box27686_31_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram140_left.bind (run row27686Orientation.signs 5 0x97404031437197417031))).map Grid.toRows)
private def box27686_31_gram141_run0 : Option (Grid 12) := box27686_31_gram141_run0Rows.map Grid.ofRows
private theorem box27686_31_gram141_run0_eq : (box27686_31_gram140_left.bind (run row27686Orientation.signs 5 0x97404031437197417031)) = box27686_31_gram141_run0 := by decide +kernel

private theorem box27686_31_gram141_run : box27686_31_gram140_left.bind (run row27686Orientation.signs 5 0x97404031437197417031) = box27686_31_gram141_run0 :=
  box27686_31_gram141_run0_eq

private def box27686_31_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram141_run0 0 0 1 10 (142471575078895) false).map Grid.toRows)
private def box27686_31_gram141_left : Option (Grid 12) := box27686_31_gram141_leftRows.map Grid.ofRows
private theorem box27686_31_gram141_left_eq : splitChild? row27686Orientation.signs box27686_31_gram141_run0 0 0 1 10 (142471575078895) false = box27686_31_gram141_left := by decide +kernel

private def box27686_31_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram141_run0 0 0 1 10 (142471575078895) true).map Grid.toRows)
private def box27686_31_gram141_right : Option (Grid 12) := box27686_31_gram141_rightRows.map Grid.ofRows
private theorem box27686_31_gram141_right_eq : splitChild? row27686Orientation.signs box27686_31_gram141_run0 0 0 1 10 (142471575078895) true = box27686_31_gram141_right := by decide +kernel

private def box27686_31_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram141_left.bind (run row27686Orientation.signs 2 0xa041a471))).map Grid.toRows)
private def box27686_31_gram142_run0 : Option (Grid 12) := box27686_31_gram142_run0Rows.map Grid.ofRows
private theorem box27686_31_gram142_run0_eq : (box27686_31_gram141_left.bind (run row27686Orientation.signs 2 0xa041a471)) = box27686_31_gram142_run0 := by decide +kernel

private theorem box27686_31_gram142_run : box27686_31_gram141_left.bind (run row27686Orientation.signs 2 0xa041a471) = box27686_31_gram142_run0 :=
  box27686_31_gram142_run0_eq

private def box27686_31_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram142_run0 0 0 3 7 (-36345323343147) false).map Grid.toRows)
private def box27686_31_gram142_left : Option (Grid 12) := box27686_31_gram142_leftRows.map Grid.ofRows
private theorem box27686_31_gram142_left_eq : splitChild? row27686Orientation.signs box27686_31_gram142_run0 0 0 3 7 (-36345323343147) false = box27686_31_gram142_left := by decide +kernel

private def box27686_31_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram142_run0 0 0 3 7 (-36345323343147) true).map Grid.toRows)
private def box27686_31_gram142_right : Option (Grid 12) := box27686_31_gram142_rightRows.map Grid.ofRows
private theorem box27686_31_gram142_right_eq : splitChild? row27686Orientation.signs box27686_31_gram142_run0 0 0 3 7 (-36345323343147) true = box27686_31_gram142_right := by decide +kernel

private theorem box27686_31_gram143_run : box27686_31_gram142_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram142_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram142_left

private def box27686_31_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram142_left 0 0 1 7 (-153676122173987) false).map Grid.toRows)
private def box27686_31_gram143_left : Option (Grid 12) := box27686_31_gram143_leftRows.map Grid.ofRows
private theorem box27686_31_gram143_left_eq : splitChild? row27686Orientation.signs box27686_31_gram142_left 0 0 1 7 (-153676122173987) false = box27686_31_gram143_left := by decide +kernel

private def box27686_31_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram142_left 0 0 1 7 (-153676122173987) true).map Grid.toRows)
private def box27686_31_gram143_right : Option (Grid 12) := box27686_31_gram143_rightRows.map Grid.ofRows
private theorem box27686_31_gram143_right_eq : splitChild? row27686Orientation.signs box27686_31_gram142_left 0 0 1 7 (-153676122173987) true = box27686_31_gram143_right := by decide +kernel

private def box27686_31_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram143_left.bind (run row27686Orientation.signs 8 0x87939870974087a380a3a37143717031))).map Grid.toRows)
private def box27686_31_gram144_run0 : Option (Grid 12) := box27686_31_gram144_run0Rows.map Grid.ofRows
private theorem box27686_31_gram144_run0_eq : (box27686_31_gram143_left.bind (run row27686Orientation.signs 8 0x87939870974087a380a3a37143717031)) = box27686_31_gram144_run0 := by decide +kernel

private theorem box27686_31_gram144_run : box27686_31_gram143_left.bind (run row27686Orientation.signs 8 0x87939870974087a380a3a37143717031) = box27686_31_gram144_run0 :=
  box27686_31_gram144_run0_eq

private def box27686_31_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram144_run0 0 0 1 10 (131267027983804) false).map Grid.toRows)
private def box27686_31_gram144_left : Option (Grid 12) := box27686_31_gram144_leftRows.map Grid.ofRows
private theorem box27686_31_gram144_left_eq : splitChild? row27686Orientation.signs box27686_31_gram144_run0 0 0 1 10 (131267027983804) false = box27686_31_gram144_left := by decide +kernel

private def box27686_31_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram144_run0 0 0 1 10 (131267027983804) true).map Grid.toRows)
private def box27686_31_gram144_right : Option (Grid 12) := box27686_31_gram144_rightRows.map Grid.ofRows
private theorem box27686_31_gram144_right_eq : splitChild? row27686Orientation.signs box27686_31_gram144_run0 0 0 1 10 (131267027983804) true = box27686_31_gram144_right := by decide +kernel

private def box27686_31_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram144_left.bind (run row27686Orientation.signs 5 0xa094a983a073a471a371))).map Grid.toRows)
private def box27686_31_gram145_run0 : Option (Grid 12) := box27686_31_gram145_run0Rows.map Grid.ofRows
private theorem box27686_31_gram145_run0_eq : (box27686_31_gram144_left.bind (run row27686Orientation.signs 5 0xa094a983a073a471a371)) = box27686_31_gram145_run0 := by decide +kernel

private theorem box27686_31_gram145_run : box27686_31_gram144_left.bind (run row27686Orientation.signs 5 0xa094a983a073a471a371) = box27686_31_gram145_run0 :=
  box27686_31_gram145_run0_eq

def box27686_31_gram145 : Tree 12 := .close 5 0xa094a983a073a471a371
private theorem box27686_31_gram145_checked : box27686_31_gram145.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram144_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram145_run (by decide +kernel)

private def box27686_31_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram144_right.bind (run row27686Orientation.signs 3 0x73a8a341a471))).map Grid.toRows)
private def box27686_31_gram146_run0 : Option (Grid 12) := box27686_31_gram146_run0Rows.map Grid.ofRows
private theorem box27686_31_gram146_run0_eq : (box27686_31_gram144_right.bind (run row27686Orientation.signs 3 0x73a8a341a471)) = box27686_31_gram146_run0 := by decide +kernel

private theorem box27686_31_gram146_run : box27686_31_gram144_right.bind (run row27686Orientation.signs 3 0x73a8a341a471) = box27686_31_gram146_run0 :=
  box27686_31_gram146_run0_eq

def box27686_31_gram146 : Tree 12 := .close 3 0x73a8a341a471
private theorem box27686_31_gram146_checked : box27686_31_gram146.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram144_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram146_run (by decide +kernel)

def box27686_31_gram144 : Tree 12 := .split 8 0x87939870974087a380a3a37143717031 1 10 (131267027983804) box27686_31_gram145 box27686_31_gram146
private theorem box27686_31_gram144_checked : box27686_31_gram144.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram143_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram144_run box27686_31_gram144_left_eq box27686_31_gram144_right_eq box27686_31_gram145_checked box27686_31_gram146_checked

private def box27686_31_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram143_right.bind (run row27686Orientation.signs 32 0x73a8a341a490a940a097907397a1a0919140a9b8ba81b198b193b3988793987391739870974080a38793a07390738091a041703140319870974087a380a3907380739143a471a37143717341))).map Grid.toRows)
private def box27686_31_gram147_run0 : Option (Grid 12) := box27686_31_gram147_run0Rows.map Grid.ofRows
private theorem box27686_31_gram147_run0_eq : (box27686_31_gram143_right.bind (run row27686Orientation.signs 32 0x73a8a341a490a940a097907397a1a0919140a9b8ba81b198b193b3988793987391739870974080a38793a07390738091a041703140319870974087a380a3907380739143a471a37143717341)) = box27686_31_gram147_run0 := by decide +kernel

private def box27686_31_gram147_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram147_run0.bind (run row27686Orientation.signs 6 0x73a8a341a490a940a0979073))).map Grid.toRows)
private def box27686_31_gram147_run32 : Option (Grid 12) := box27686_31_gram147_run32Rows.map Grid.ofRows
private theorem box27686_31_gram147_run32_eq : (box27686_31_gram147_run0.bind (run row27686Orientation.signs 6 0x73a8a341a490a940a0979073)) = box27686_31_gram147_run32 := by decide +kernel

private theorem box27686_31_gram147_run : box27686_31_gram143_right.bind (run row27686Orientation.signs 38 0x73a8a341a490a940a097907397a1a0919140a9b8ba81b198b193b3988793987391739870974080a38793a07390738091a041703140319870974087a380a3907380739143a471a37143717341) = box27686_31_gram147_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x73a8a341a490a940a097907397a1a0919140a9b8ba81b198b193b3988793987391739870974080a38793a07390738091a041703140319870974087a380a3907380739143a471a37143717341 box27686_31_gram147_run0_eq (box27686_31_gram147_run32_eq)

def box27686_31_gram147 : Tree 12 := .close 38 0x73a8a341a490a940a097907397a1a0919140a9b8ba81b198b193b3988793987391739870974080a38793a07390738091a041703140319870974087a380a3907380739143a471a37143717341
private theorem box27686_31_gram147_checked : box27686_31_gram147.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram143_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram147_run (by decide +kernel)

def box27686_31_gram143 : Tree 12 := .split 0 0x0 1 7 (-153676122173987) box27686_31_gram144 box27686_31_gram147
private theorem box27686_31_gram143_checked : box27686_31_gram143.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram142_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram143_run box27686_31_gram143_left_eq box27686_31_gram143_right_eq box27686_31_gram144_checked box27686_31_gram147_checked

private theorem box27686_31_gram148_run : box27686_31_gram142_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram142_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram142_right

private def box27686_31_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram142_right 0 0 1 7 (-153676122173987) false).map Grid.toRows)
private def box27686_31_gram148_left : Option (Grid 12) := box27686_31_gram148_leftRows.map Grid.ofRows
private theorem box27686_31_gram148_left_eq : splitChild? row27686Orientation.signs box27686_31_gram142_right 0 0 1 7 (-153676122173987) false = box27686_31_gram148_left := by decide +kernel

private def box27686_31_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram142_right 0 0 1 7 (-153676122173987) true).map Grid.toRows)
private def box27686_31_gram148_right : Option (Grid 12) := box27686_31_gram148_rightRows.map Grid.ofRows
private theorem box27686_31_gram148_right_eq : splitChild? row27686Orientation.signs box27686_31_gram142_right 0 0 1 7 (-153676122173987) true = box27686_31_gram148_right := by decide +kernel

private def box27686_31_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram148_left.bind (run row27686Orientation.signs 11 0x73a8a37173a887939870974087a380a39073a3717031))).map Grid.toRows)
private def box27686_31_gram149_run0 : Option (Grid 12) := box27686_31_gram149_run0Rows.map Grid.ofRows
private theorem box27686_31_gram149_run0_eq : (box27686_31_gram148_left.bind (run row27686Orientation.signs 11 0x73a8a37173a887939870974087a380a39073a3717031)) = box27686_31_gram149_run0 := by decide +kernel

private theorem box27686_31_gram149_run : box27686_31_gram148_left.bind (run row27686Orientation.signs 11 0x73a8a37173a887939870974087a380a39073a3717031) = box27686_31_gram149_run0 :=
  box27686_31_gram149_run0_eq

def box27686_31_gram149 : Tree 12 := .close 11 0x73a8a37173a887939870974087a380a39073a3717031
private theorem box27686_31_gram149_checked : box27686_31_gram149.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram148_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram149_run (by decide +kernel)

private def box27686_31_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram148_right.bind (run row27686Orientation.signs 12 0x98708793987097409073809187a380a39173a37143717031))).map Grid.toRows)
private def box27686_31_gram150_run0 : Option (Grid 12) := box27686_31_gram150_run0Rows.map Grid.ofRows
private theorem box27686_31_gram150_run0_eq : (box27686_31_gram148_right.bind (run row27686Orientation.signs 12 0x98708793987097409073809187a380a39173a37143717031)) = box27686_31_gram150_run0 := by decide +kernel

private theorem box27686_31_gram150_run : box27686_31_gram148_right.bind (run row27686Orientation.signs 12 0x98708793987097409073809187a380a39173a37143717031) = box27686_31_gram150_run0 :=
  box27686_31_gram150_run0_eq

private def box27686_31_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram150_run0 0 0 1 10 (131267027983804) false).map Grid.toRows)
private def box27686_31_gram150_left : Option (Grid 12) := box27686_31_gram150_leftRows.map Grid.ofRows
private theorem box27686_31_gram150_left_eq : splitChild? row27686Orientation.signs box27686_31_gram150_run0 0 0 1 10 (131267027983804) false = box27686_31_gram150_left := by decide +kernel

private def box27686_31_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram150_run0 0 0 1 10 (131267027983804) true).map Grid.toRows)
private def box27686_31_gram150_right : Option (Grid 12) := box27686_31_gram150_rightRows.map Grid.ofRows
private theorem box27686_31_gram150_right_eq : splitChild? row27686Orientation.signs box27686_31_gram150_run0 0 0 1 10 (131267027983804) true = box27686_31_gram150_right := by decide +kernel

private def box27686_31_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram150_left.bind (run row27686Orientation.signs 5 0xa094a983a083a471a371))).map Grid.toRows)
private def box27686_31_gram151_run0 : Option (Grid 12) := box27686_31_gram151_run0Rows.map Grid.ofRows
private theorem box27686_31_gram151_run0_eq : (box27686_31_gram150_left.bind (run row27686Orientation.signs 5 0xa094a983a083a471a371)) = box27686_31_gram151_run0 := by decide +kernel

private theorem box27686_31_gram151_run : box27686_31_gram150_left.bind (run row27686Orientation.signs 5 0xa094a983a083a471a371) = box27686_31_gram151_run0 :=
  box27686_31_gram151_run0_eq

def box27686_31_gram151 : Tree 12 := .close 5 0xa094a983a083a471a371
private theorem box27686_31_gram151_checked : box27686_31_gram151.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram150_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram151_run (by decide +kernel)

private def box27686_31_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram150_right.bind (run row27686Orientation.signs 5 0x73a8a37173a8a341a471))).map Grid.toRows)
private def box27686_31_gram152_run0 : Option (Grid 12) := box27686_31_gram152_run0Rows.map Grid.ofRows
private theorem box27686_31_gram152_run0_eq : (box27686_31_gram150_right.bind (run row27686Orientation.signs 5 0x73a8a37173a8a341a471)) = box27686_31_gram152_run0 := by decide +kernel

private theorem box27686_31_gram152_run : box27686_31_gram150_right.bind (run row27686Orientation.signs 5 0x73a8a37173a8a341a471) = box27686_31_gram152_run0 :=
  box27686_31_gram152_run0_eq

def box27686_31_gram152 : Tree 12 := .close 5 0x73a8a37173a8a341a471
private theorem box27686_31_gram152_checked : box27686_31_gram152.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram150_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram152_run (by decide +kernel)

def box27686_31_gram150 : Tree 12 := .split 12 0x98708793987097409073809187a380a39173a37143717031 1 10 (131267027983804) box27686_31_gram151 box27686_31_gram152
private theorem box27686_31_gram150_checked : box27686_31_gram150.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram148_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram150_run box27686_31_gram150_left_eq box27686_31_gram150_right_eq box27686_31_gram151_checked box27686_31_gram152_checked

def box27686_31_gram148 : Tree 12 := .split 0 0x0 1 7 (-153676122173987) box27686_31_gram149 box27686_31_gram150
private theorem box27686_31_gram148_checked : box27686_31_gram148.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram142_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram148_run box27686_31_gram148_left_eq box27686_31_gram148_right_eq box27686_31_gram149_checked box27686_31_gram150_checked

def box27686_31_gram142 : Tree 12 := .split 2 0xa041a471 3 7 (-36345323343147) box27686_31_gram143 box27686_31_gram148
private theorem box27686_31_gram142_checked : box27686_31_gram142.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram141_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram142_run box27686_31_gram142_left_eq box27686_31_gram142_right_eq box27686_31_gram143_checked box27686_31_gram148_checked

private def box27686_31_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram141_right.bind (run row27686Orientation.signs 15 0x9870879380739870a94087a380a3a051a341a041a973507375a1a471a341))).map Grid.toRows)
private def box27686_31_gram153_run0 : Option (Grid 12) := box27686_31_gram153_run0Rows.map Grid.ofRows
private theorem box27686_31_gram153_run0_eq : (box27686_31_gram141_right.bind (run row27686Orientation.signs 15 0x9870879380739870a94087a380a3a051a341a041a973507375a1a471a341)) = box27686_31_gram153_run0 := by decide +kernel

private theorem box27686_31_gram153_run : box27686_31_gram141_right.bind (run row27686Orientation.signs 15 0x9870879380739870a94087a380a3a051a341a041a973507375a1a471a341) = box27686_31_gram153_run0 :=
  box27686_31_gram153_run0_eq

private def box27686_31_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram153_run0 0 0 3 7 (-36345323343147) false).map Grid.toRows)
private def box27686_31_gram153_left : Option (Grid 12) := box27686_31_gram153_leftRows.map Grid.ofRows
private theorem box27686_31_gram153_left_eq : splitChild? row27686Orientation.signs box27686_31_gram153_run0 0 0 3 7 (-36345323343147) false = box27686_31_gram153_left := by decide +kernel

private def box27686_31_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram153_run0 0 0 3 7 (-36345323343147) true).map Grid.toRows)
private def box27686_31_gram153_right : Option (Grid 12) := box27686_31_gram153_rightRows.map Grid.ofRows
private theorem box27686_31_gram153_right_eq : splitChild? row27686Orientation.signs box27686_31_gram153_run0 0 0 3 7 (-36345323343147) true = box27686_31_gram153_right := by decide +kernel

private def box27686_31_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram153_left.bind (run row27686Orientation.signs 32 0xb753b791b397b197b1a5917497a3b793b573b781b3a9a397b38797a387a3a973a341a490a9b8b7a8ba81b198b193b398879398739173974087a3a341403198709740914087a3879390738073a37143717031))).map Grid.toRows)
private def box27686_31_gram154_run0 : Option (Grid 12) := box27686_31_gram154_run0Rows.map Grid.ofRows
private theorem box27686_31_gram154_run0_eq : (box27686_31_gram153_left.bind (run row27686Orientation.signs 32 0xb753b791b397b197b1a5917497a3b793b573b781b3a9a397b38797a387a3a973a341a490a9b8b7a8ba81b198b193b398879398739173974087a3a341403198709740914087a3879390738073a37143717031)) = box27686_31_gram154_run0 := by decide +kernel

private def box27686_31_gram154_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram154_run0.bind (run row27686Orientation.signs 9 0xb753b791b397b197b1a5917497a3b793b573))).map Grid.toRows)
private def box27686_31_gram154_run32 : Option (Grid 12) := box27686_31_gram154_run32Rows.map Grid.ofRows
private theorem box27686_31_gram154_run32_eq : (box27686_31_gram154_run0.bind (run row27686Orientation.signs 9 0xb753b791b397b197b1a5917497a3b793b573)) = box27686_31_gram154_run32 := by decide +kernel

private theorem box27686_31_gram154_run : box27686_31_gram153_left.bind (run row27686Orientation.signs 41 0xb753b791b397b197b1a5917497a3b793b573b781b3a9a397b38797a387a3a973a341a490a9b8b7a8ba81b198b193b398879398739173974087a3a341403198709740914087a3879390738073a37143717031) = box27686_31_gram154_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0xb753b791b397b197b1a5917497a3b793b573b781b3a9a397b38797a387a3a973a341a490a9b8b7a8ba81b198b193b398879398739173974087a3a341403198709740914087a3879390738073a37143717031 box27686_31_gram154_run0_eq (box27686_31_gram154_run32_eq)

def box27686_31_gram154 : Tree 12 := .close 41 0xb753b791b397b197b1a5917497a3b793b573b781b3a9a397b38797a387a3a973a341a490a9b8b7a8ba81b198b193b398879398739173974087a3a341403198709740914087a3879390738073a37143717031
private theorem box27686_31_gram154_checked : box27686_31_gram154.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram153_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram154_run (by decide +kernel)

private def box27686_31_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram153_right.bind (run row27686Orientation.signs 8 0xb39898739870974087a3907380737031))).map Grid.toRows)
private def box27686_31_gram155_run0 : Option (Grid 12) := box27686_31_gram155_run0Rows.map Grid.ofRows
private theorem box27686_31_gram155_run0_eq : (box27686_31_gram153_right.bind (run row27686Orientation.signs 8 0xb39898739870974087a3907380737031)) = box27686_31_gram155_run0 := by decide +kernel

private theorem box27686_31_gram155_run : box27686_31_gram153_right.bind (run row27686Orientation.signs 8 0xb39898739870974087a3907380737031) = box27686_31_gram155_run0 :=
  box27686_31_gram155_run0_eq

private def box27686_31_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram155_run0 0 0 1 7 (-153676122173987) false).map Grid.toRows)
private def box27686_31_gram155_left : Option (Grid 12) := box27686_31_gram155_leftRows.map Grid.ofRows
private theorem box27686_31_gram155_left_eq : splitChild? row27686Orientation.signs box27686_31_gram155_run0 0 0 1 7 (-153676122173987) false = box27686_31_gram155_left := by decide +kernel

private def box27686_31_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram155_run0 0 0 1 7 (-153676122173987) true).map Grid.toRows)
private def box27686_31_gram155_right : Option (Grid 12) := box27686_31_gram155_rightRows.map Grid.ofRows
private theorem box27686_31_gram155_right_eq : splitChild? row27686Orientation.signs box27686_31_gram155_run0 0 0 1 7 (-153676122173987) true = box27686_31_gram155_right := by decide +kernel

private def box27686_31_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram155_left.bind (run row27686Orientation.signs 14 0x40a9a9b8ba81b198b193a97398739173a041974087a3a471a3717031))).map Grid.toRows)
private def box27686_31_gram156_run0 : Option (Grid 12) := box27686_31_gram156_run0Rows.map Grid.ofRows
private theorem box27686_31_gram156_run0_eq : (box27686_31_gram155_left.bind (run row27686Orientation.signs 14 0x40a9a9b8ba81b198b193a97398739173a041974087a3a471a3717031)) = box27686_31_gram156_run0 := by decide +kernel

private theorem box27686_31_gram156_run : box27686_31_gram155_left.bind (run row27686Orientation.signs 14 0x40a9a9b8ba81b198b193a97398739173a041974087a3a471a3717031) = box27686_31_gram156_run0 :=
  box27686_31_gram156_run0_eq

def box27686_31_gram156 : Tree 12 := .close 14 0x40a9a9b8ba81b198b193a97398739173a041974087a3a471a3717031
private theorem box27686_31_gram156_checked : box27686_31_gram156.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram155_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram156_run (by decide +kernel)

private def box27686_31_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram155_right.bind (run row27686Orientation.signs 21 0x71a9a9b8ba98917497a39873a341a49073a9a9b8ba81b198b193a97398739173974087a3a37143717031))).map Grid.toRows)
private def box27686_31_gram157_run0 : Option (Grid 12) := box27686_31_gram157_run0Rows.map Grid.ofRows
private theorem box27686_31_gram157_run0_eq : (box27686_31_gram155_right.bind (run row27686Orientation.signs 21 0x71a9a9b8ba98917497a39873a341a49073a9a9b8ba81b198b193a97398739173974087a3a37143717031)) = box27686_31_gram157_run0 := by decide +kernel

private theorem box27686_31_gram157_run : box27686_31_gram155_right.bind (run row27686Orientation.signs 21 0x71a9a9b8ba98917497a39873a341a49073a9a9b8ba81b198b193a97398739173974087a3a37143717031) = box27686_31_gram157_run0 :=
  box27686_31_gram157_run0_eq

def box27686_31_gram157 : Tree 12 := .close 21 0x71a9a9b8ba98917497a39873a341a49073a9a9b8ba81b198b193a97398739173974087a3a37143717031
private theorem box27686_31_gram157_checked : box27686_31_gram157.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram155_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram157_run (by decide +kernel)

def box27686_31_gram155 : Tree 12 := .split 8 0xb39898739870974087a3907380737031 1 7 (-153676122173987) box27686_31_gram156 box27686_31_gram157
private theorem box27686_31_gram155_checked : box27686_31_gram155.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram153_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram155_run box27686_31_gram155_left_eq box27686_31_gram155_right_eq box27686_31_gram156_checked box27686_31_gram157_checked

def box27686_31_gram153 : Tree 12 := .split 15 0x9870879380739870a94087a380a3a051a341a041a973507375a1a471a341 3 7 (-36345323343147) box27686_31_gram154 box27686_31_gram155
private theorem box27686_31_gram153_checked : box27686_31_gram153.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram141_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram153_run box27686_31_gram153_left_eq box27686_31_gram153_right_eq box27686_31_gram154_checked box27686_31_gram155_checked

def box27686_31_gram141 : Tree 12 := .split 5 0x97404031437197417031 1 10 (142471575078895) box27686_31_gram142 box27686_31_gram153
private theorem box27686_31_gram141_checked : box27686_31_gram141.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram140_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram141_run box27686_31_gram141_left_eq box27686_31_gram141_right_eq box27686_31_gram142_checked box27686_31_gram153_checked

private def box27686_31_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram140_right.bind (run row27686Orientation.signs 7 0x9740a94197414031914343717031))).map Grid.toRows)
private def box27686_31_gram158_run0 : Option (Grid 12) := box27686_31_gram158_run0Rows.map Grid.ofRows
private theorem box27686_31_gram158_run0_eq : (box27686_31_gram140_right.bind (run row27686Orientation.signs 7 0x9740a94197414031914343717031)) = box27686_31_gram158_run0 := by decide +kernel

private theorem box27686_31_gram158_run : box27686_31_gram140_right.bind (run row27686Orientation.signs 7 0x9740a94197414031914343717031) = box27686_31_gram158_run0 :=
  box27686_31_gram158_run0_eq

private def box27686_31_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram158_run0 0 0 1 10 (142471575078895) false).map Grid.toRows)
private def box27686_31_gram158_left : Option (Grid 12) := box27686_31_gram158_leftRows.map Grid.ofRows
private theorem box27686_31_gram158_left_eq : splitChild? row27686Orientation.signs box27686_31_gram158_run0 0 0 1 10 (142471575078895) false = box27686_31_gram158_left := by decide +kernel

private def box27686_31_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram158_run0 0 0 1 10 (142471575078895) true).map Grid.toRows)
private def box27686_31_gram158_right : Option (Grid 12) := box27686_31_gram158_rightRows.map Grid.ofRows
private theorem box27686_31_gram158_right_eq : splitChild? row27686Orientation.signs box27686_31_gram158_run0 0 0 1 10 (142471575078895) true = box27686_31_gram158_right := by decide +kernel

private theorem box27686_31_gram159_run : box27686_31_gram158_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram158_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram158_left

private def box27686_31_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram158_left 0 0 3 7 (-36345323343147) false).map Grid.toRows)
private def box27686_31_gram159_left : Option (Grid 12) := box27686_31_gram159_leftRows.map Grid.ofRows
private theorem box27686_31_gram159_left_eq : splitChild? row27686Orientation.signs box27686_31_gram158_left 0 0 3 7 (-36345323343147) false = box27686_31_gram159_left := by decide +kernel

private def box27686_31_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram158_left 0 0 3 7 (-36345323343147) true).map Grid.toRows)
private def box27686_31_gram159_right : Option (Grid 12) := box27686_31_gram159_rightRows.map Grid.ofRows
private theorem box27686_31_gram159_right_eq : splitChild? row27686Orientation.signs box27686_31_gram158_left 0 0 3 7 (-36345323343147) true = box27686_31_gram159_right := by decide +kernel

private theorem box27686_31_gram160_run : box27686_31_gram159_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram159_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram159_left

private def box27686_31_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram159_left 0 0 1 7 (-131267027983806) false).map Grid.toRows)
private def box27686_31_gram160_left : Option (Grid 12) := box27686_31_gram160_leftRows.map Grid.ofRows
private theorem box27686_31_gram160_left_eq : splitChild? row27686Orientation.signs box27686_31_gram159_left 0 0 1 7 (-131267027983806) false = box27686_31_gram160_left := by decide +kernel

private def box27686_31_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram159_left 0 0 1 7 (-131267027983806) true).map Grid.toRows)
private def box27686_31_gram160_right : Option (Grid 12) := box27686_31_gram160_rightRows.map Grid.ofRows
private theorem box27686_31_gram160_right_eq : splitChild? row27686Orientation.signs box27686_31_gram159_left 0 0 1 7 (-131267027983806) true = box27686_31_gram160_right := by decide +kernel

private def box27686_31_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram160_left.bind (run row27686Orientation.signs 32 0xb175b17475b375a3b793b493b573b753b397a397a387b37587a3b783b57197a0b3a9a9b8b7a8ba81b781a9719140b198a387b18487938493b19398739173817390739740b39887939873a07398715371a0417031403187a3917390739743914375a1a471a37143717341))).map Grid.toRows)
private def box27686_31_gram161_run0 : Option (Grid 12) := box27686_31_gram161_run0Rows.map Grid.ofRows
private theorem box27686_31_gram161_run0_eq : (box27686_31_gram160_left.bind (run row27686Orientation.signs 32 0xb175b17475b375a3b793b493b573b753b397a397a387b37587a3b783b57197a0b3a9a9b8b7a8ba81b781a9719140b198a387b18487938493b19398739173817390739740b39887939873a07398715371a0417031403187a3917390739743914375a1a471a37143717341)) = box27686_31_gram161_run0 := by decide +kernel

private def box27686_31_gram161_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram161_run0.bind (run row27686Orientation.signs 21 0xb175b17475b375a3b793b493b573b753b397a397a387b37587a3b783b57197a0b3a9a9b8b7a8ba81b781))).map Grid.toRows)
private def box27686_31_gram161_run32 : Option (Grid 12) := box27686_31_gram161_run32Rows.map Grid.ofRows
private theorem box27686_31_gram161_run32_eq : (box27686_31_gram161_run0.bind (run row27686Orientation.signs 21 0xb175b17475b375a3b793b493b573b753b397a397a387b37587a3b783b57197a0b3a9a9b8b7a8ba81b781)) = box27686_31_gram161_run32 := by decide +kernel

private theorem box27686_31_gram161_run : box27686_31_gram160_left.bind (run row27686Orientation.signs 53 0xb175b17475b375a3b793b493b573b753b397a397a387b37587a3b783b57197a0b3a9a9b8b7a8ba81b781a9719140b198a387b18487938493b19398739173817390739740b39887939873a07398715371a0417031403187a3917390739743914375a1a471a37143717341) = box27686_31_gram161_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0xb175b17475b375a3b793b493b573b753b397a397a387b37587a3b783b57197a0b3a9a9b8b7a8ba81b781a9719140b198a387b18487938493b19398739173817390739740b39887939873a07398715371a0417031403187a3917390739743914375a1a471a37143717341 box27686_31_gram161_run0_eq (box27686_31_gram161_run32_eq)

def box27686_31_gram161 : Tree 12 := .close 53 0xb175b17475b375a3b793b493b573b753b397a397a387b37587a3b783b57197a0b3a9a9b8b7a8ba81b781a9719140b198a387b18487938493b19398739173817390739740b39887939873a07398715371a0417031403187a3917390739743914375a1a471a37143717341
private theorem box27686_31_gram161_checked : box27686_31_gram161.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram160_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram161_run (by decide +kernel)

private def box27686_31_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram160_right.bind (run row27686Orientation.signs 2 0x41737341))).map Grid.toRows)
private def box27686_31_gram162_run0 : Option (Grid 12) := box27686_31_gram162_run0Rows.map Grid.ofRows
private theorem box27686_31_gram162_run0_eq : (box27686_31_gram160_right.bind (run row27686Orientation.signs 2 0x41737341)) = box27686_31_gram162_run0 := by decide +kernel

private theorem box27686_31_gram162_run : box27686_31_gram160_right.bind (run row27686Orientation.signs 2 0x41737341) = box27686_31_gram162_run0 :=
  box27686_31_gram162_run0_eq

def box27686_31_gram162 : Tree 12 := .close 2 0x41737341
private theorem box27686_31_gram162_checked : box27686_31_gram162.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram160_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram162_run (by decide +kernel)

def box27686_31_gram160 : Tree 12 := .split 0 0x0 1 7 (-131267027983806) box27686_31_gram161 box27686_31_gram162
private theorem box27686_31_gram160_checked : box27686_31_gram160.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram159_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram160_run box27686_31_gram160_left_eq box27686_31_gram160_right_eq box27686_31_gram161_checked box27686_31_gram162_checked

private def box27686_31_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram159_right.bind (run row27686Orientation.signs 2 0x98319173))).map Grid.toRows)
private def box27686_31_gram163_run0 : Option (Grid 12) := box27686_31_gram163_run0Rows.map Grid.ofRows
private theorem box27686_31_gram163_run0_eq : (box27686_31_gram159_right.bind (run row27686Orientation.signs 2 0x98319173)) = box27686_31_gram163_run0 := by decide +kernel

private theorem box27686_31_gram163_run : box27686_31_gram159_right.bind (run row27686Orientation.signs 2 0x98319173) = box27686_31_gram163_run0 :=
  box27686_31_gram163_run0_eq

private def box27686_31_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram163_run0 0 0 1 7 (-131267027983806) false).map Grid.toRows)
private def box27686_31_gram163_left : Option (Grid 12) := box27686_31_gram163_leftRows.map Grid.ofRows
private theorem box27686_31_gram163_left_eq : splitChild? row27686Orientation.signs box27686_31_gram163_run0 0 0 1 7 (-131267027983806) false = box27686_31_gram163_left := by decide +kernel

private def box27686_31_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram163_run0 0 0 1 7 (-131267027983806) true).map Grid.toRows)
private def box27686_31_gram163_right : Option (Grid 12) := box27686_31_gram163_rightRows.map Grid.ofRows
private theorem box27686_31_gram163_right_eq : splitChild? row27686Orientation.signs box27686_31_gram163_run0 0 0 1 7 (-131267027983806) true = box27686_31_gram163_right := by decide +kernel

private def box27686_31_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram163_left.bind (run row27686Orientation.signs 21 0x87939840974080a3849391739073809198718471a04184314031974087a3a0739073a471a37143717031))).map Grid.toRows)
private def box27686_31_gram164_run0 : Option (Grid 12) := box27686_31_gram164_run0Rows.map Grid.ofRows
private theorem box27686_31_gram164_run0_eq : (box27686_31_gram163_left.bind (run row27686Orientation.signs 21 0x87939840974080a3849391739073809198718471a04184314031974087a3a0739073a471a37143717031)) = box27686_31_gram164_run0 := by decide +kernel

private theorem box27686_31_gram164_run : box27686_31_gram163_left.bind (run row27686Orientation.signs 21 0x87939840974080a3849391739073809198718471a04184314031974087a3a0739073a471a37143717031) = box27686_31_gram164_run0 :=
  box27686_31_gram164_run0_eq

private def box27686_31_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram164_run0 0 0 1 10 (131267027983804) false).map Grid.toRows)
private def box27686_31_gram164_left : Option (Grid 12) := box27686_31_gram164_leftRows.map Grid.ofRows
private theorem box27686_31_gram164_left_eq : splitChild? row27686Orientation.signs box27686_31_gram164_run0 0 0 1 10 (131267027983804) false = box27686_31_gram164_left := by decide +kernel

private def box27686_31_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram164_run0 0 0 1 10 (131267027983804) true).map Grid.toRows)
private def box27686_31_gram164_right : Option (Grid 12) := box27686_31_gram164_rightRows.map Grid.ofRows
private theorem box27686_31_gram164_right_eq : splitChild? row27686Orientation.signs box27686_31_gram164_run0 0 0 1 10 (131267027983804) true = box27686_31_gram164_right := by decide +kernel

private def box27686_31_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram164_left.bind (run row27686Orientation.signs 2 0x73a8a371))).map Grid.toRows)
private def box27686_31_gram165_run0 : Option (Grid 12) := box27686_31_gram165_run0Rows.map Grid.ofRows
private theorem box27686_31_gram165_run0_eq : (box27686_31_gram164_left.bind (run row27686Orientation.signs 2 0x73a8a371)) = box27686_31_gram165_run0 := by decide +kernel

private theorem box27686_31_gram165_run : box27686_31_gram164_left.bind (run row27686Orientation.signs 2 0x73a8a371) = box27686_31_gram165_run0 :=
  box27686_31_gram165_run0_eq

def box27686_31_gram165 : Tree 12 := .close 2 0x73a8a371
private theorem box27686_31_gram165_checked : box27686_31_gram165.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram164_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram165_run (by decide +kernel)

private def box27686_31_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram164_right.bind (run row27686Orientation.signs 32 0xb753b79197a097409140b3a940a9a9b8b1a5b375a094ba93b793b573b173907397a1a091a341a490b3a9a9b8b7a8b375b783b573ba81a9409140b3a9b7a8b198b193ba83b783987381739073a940b3a9b39887a3a98398735371a341a041a940984087a380a375a1a471a371a041))).map Grid.toRows)
private def box27686_31_gram166_run0 : Option (Grid 12) := box27686_31_gram166_run0Rows.map Grid.ofRows
private theorem box27686_31_gram166_run0_eq : (box27686_31_gram164_right.bind (run row27686Orientation.signs 32 0xb753b79197a097409140b3a940a9a9b8b1a5b375a094ba93b793b573b173907397a1a091a341a490b3a9a9b8b7a8b375b783b573ba81a9409140b3a9b7a8b198b193ba83b783987381739073a940b3a9b39887a3a98398735371a341a041a940984087a380a375a1a471a371a041)) = box27686_31_gram166_run0 := by decide +kernel

private def box27686_31_gram166_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram166_run0.bind (run row27686Orientation.signs 23 0xb753b79197a097409140b3a940a9a9b8b1a5b375a094ba93b793b573b173907397a1a091a341a490b3a9a9b8b7a8))).map Grid.toRows)
private def box27686_31_gram166_run32 : Option (Grid 12) := box27686_31_gram166_run32Rows.map Grid.ofRows
private theorem box27686_31_gram166_run32_eq : (box27686_31_gram166_run0.bind (run row27686Orientation.signs 23 0xb753b79197a097409140b3a940a9a9b8b1a5b375a094ba93b793b573b173907397a1a091a341a490b3a9a9b8b7a8)) = box27686_31_gram166_run32 := by decide +kernel

private theorem box27686_31_gram166_run : box27686_31_gram164_right.bind (run row27686Orientation.signs 55 0xb753b79197a097409140b3a940a9a9b8b1a5b375a094ba93b793b573b173907397a1a091a341a490b3a9a9b8b7a8b375b783b573ba81a9409140b3a9b7a8b198b193ba83b783987381739073a940b3a9b39887a3a98398735371a341a041a940984087a380a375a1a471a371a041) = box27686_31_gram166_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0xb753b79197a097409140b3a940a9a9b8b1a5b375a094ba93b793b573b173907397a1a091a341a490b3a9a9b8b7a8b375b783b573ba81a9409140b3a9b7a8b198b193ba83b783987381739073a940b3a9b39887a3a98398735371a341a041a940984087a380a375a1a471a371a041 box27686_31_gram166_run0_eq (box27686_31_gram166_run32_eq)

def box27686_31_gram166 : Tree 12 := .close 55 0xb753b79197a097409140b3a940a9a9b8b1a5b375a094ba93b793b573b173907397a1a091a341a490b3a9a9b8b7a8b375b783b573ba81a9409140b3a9b7a8b198b193ba83b783987381739073a940b3a9b39887a3a98398735371a341a041a940984087a380a375a1a471a371a041
private theorem box27686_31_gram166_checked : box27686_31_gram166.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram164_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram166_run (by decide +kernel)

def box27686_31_gram164 : Tree 12 := .split 21 0x87939840974080a3849391739073809198718471a04184314031974087a3a0739073a471a37143717031 1 10 (131267027983804) box27686_31_gram165 box27686_31_gram166
private theorem box27686_31_gram164_checked : box27686_31_gram164.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram163_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram164_run box27686_31_gram164_left_eq box27686_31_gram164_right_eq box27686_31_gram165_checked box27686_31_gram166_checked

private def box27686_31_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram163_right.bind (run row27686Orientation.signs 19 0x879391739840974080a384939073809198718471a0414031974087a38493a471a37143717031))).map Grid.toRows)
private def box27686_31_gram167_run0 : Option (Grid 12) := box27686_31_gram167_run0Rows.map Grid.ofRows
private theorem box27686_31_gram167_run0_eq : (box27686_31_gram163_right.bind (run row27686Orientation.signs 19 0x879391739840974080a384939073809198718471a0414031974087a38493a471a37143717031)) = box27686_31_gram167_run0 := by decide +kernel

private theorem box27686_31_gram167_run : box27686_31_gram163_right.bind (run row27686Orientation.signs 19 0x879391739840974080a384939073809198718471a0414031974087a38493a471a37143717031) = box27686_31_gram167_run0 :=
  box27686_31_gram167_run0_eq

private def box27686_31_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram167_run0 0 0 1 10 (131267027983804) false).map Grid.toRows)
private def box27686_31_gram167_left : Option (Grid 12) := box27686_31_gram167_leftRows.map Grid.ofRows
private theorem box27686_31_gram167_left_eq : splitChild? row27686Orientation.signs box27686_31_gram167_run0 0 0 1 10 (131267027983804) false = box27686_31_gram167_left := by decide +kernel

private def box27686_31_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram167_run0 0 0 1 10 (131267027983804) true).map Grid.toRows)
private def box27686_31_gram167_right : Option (Grid 12) := box27686_31_gram167_rightRows.map Grid.ofRows
private theorem box27686_31_gram167_right_eq : splitChild? row27686Orientation.signs box27686_31_gram167_run0 0 0 1 10 (131267027983804) true = box27686_31_gram167_right := by decide +kernel

private def box27686_31_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram167_left.bind (run row27686Orientation.signs 12 0x30a7a387a09487a38793a983a083a371703173a8a471a371))).map Grid.toRows)
private def box27686_31_gram168_run0 : Option (Grid 12) := box27686_31_gram168_run0Rows.map Grid.ofRows
private theorem box27686_31_gram168_run0_eq : (box27686_31_gram167_left.bind (run row27686Orientation.signs 12 0x30a7a387a09487a38793a983a083a371703173a8a471a371)) = box27686_31_gram168_run0 := by decide +kernel

private theorem box27686_31_gram168_run : box27686_31_gram167_left.bind (run row27686Orientation.signs 12 0x30a7a387a09487a38793a983a083a371703173a8a471a371) = box27686_31_gram168_run0 :=
  box27686_31_gram168_run0_eq

def box27686_31_gram168 : Tree 12 := .close 12 0x30a7a387a09487a38793a983a083a371703173a8a471a371
private theorem box27686_31_gram168_checked : box27686_31_gram168.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram167_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram168_run (by decide +kernel)

private def box27686_31_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram167_right.bind (run row27686Orientation.signs 32 0xb753b791b3a9a9b8a3b8ba98b1a5b375ba93b793b193b573b7a8b375ba93b793b375b783b573b3a9a9b8b7a8ba81b781a9409140b398b198b1939083987381738091a0515031b39887a380a398735371a341a0415041984084a787a375a154a1a471a371))).map Grid.toRows)
private def box27686_31_gram169_run0 : Option (Grid 12) := box27686_31_gram169_run0Rows.map Grid.ofRows
private theorem box27686_31_gram169_run0_eq : (box27686_31_gram167_right.bind (run row27686Orientation.signs 32 0xb753b791b3a9a9b8a3b8ba98b1a5b375ba93b793b193b573b7a8b375ba93b793b375b783b573b3a9a9b8b7a8ba81b781a9409140b398b198b1939083987381738091a0515031b39887a380a398735371a341a0415041984084a787a375a154a1a471a371)) = box27686_31_gram169_run0 := by decide +kernel

private def box27686_31_gram169_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram169_run0.bind (run row27686Orientation.signs 18 0xb753b791b3a9a9b8a3b8ba98b1a5b375ba93b793b193b573b7a8b375ba93b793b375b783))).map Grid.toRows)
private def box27686_31_gram169_run32 : Option (Grid 12) := box27686_31_gram169_run32Rows.map Grid.ofRows
private theorem box27686_31_gram169_run32_eq : (box27686_31_gram169_run0.bind (run row27686Orientation.signs 18 0xb753b791b3a9a9b8a3b8ba98b1a5b375ba93b793b193b573b7a8b375ba93b793b375b783)) = box27686_31_gram169_run32 := by decide +kernel

private theorem box27686_31_gram169_run : box27686_31_gram167_right.bind (run row27686Orientation.signs 50 0xb753b791b3a9a9b8a3b8ba98b1a5b375ba93b793b193b573b7a8b375ba93b793b375b783b573b3a9a9b8b7a8ba81b781a9409140b398b198b1939083987381738091a0515031b39887a380a398735371a341a0415041984084a787a375a154a1a471a371) = box27686_31_gram169_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0xb753b791b3a9a9b8a3b8ba98b1a5b375ba93b793b193b573b7a8b375ba93b793b375b783b573b3a9a9b8b7a8ba81b781a9409140b398b198b1939083987381738091a0515031b39887a380a398735371a341a0415041984084a787a375a154a1a471a371 box27686_31_gram169_run0_eq (box27686_31_gram169_run32_eq)

def box27686_31_gram169 : Tree 12 := .close 50 0xb753b791b3a9a9b8a3b8ba98b1a5b375ba93b793b193b573b7a8b375ba93b793b375b783b573b3a9a9b8b7a8ba81b781a9409140b398b198b1939083987381738091a0515031b39887a380a398735371a341a0415041984084a787a375a154a1a471a371
private theorem box27686_31_gram169_checked : box27686_31_gram169.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram167_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram169_run (by decide +kernel)

def box27686_31_gram167 : Tree 12 := .split 19 0x879391739840974080a384939073809198718471a0414031974087a38493a471a37143717031 1 10 (131267027983804) box27686_31_gram168 box27686_31_gram169
private theorem box27686_31_gram167_checked : box27686_31_gram167.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram163_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram167_run box27686_31_gram167_left_eq box27686_31_gram167_right_eq box27686_31_gram168_checked box27686_31_gram169_checked

def box27686_31_gram163 : Tree 12 := .split 2 0x98319173 1 7 (-131267027983806) box27686_31_gram164 box27686_31_gram167
private theorem box27686_31_gram163_checked : box27686_31_gram163.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram159_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram163_run box27686_31_gram163_left_eq box27686_31_gram163_right_eq box27686_31_gram164_checked box27686_31_gram167_checked

def box27686_31_gram159 : Tree 12 := .split 0 0x0 3 7 (-36345323343147) box27686_31_gram160 box27686_31_gram163
private theorem box27686_31_gram159_checked : box27686_31_gram159.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram158_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram159_run box27686_31_gram159_left_eq box27686_31_gram159_right_eq box27686_31_gram160_checked box27686_31_gram163_checked

private def box27686_31_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram158_right.bind (run row27686Orientation.signs 3 0xa041a971a471))).map Grid.toRows)
private def box27686_31_gram170_run0 : Option (Grid 12) := box27686_31_gram170_run0Rows.map Grid.ofRows
private theorem box27686_31_gram170_run0_eq : (box27686_31_gram158_right.bind (run row27686Orientation.signs 3 0xa041a971a471)) = box27686_31_gram170_run0 := by decide +kernel

private theorem box27686_31_gram170_run : box27686_31_gram158_right.bind (run row27686Orientation.signs 3 0xa041a971a471) = box27686_31_gram170_run0 :=
  box27686_31_gram170_run0_eq

private def box27686_31_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram170_run0 0 0 3 7 (-36345323343147) false).map Grid.toRows)
private def box27686_31_gram170_left : Option (Grid 12) := box27686_31_gram170_leftRows.map Grid.ofRows
private theorem box27686_31_gram170_left_eq : splitChild? row27686Orientation.signs box27686_31_gram170_run0 0 0 3 7 (-36345323343147) false = box27686_31_gram170_left := by decide +kernel

private def box27686_31_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram170_run0 0 0 3 7 (-36345323343147) true).map Grid.toRows)
private def box27686_31_gram170_right : Option (Grid 12) := box27686_31_gram170_rightRows.map Grid.ofRows
private theorem box27686_31_gram170_right_eq : splitChild? row27686Orientation.signs box27686_31_gram170_run0 0 0 3 7 (-36345323343147) true = box27686_31_gram170_right := by decide +kernel

private def box27686_31_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram170_left.bind (run row27686Orientation.signs 26 0xb7a8ba81b1988793b1939873917397409140b398908398739840974084938091847140318430981087a380a39173a37143717031))).map Grid.toRows)
private def box27686_31_gram171_run0 : Option (Grid 12) := box27686_31_gram171_run0Rows.map Grid.ofRows
private theorem box27686_31_gram171_run0_eq : (box27686_31_gram170_left.bind (run row27686Orientation.signs 26 0xb7a8ba81b1988793b1939873917397409140b398908398739840974084938091847140318430981087a380a39173a37143717031)) = box27686_31_gram171_run0 := by decide +kernel

private theorem box27686_31_gram171_run : box27686_31_gram170_left.bind (run row27686Orientation.signs 26 0xb7a8ba81b1988793b1939873917397409140b398908398739840974084938091847140318430981087a380a39173a37143717031) = box27686_31_gram171_run0 :=
  box27686_31_gram171_run0_eq

private def box27686_31_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram171_run0 0 0 1 7 (-131267027983806) false).map Grid.toRows)
private def box27686_31_gram171_left : Option (Grid 12) := box27686_31_gram171_leftRows.map Grid.ofRows
private theorem box27686_31_gram171_left_eq : splitChild? row27686Orientation.signs box27686_31_gram171_run0 0 0 1 7 (-131267027983806) false = box27686_31_gram171_left := by decide +kernel

private def box27686_31_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram171_run0 0 0 1 7 (-131267027983806) true).map Grid.toRows)
private def box27686_31_gram171_right : Option (Grid 12) := box27686_31_gram171_rightRows.map Grid.ofRows
private theorem box27686_31_gram171_right_eq : splitChild? row27686Orientation.signs box27686_31_gram171_run0 0 0 1 7 (-131267027983806) true = box27686_31_gram171_right := by decide +kernel

private def box27686_31_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram171_left.bind (run row27686Orientation.signs 25 0xb197b1a597a3b783b5739173b753ba81b7815371b3a9a9b8b7a8b19887a38793a9739873b573974375a1b781a37143717341))).map Grid.toRows)
private def box27686_31_gram172_run0 : Option (Grid 12) := box27686_31_gram172_run0Rows.map Grid.ofRows
private theorem box27686_31_gram172_run0_eq : (box27686_31_gram171_left.bind (run row27686Orientation.signs 25 0xb197b1a597a3b783b5739173b753ba81b7815371b3a9a9b8b7a8b19887a38793a9739873b573974375a1b781a37143717341)) = box27686_31_gram172_run0 := by decide +kernel

private theorem box27686_31_gram172_run : box27686_31_gram171_left.bind (run row27686Orientation.signs 25 0xb197b1a597a3b783b5739173b753ba81b7815371b3a9a9b8b7a8b19887a38793a9739873b573974375a1b781a37143717341) = box27686_31_gram172_run0 :=
  box27686_31_gram172_run0_eq

def box27686_31_gram172 : Tree 12 := .close 25 0xb197b1a597a3b783b5739173b753ba81b7815371b3a9a9b8b7a8b19887a38793a9739873b573974375a1b781a37143717341
private theorem box27686_31_gram172_checked : box27686_31_gram172.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram171_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram172_run (by decide +kernel)

private def box27686_31_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram171_right.bind (run row27686Orientation.signs 2 0x41737341))).map Grid.toRows)
private def box27686_31_gram173_run0 : Option (Grid 12) := box27686_31_gram173_run0Rows.map Grid.ofRows
private theorem box27686_31_gram173_run0_eq : (box27686_31_gram171_right.bind (run row27686Orientation.signs 2 0x41737341)) = box27686_31_gram173_run0 := by decide +kernel

private theorem box27686_31_gram173_run : box27686_31_gram171_right.bind (run row27686Orientation.signs 2 0x41737341) = box27686_31_gram173_run0 :=
  box27686_31_gram173_run0_eq

def box27686_31_gram173 : Tree 12 := .close 2 0x41737341
private theorem box27686_31_gram173_checked : box27686_31_gram173.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram171_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram173_run (by decide +kernel)

def box27686_31_gram171 : Tree 12 := .split 26 0xb7a8ba81b1988793b1939873917397409140b398908398739840974084938091847140318430981087a380a39173a37143717031 1 7 (-131267027983806) box27686_31_gram172 box27686_31_gram173
private theorem box27686_31_gram171_checked : box27686_31_gram171.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram170_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram171_run box27686_31_gram171_left_eq box27686_31_gram171_right_eq box27686_31_gram172_checked box27686_31_gram173_checked

private def box27686_31_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram170_right.bind (run row27686Orientation.signs 6 0x8493981087a380a39173a371))).map Grid.toRows)
private def box27686_31_gram174_run0 : Option (Grid 12) := box27686_31_gram174_run0Rows.map Grid.ofRows
private theorem box27686_31_gram174_run0_eq : (box27686_31_gram170_right.bind (run row27686Orientation.signs 6 0x8493981087a380a39173a371)) = box27686_31_gram174_run0 := by decide +kernel

private theorem box27686_31_gram174_run : box27686_31_gram170_right.bind (run row27686Orientation.signs 6 0x8493981087a380a39173a371) = box27686_31_gram174_run0 :=
  box27686_31_gram174_run0_eq

private def box27686_31_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram174_run0 0 0 1 7 (-131267027983806) false).map Grid.toRows)
private def box27686_31_gram174_left : Option (Grid 12) := box27686_31_gram174_leftRows.map Grid.ofRows
private theorem box27686_31_gram174_left_eq : splitChild? row27686Orientation.signs box27686_31_gram174_run0 0 0 1 7 (-131267027983806) false = box27686_31_gram174_left := by decide +kernel

private def box27686_31_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram174_run0 0 0 1 7 (-131267027983806) true).map Grid.toRows)
private def box27686_31_gram174_right : Option (Grid 12) := box27686_31_gram174_rightRows.map Grid.ofRows
private theorem box27686_31_gram174_right_eq : splitChild? row27686Orientation.signs box27686_31_gram174_run0 0 0 1 7 (-131267027983806) true = box27686_31_gram174_right := by decide +kernel

private def box27686_31_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram174_left.bind (run row27686Orientation.signs 32 0xb197b1a5917497a3b793b573b753b397a397b37597a3b783b573b3a9a9b8b7a8ba81b781b1988793b193917381739740b3988793a973987340319840974087a3907375a18471a37143717031))).map Grid.toRows)
private def box27686_31_gram175_run0 : Option (Grid 12) := box27686_31_gram175_run0Rows.map Grid.ofRows
private theorem box27686_31_gram175_run0_eq : (box27686_31_gram174_left.bind (run row27686Orientation.signs 32 0xb197b1a5917497a3b793b573b753b397a397b37597a3b783b573b3a9a9b8b7a8ba81b781b1988793b193917381739740b3988793a973987340319840974087a3907375a18471a37143717031)) = box27686_31_gram175_run0 := by decide +kernel

private def box27686_31_gram175_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram175_run0.bind (run row27686Orientation.signs 6 0xb197b1a5917497a3b793b573))).map Grid.toRows)
private def box27686_31_gram175_run32 : Option (Grid 12) := box27686_31_gram175_run32Rows.map Grid.ofRows
private theorem box27686_31_gram175_run32_eq : (box27686_31_gram175_run0.bind (run row27686Orientation.signs 6 0xb197b1a5917497a3b793b573)) = box27686_31_gram175_run32 := by decide +kernel

private theorem box27686_31_gram175_run : box27686_31_gram174_left.bind (run row27686Orientation.signs 38 0xb197b1a5917497a3b793b573b753b397a397b37597a3b783b573b3a9a9b8b7a8ba81b781b1988793b193917381739740b3988793a973987340319840974087a3907375a18471a37143717031) = box27686_31_gram175_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0xb197b1a5917497a3b793b573b753b397a397b37597a3b783b573b3a9a9b8b7a8ba81b781b1988793b193917381739740b3988793a973987340319840974087a3907375a18471a37143717031 box27686_31_gram175_run0_eq (box27686_31_gram175_run32_eq)

def box27686_31_gram175 : Tree 12 := .close 38 0xb197b1a5917497a3b793b573b753b397a397b37597a3b783b573b3a9a9b8b7a8ba81b781b1988793b193917381739740b3988793a973987340319840974087a3907375a18471a37143717031
private theorem box27686_31_gram175_checked : box27686_31_gram175.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram174_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram175_run (by decide +kernel)

private def box27686_31_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram174_right.bind (run row27686Orientation.signs 32 0x97a390a3b783b3a9a9b8b7a8b1988173ba81b398b1988793b193a97398739173817353719740b39875a387939873a0414031984087a380a3a0739073a4718471a37143717031))).map Grid.toRows)
private def box27686_31_gram176_run0 : Option (Grid 12) := box27686_31_gram176_run0Rows.map Grid.ofRows
private theorem box27686_31_gram176_run0_eq : (box27686_31_gram174_right.bind (run row27686Orientation.signs 32 0x97a390a3b783b3a9a9b8b7a8b1988173ba81b398b1988793b193a97398739173817353719740b39875a387939873a0414031984087a380a3a0739073a4718471a37143717031)) = box27686_31_gram176_run0 := by decide +kernel

private def box27686_31_gram176_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram176_run0.bind (run row27686Orientation.signs 3 0x97a390a3b783))).map Grid.toRows)
private def box27686_31_gram176_run32 : Option (Grid 12) := box27686_31_gram176_run32Rows.map Grid.ofRows
private theorem box27686_31_gram176_run32_eq : (box27686_31_gram176_run0.bind (run row27686Orientation.signs 3 0x97a390a3b783)) = box27686_31_gram176_run32 := by decide +kernel

private theorem box27686_31_gram176_run : box27686_31_gram174_right.bind (run row27686Orientation.signs 35 0x97a390a3b783b3a9a9b8b7a8b1988173ba81b398b1988793b193a97398739173817353719740b39875a387939873a0414031984087a380a3a0739073a4718471a37143717031) = box27686_31_gram176_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x97a390a3b783b3a9a9b8b7a8b1988173ba81b398b1988793b193a97398739173817353719740b39875a387939873a0414031984087a380a3a0739073a4718471a37143717031 box27686_31_gram176_run0_eq (box27686_31_gram176_run32_eq)

private def box27686_31_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram176_run32 0 0 1 10 (153676122173985) false).map Grid.toRows)
private def box27686_31_gram176_left : Option (Grid 12) := box27686_31_gram176_leftRows.map Grid.ofRows
private theorem box27686_31_gram176_left_eq : splitChild? row27686Orientation.signs box27686_31_gram176_run32 0 0 1 10 (153676122173985) false = box27686_31_gram176_left := by decide +kernel

private def box27686_31_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram176_run32 0 0 1 10 (153676122173985) true).map Grid.toRows)
private def box27686_31_gram176_right : Option (Grid 12) := box27686_31_gram176_rightRows.map Grid.ofRows
private theorem box27686_31_gram176_right_eq : splitChild? row27686Orientation.signs box27686_31_gram176_run32 0 0 1 10 (153676122173985) true = box27686_31_gram176_right := by decide +kernel

private def box27686_31_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram176_left.bind (run row27686Orientation.signs 28 0xa98398b1a3b9b197b1a5b375ba93b793b573a9409140b3a9b37597a375a390a3b7935371a041a940b3a9a9b8b7a8b375b57375a1ba81a471))).map Grid.toRows)
private def box27686_31_gram177_run0 : Option (Grid 12) := box27686_31_gram177_run0Rows.map Grid.ofRows
private theorem box27686_31_gram177_run0_eq : (box27686_31_gram176_left.bind (run row27686Orientation.signs 28 0xa98398b1a3b9b197b1a5b375ba93b793b573a9409140b3a9b37597a375a390a3b7935371a041a940b3a9a9b8b7a8b375b57375a1ba81a471)) = box27686_31_gram177_run0 := by decide +kernel

private theorem box27686_31_gram177_run : box27686_31_gram176_left.bind (run row27686Orientation.signs 28 0xa98398b1a3b9b197b1a5b375ba93b793b573a9409140b3a9b37597a375a390a3b7935371a041a940b3a9a9b8b7a8b375b57375a1ba81a471) = box27686_31_gram177_run0 :=
  box27686_31_gram177_run0_eq

def box27686_31_gram177 : Tree 12 := .close 28 0xa98398b1a3b9b197b1a5b375ba93b793b573a9409140b3a9b37597a375a390a3b7935371a041a940b3a9a9b8b7a8b375b57375a1ba81a471
private theorem box27686_31_gram177_checked : box27686_31_gram177.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram176_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram177_run (by decide +kernel)

private def box27686_31_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram176_right.bind (run row27686Orientation.signs 21 0x803181b991b8b1a5917497a380a39873b5738091a041b3a9a9b8b7a8ba9887a381a3a97375a1ba81a371))).map Grid.toRows)
private def box27686_31_gram178_run0 : Option (Grid 12) := box27686_31_gram178_run0Rows.map Grid.ofRows
private theorem box27686_31_gram178_run0_eq : (box27686_31_gram176_right.bind (run row27686Orientation.signs 21 0x803181b991b8b1a5917497a380a39873b5738091a041b3a9a9b8b7a8ba9887a381a3a97375a1ba81a371)) = box27686_31_gram178_run0 := by decide +kernel

private theorem box27686_31_gram178_run : box27686_31_gram176_right.bind (run row27686Orientation.signs 21 0x803181b991b8b1a5917497a380a39873b5738091a041b3a9a9b8b7a8ba9887a381a3a97375a1ba81a371) = box27686_31_gram178_run0 :=
  box27686_31_gram178_run0_eq

def box27686_31_gram178 : Tree 12 := .close 21 0x803181b991b8b1a5917497a380a39873b5738091a041b3a9a9b8b7a8ba9887a381a3a97375a1ba81a371
private theorem box27686_31_gram178_checked : box27686_31_gram178.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram176_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram178_run (by decide +kernel)

def box27686_31_gram176 : Tree 12 := .split 35 0x97a390a3b783b3a9a9b8b7a8b1988173ba81b398b1988793b193a97398739173817353719740b39875a387939873a0414031984087a380a3a0739073a4718471a37143717031 1 10 (153676122173985) box27686_31_gram177 box27686_31_gram178
private theorem box27686_31_gram176_checked : box27686_31_gram176.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram174_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram176_run box27686_31_gram176_left_eq box27686_31_gram176_right_eq box27686_31_gram177_checked box27686_31_gram178_checked

def box27686_31_gram174 : Tree 12 := .split 6 0x8493981087a380a39173a371 1 7 (-131267027983806) box27686_31_gram175 box27686_31_gram176
private theorem box27686_31_gram174_checked : box27686_31_gram174.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram170_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram174_run box27686_31_gram174_left_eq box27686_31_gram174_right_eq box27686_31_gram175_checked box27686_31_gram176_checked

def box27686_31_gram170 : Tree 12 := .split 3 0xa041a971a471 3 7 (-36345323343147) box27686_31_gram171 box27686_31_gram174
private theorem box27686_31_gram170_checked : box27686_31_gram170.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram158_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram170_run box27686_31_gram170_left_eq box27686_31_gram170_right_eq box27686_31_gram171_checked box27686_31_gram174_checked

def box27686_31_gram158 : Tree 12 := .split 7 0x9740a94197414031914343717031 1 10 (142471575078895) box27686_31_gram159 box27686_31_gram170
private theorem box27686_31_gram158_checked : box27686_31_gram158.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram140_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram158_run box27686_31_gram158_left_eq box27686_31_gram158_right_eq box27686_31_gram159_checked box27686_31_gram170_checked

def box27686_31_gram140 : Tree 12 := .split 1 0x4375 1 7 (-142471575078896) box27686_31_gram141 box27686_31_gram158
private theorem box27686_31_gram140_checked : box27686_31_gram140.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram132_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram140_run box27686_31_gram140_left_eq box27686_31_gram140_right_eq box27686_31_gram141_checked box27686_31_gram158_checked

def box27686_31_gram132 : Tree 12 := .split 3 0x75a154a1a471 3 7 (-48061712914222) box27686_31_gram133 box27686_31_gram140
private theorem box27686_31_gram132_checked : box27686_31_gram132.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram130_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram132_run box27686_31_gram132_left_eq box27686_31_gram132_right_eq box27686_31_gram133_checked box27686_31_gram140_checked

def box27686_31_gram130 : Tree 12 := .split 0 0x0 1 7 (-164880669269077) box27686_31_gram131 box27686_31_gram132
private theorem box27686_31_gram130_checked : box27686_31_gram130.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram129_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram130_run box27686_31_gram130_left_eq box27686_31_gram130_right_eq box27686_31_gram131_checked box27686_31_gram132_checked

private def box27686_31_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram129_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_31_gram179_run0 : Option (Grid 12) := box27686_31_gram179_run0Rows.map Grid.ofRows
private theorem box27686_31_gram179_run0_eq : (box27686_31_gram129_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_31_gram179_run0 := by decide +kernel

private theorem box27686_31_gram179_run : box27686_31_gram129_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_31_gram179_run0 :=
  box27686_31_gram179_run0_eq

def box27686_31_gram179 : Tree 12 := .close 1 0xa031
private theorem box27686_31_gram179_checked : box27686_31_gram179.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram129_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram179_run (by decide +kernel)

def box27686_31_gram129 : Tree 12 := .split 1 0x75a3 1 10 (164880669269076) box27686_31_gram130 box27686_31_gram179
theorem box27686_31_gram129_checked : box27686_31_gram129.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram128_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram129_run box27686_31_gram129_left_eq box27686_31_gram129_right_eq box27686_31_gram130_checked box27686_31_gram179_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
