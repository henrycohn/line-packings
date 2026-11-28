module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

/-! # Gram checks for row 27686 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_29_gram129_run : box27686_29_gram123_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram123_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram123_right

private def box27686_29_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram123_right 0 0 1 10 (164328847472839) false).map Grid.toRows)
private def box27686_29_gram129_left : Option (Grid 12) := box27686_29_gram129_leftRows.map Grid.ofRows
private theorem box27686_29_gram129_left_eq : splitChild? row27686Orientation.signs box27686_29_gram123_right 0 0 1 10 (164328847472839) false = box27686_29_gram129_left := by decide +kernel

private def box27686_29_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram123_right 0 0 1 10 (164328847472839) true).map Grid.toRows)
private def box27686_29_gram129_right : Option (Grid 12) := box27686_29_gram129_rightRows.map Grid.ofRows
private theorem box27686_29_gram129_right_eq : splitChild? row27686Orientation.signs box27686_29_gram123_right 0 0 1 10 (164328847472839) true = box27686_29_gram129_right := by decide +kernel

private def box27686_29_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram129_left.bind (run row27686Orientation.signs 3 0x75a154a1a471))).map Grid.toRows)
private def box27686_29_gram130_run0 : Option (Grid 12) := box27686_29_gram130_run0Rows.map Grid.ofRows
private theorem box27686_29_gram130_run0_eq : (box27686_29_gram129_left.bind (run row27686Orientation.signs 3 0x75a154a1a471)) = box27686_29_gram130_run0 := by decide +kernel

private theorem box27686_29_gram130_run : box27686_29_gram129_left.bind (run row27686Orientation.signs 3 0x75a154a1a471) = box27686_29_gram130_run0 :=
  box27686_29_gram130_run0_eq

private def box27686_29_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram130_run0 0 0 3 7 (-49098877097051) false).map Grid.toRows)
private def box27686_29_gram130_left : Option (Grid 12) := box27686_29_gram130_leftRows.map Grid.ofRows
private theorem box27686_29_gram130_left_eq : splitChild? row27686Orientation.signs box27686_29_gram130_run0 0 0 3 7 (-49098877097051) false = box27686_29_gram130_left := by decide +kernel

private def box27686_29_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram130_run0 0 0 3 7 (-49098877097051) true).map Grid.toRows)
private def box27686_29_gram130_right : Option (Grid 12) := box27686_29_gram130_rightRows.map Grid.ofRows
private theorem box27686_29_gram130_right_eq : splitChild? row27686Orientation.signs box27686_29_gram130_run0 0 0 3 7 (-49098877097051) true = box27686_29_gram130_right := by decide +kernel

private def box27686_29_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram130_left.bind (run row27686Orientation.signs 32 0x7143437173417143437173417143437173417143437173417143437173417143437173417143437173417143437173417143437173417143437173417143437173414375))).map Grid.toRows)
private def box27686_29_gram131_run0 : Option (Grid 12) := box27686_29_gram131_run0Rows.map Grid.ofRows
private theorem box27686_29_gram131_run0_eq : (box27686_29_gram130_left.bind (run row27686Orientation.signs 32 0x7143437173417143437173417143437173417143437173417143437173417143437173417143437173417143437173417143437173417143437173417143437173414375)) = box27686_29_gram131_run0 := by decide +kernel

private def box27686_29_gram131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram131_run0.bind (run row27686Orientation.signs 2 0x71434371))).map Grid.toRows)
private def box27686_29_gram131_run32 : Option (Grid 12) := box27686_29_gram131_run32Rows.map Grid.ofRows
private theorem box27686_29_gram131_run32_eq : (box27686_29_gram131_run0.bind (run row27686Orientation.signs 2 0x71434371)) = box27686_29_gram131_run32 := by decide +kernel

private theorem box27686_29_gram131_run : box27686_29_gram130_left.bind (run row27686Orientation.signs 34 0x7143437173417143437173417143437173417143437173417143437173417143437173417143437173417143437173417143437173417143437173417143437173414375) = box27686_29_gram131_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x7143437173417143437173417143437173417143437173417143437173417143437173417143437173417143437173417143437173417143437173417143437173414375 box27686_29_gram131_run0_eq (box27686_29_gram131_run32_eq)

private def box27686_29_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram131_run32 0 0 1 10 (141828560338006) false).map Grid.toRows)
private def box27686_29_gram131_left : Option (Grid 12) := box27686_29_gram131_leftRows.map Grid.ofRows
private theorem box27686_29_gram131_left_eq : splitChild? row27686Orientation.signs box27686_29_gram131_run32 0 0 1 10 (141828560338006) false = box27686_29_gram131_left := by decide +kernel

private def box27686_29_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram131_run32 0 0 1 10 (141828560338006) true).map Grid.toRows)
private def box27686_29_gram131_right : Option (Grid 12) := box27686_29_gram131_rightRows.map Grid.ofRows
private theorem box27686_29_gram131_right_eq : splitChild? row27686Orientation.signs box27686_29_gram131_run32 0 0 1 10 (141828560338006) true = box27686_29_gram131_right := by decide +kernel

private def box27686_29_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram131_left.bind (run row27686Orientation.signs 7 0x4173437173414173714343717341))).map Grid.toRows)
private def box27686_29_gram132_run0 : Option (Grid 12) := box27686_29_gram132_run0Rows.map Grid.ofRows
private theorem box27686_29_gram132_run0_eq : (box27686_29_gram131_left.bind (run row27686Orientation.signs 7 0x4173437173414173714343717341)) = box27686_29_gram132_run0 := by decide +kernel

private theorem box27686_29_gram132_run : box27686_29_gram131_left.bind (run row27686Orientation.signs 7 0x4173437173414173714343717341) = box27686_29_gram132_run0 :=
  box27686_29_gram132_run0_eq

def box27686_29_gram132 : Tree 12 := .close 7 0x4173437173414173714343717341
private theorem box27686_29_gram132_checked : box27686_29_gram132.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram131_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram132_run (by decide +kernel)

private def box27686_29_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram131_right.bind (run row27686Orientation.signs 7 0x4173437173414173714343717341))).map Grid.toRows)
private def box27686_29_gram133_run0 : Option (Grid 12) := box27686_29_gram133_run0Rows.map Grid.ofRows
private theorem box27686_29_gram133_run0_eq : (box27686_29_gram131_right.bind (run row27686Orientation.signs 7 0x4173437173414173714343717341)) = box27686_29_gram133_run0 := by decide +kernel

private theorem box27686_29_gram133_run : box27686_29_gram131_right.bind (run row27686Orientation.signs 7 0x4173437173414173714343717341) = box27686_29_gram133_run0 :=
  box27686_29_gram133_run0_eq

def box27686_29_gram133 : Tree 12 := .close 7 0x4173437173414173714343717341
private theorem box27686_29_gram133_checked : box27686_29_gram133.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram131_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram133_run (by decide +kernel)

def box27686_29_gram131 : Tree 12 := .split 34 0x7143437173417143437173417143437173417143437173417143437173417143437173417143437173417143437173417143437173417143437173417143437173414375 1 10 (141828560338006) box27686_29_gram132 box27686_29_gram133
private theorem box27686_29_gram131_checked : box27686_29_gram131.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram130_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram131_run box27686_29_gram131_left_eq box27686_29_gram131_right_eq box27686_29_gram132_checked box27686_29_gram133_checked

private def box27686_29_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram130_right.bind (run row27686Orientation.signs 1 0x4375))).map Grid.toRows)
private def box27686_29_gram134_run0 : Option (Grid 12) := box27686_29_gram134_run0Rows.map Grid.ofRows
private theorem box27686_29_gram134_run0_eq : (box27686_29_gram130_right.bind (run row27686Orientation.signs 1 0x4375)) = box27686_29_gram134_run0 := by decide +kernel

private theorem box27686_29_gram134_run : box27686_29_gram130_right.bind (run row27686Orientation.signs 1 0x4375) = box27686_29_gram134_run0 :=
  box27686_29_gram134_run0_eq

private def box27686_29_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram134_run0 0 0 1 7 (-141828560338007) false).map Grid.toRows)
private def box27686_29_gram134_left : Option (Grid 12) := box27686_29_gram134_leftRows.map Grid.ofRows
private theorem box27686_29_gram134_left_eq : splitChild? row27686Orientation.signs box27686_29_gram134_run0 0 0 1 7 (-141828560338007) false = box27686_29_gram134_left := by decide +kernel

private def box27686_29_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram134_run0 0 0 1 7 (-141828560338007) true).map Grid.toRows)
private def box27686_29_gram134_right : Option (Grid 12) := box27686_29_gram134_rightRows.map Grid.ofRows
private theorem box27686_29_gram134_right_eq : splitChild? row27686Orientation.signs box27686_29_gram134_run0 0 0 1 7 (-141828560338007) true = box27686_29_gram134_right := by decide +kernel

private def box27686_29_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram134_left.bind (run row27686Orientation.signs 5 0x97404031437197417031))).map Grid.toRows)
private def box27686_29_gram135_run0 : Option (Grid 12) := box27686_29_gram135_run0Rows.map Grid.ofRows
private theorem box27686_29_gram135_run0_eq : (box27686_29_gram134_left.bind (run row27686Orientation.signs 5 0x97404031437197417031)) = box27686_29_gram135_run0 := by decide +kernel

private theorem box27686_29_gram135_run : box27686_29_gram134_left.bind (run row27686Orientation.signs 5 0x97404031437197417031) = box27686_29_gram135_run0 :=
  box27686_29_gram135_run0_eq

private def box27686_29_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram135_run0 0 0 1 10 (141828560338006) false).map Grid.toRows)
private def box27686_29_gram135_left : Option (Grid 12) := box27686_29_gram135_leftRows.map Grid.ofRows
private theorem box27686_29_gram135_left_eq : splitChild? row27686Orientation.signs box27686_29_gram135_run0 0 0 1 10 (141828560338006) false = box27686_29_gram135_left := by decide +kernel

private def box27686_29_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram135_run0 0 0 1 10 (141828560338006) true).map Grid.toRows)
private def box27686_29_gram135_right : Option (Grid 12) := box27686_29_gram135_rightRows.map Grid.ofRows
private theorem box27686_29_gram135_right_eq : splitChild? row27686Orientation.signs box27686_29_gram135_run0 0 0 1 10 (141828560338006) true = box27686_29_gram135_right := by decide +kernel

private def box27686_29_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram135_left.bind (run row27686Orientation.signs 2 0xa041a471))).map Grid.toRows)
private def box27686_29_gram136_run0 : Option (Grid 12) := box27686_29_gram136_run0Rows.map Grid.ofRows
private theorem box27686_29_gram136_run0_eq : (box27686_29_gram135_left.bind (run row27686Orientation.signs 2 0xa041a471)) = box27686_29_gram136_run0 := by decide +kernel

private theorem box27686_29_gram136_run : box27686_29_gram135_left.bind (run row27686Orientation.signs 2 0xa041a471) = box27686_29_gram136_run0 :=
  box27686_29_gram136_run0_eq

private def box27686_29_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram136_run0 0 0 3 7 (-37352136240708) false).map Grid.toRows)
private def box27686_29_gram136_left : Option (Grid 12) := box27686_29_gram136_leftRows.map Grid.ofRows
private theorem box27686_29_gram136_left_eq : splitChild? row27686Orientation.signs box27686_29_gram136_run0 0 0 3 7 (-37352136240708) false = box27686_29_gram136_left := by decide +kernel

private def box27686_29_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram136_run0 0 0 3 7 (-37352136240708) true).map Grid.toRows)
private def box27686_29_gram136_right : Option (Grid 12) := box27686_29_gram136_rightRows.map Grid.ofRows
private theorem box27686_29_gram136_right_eq : splitChild? row27686Orientation.signs box27686_29_gram136_run0 0 0 3 7 (-37352136240708) true = box27686_29_gram136_right := by decide +kernel

private theorem box27686_29_gram137_run : box27686_29_gram136_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram136_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram136_left

private def box27686_29_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram136_left 0 0 1 7 (-153078703905424) false).map Grid.toRows)
private def box27686_29_gram137_left : Option (Grid 12) := box27686_29_gram137_leftRows.map Grid.ofRows
private theorem box27686_29_gram137_left_eq : splitChild? row27686Orientation.signs box27686_29_gram136_left 0 0 1 7 (-153078703905424) false = box27686_29_gram137_left := by decide +kernel

private def box27686_29_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram136_left 0 0 1 7 (-153078703905424) true).map Grid.toRows)
private def box27686_29_gram137_right : Option (Grid 12) := box27686_29_gram137_rightRows.map Grid.ofRows
private theorem box27686_29_gram137_right_eq : splitChild? row27686Orientation.signs box27686_29_gram136_left 0 0 1 7 (-153078703905424) true = box27686_29_gram137_right := by decide +kernel

private def box27686_29_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram137_left.bind (run row27686Orientation.signs 8 0x73a887939870974087a380a3a3717031))).map Grid.toRows)
private def box27686_29_gram138_run0 : Option (Grid 12) := box27686_29_gram138_run0Rows.map Grid.ofRows
private theorem box27686_29_gram138_run0_eq : (box27686_29_gram137_left.bind (run row27686Orientation.signs 8 0x73a887939870974087a380a3a3717031)) = box27686_29_gram138_run0 := by decide +kernel

private theorem box27686_29_gram138_run : box27686_29_gram137_left.bind (run row27686Orientation.signs 8 0x73a887939870974087a380a3a3717031) = box27686_29_gram138_run0 :=
  box27686_29_gram138_run0_eq

def box27686_29_gram138 : Tree 12 := .close 8 0x73a887939870974087a380a3a3717031
private theorem box27686_29_gram138_checked : box27686_29_gram138.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram137_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram138_run (by decide +kernel)

private def box27686_29_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram137_right.bind (run row27686Orientation.signs 9 0x73a887939870974087a380a3a37173417031))).map Grid.toRows)
private def box27686_29_gram139_run0 : Option (Grid 12) := box27686_29_gram139_run0Rows.map Grid.ofRows
private theorem box27686_29_gram139_run0_eq : (box27686_29_gram137_right.bind (run row27686Orientation.signs 9 0x73a887939870974087a380a3a37173417031)) = box27686_29_gram139_run0 := by decide +kernel

private theorem box27686_29_gram139_run : box27686_29_gram137_right.bind (run row27686Orientation.signs 9 0x73a887939870974087a380a3a37173417031) = box27686_29_gram139_run0 :=
  box27686_29_gram139_run0_eq

def box27686_29_gram139 : Tree 12 := .close 9 0x73a887939870974087a380a3a37173417031
private theorem box27686_29_gram139_checked : box27686_29_gram139.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram137_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram139_run (by decide +kernel)

def box27686_29_gram137 : Tree 12 := .split 0 0x0 1 7 (-153078703905424) box27686_29_gram138 box27686_29_gram139
private theorem box27686_29_gram137_checked : box27686_29_gram137.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram136_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram137_run box27686_29_gram137_left_eq box27686_29_gram137_right_eq box27686_29_gram138_checked box27686_29_gram139_checked

private def box27686_29_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram136_right.bind (run row27686Orientation.signs 2 0x80919173))).map Grid.toRows)
private def box27686_29_gram140_run0 : Option (Grid 12) := box27686_29_gram140_run0Rows.map Grid.ofRows
private theorem box27686_29_gram140_run0_eq : (box27686_29_gram136_right.bind (run row27686Orientation.signs 2 0x80919173)) = box27686_29_gram140_run0 := by decide +kernel

private theorem box27686_29_gram140_run : box27686_29_gram136_right.bind (run row27686Orientation.signs 2 0x80919173) = box27686_29_gram140_run0 :=
  box27686_29_gram140_run0_eq

private def box27686_29_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram140_run0 0 0 1 7 (-153078703905424) false).map Grid.toRows)
private def box27686_29_gram140_left : Option (Grid 12) := box27686_29_gram140_leftRows.map Grid.ofRows
private theorem box27686_29_gram140_left_eq : splitChild? row27686Orientation.signs box27686_29_gram140_run0 0 0 1 7 (-153078703905424) false = box27686_29_gram140_left := by decide +kernel

private def box27686_29_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram140_run0 0 0 1 7 (-153078703905424) true).map Grid.toRows)
private def box27686_29_gram140_right : Option (Grid 12) := box27686_29_gram140_rightRows.map Grid.ofRows
private theorem box27686_29_gram140_right_eq : splitChild? row27686Orientation.signs box27686_29_gram140_run0 0 0 1 7 (-153078703905424) true = box27686_29_gram140_right := by decide +kernel

private def box27686_29_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram140_left.bind (run row27686Orientation.signs 8 0x73a887939870974087a380a3a3717031))).map Grid.toRows)
private def box27686_29_gram141_run0 : Option (Grid 12) := box27686_29_gram141_run0Rows.map Grid.ofRows
private theorem box27686_29_gram141_run0_eq : (box27686_29_gram140_left.bind (run row27686Orientation.signs 8 0x73a887939870974087a380a3a3717031)) = box27686_29_gram141_run0 := by decide +kernel

private theorem box27686_29_gram141_run : box27686_29_gram140_left.bind (run row27686Orientation.signs 8 0x73a887939870974087a380a3a3717031) = box27686_29_gram141_run0 :=
  box27686_29_gram141_run0_eq

def box27686_29_gram141 : Tree 12 := .close 8 0x73a887939870974087a380a3a3717031
private theorem box27686_29_gram141_checked : box27686_29_gram141.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram140_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram141_run (by decide +kernel)

private def box27686_29_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram140_right.bind (run row27686Orientation.signs 23 0x30a7a387a09487a38793a983a08398738091a371703173a8879340319870974087a380a39073a471a37143717031))).map Grid.toRows)
private def box27686_29_gram142_run0 : Option (Grid 12) := box27686_29_gram142_run0Rows.map Grid.ofRows
private theorem box27686_29_gram142_run0_eq : (box27686_29_gram140_right.bind (run row27686Orientation.signs 23 0x30a7a387a09487a38793a983a08398738091a371703173a8879340319870974087a380a39073a471a37143717031)) = box27686_29_gram142_run0 := by decide +kernel

private theorem box27686_29_gram142_run : box27686_29_gram140_right.bind (run row27686Orientation.signs 23 0x30a7a387a09487a38793a983a08398738091a371703173a8879340319870974087a380a39073a471a37143717031) = box27686_29_gram142_run0 :=
  box27686_29_gram142_run0_eq

def box27686_29_gram142 : Tree 12 := .close 23 0x30a7a387a09487a38793a983a08398738091a371703173a8879340319870974087a380a39073a471a37143717031
private theorem box27686_29_gram142_checked : box27686_29_gram142.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram140_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram142_run (by decide +kernel)

def box27686_29_gram140 : Tree 12 := .split 2 0x80919173 1 7 (-153078703905424) box27686_29_gram141 box27686_29_gram142
private theorem box27686_29_gram140_checked : box27686_29_gram140.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram136_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram140_run box27686_29_gram140_left_eq box27686_29_gram140_right_eq box27686_29_gram141_checked box27686_29_gram142_checked

def box27686_29_gram136 : Tree 12 := .split 2 0xa041a471 3 7 (-37352136240708) box27686_29_gram137 box27686_29_gram140
private theorem box27686_29_gram136_checked : box27686_29_gram136.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram135_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram136_run box27686_29_gram136_left_eq box27686_29_gram136_right_eq box27686_29_gram137_checked box27686_29_gram140_checked

private def box27686_29_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram135_right.bind (run row27686Orientation.signs 17 0x879380739870879380739870a94087a380a3a051a341a0415041a97354a1a471a341))).map Grid.toRows)
private def box27686_29_gram143_run0 : Option (Grid 12) := box27686_29_gram143_run0Rows.map Grid.ofRows
private theorem box27686_29_gram143_run0_eq : (box27686_29_gram135_right.bind (run row27686Orientation.signs 17 0x879380739870879380739870a94087a380a3a051a341a0415041a97354a1a471a341)) = box27686_29_gram143_run0 := by decide +kernel

private theorem box27686_29_gram143_run : box27686_29_gram135_right.bind (run row27686Orientation.signs 17 0x879380739870879380739870a94087a380a3a051a341a0415041a97354a1a471a341) = box27686_29_gram143_run0 :=
  box27686_29_gram143_run0_eq

private def box27686_29_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram143_run0 0 0 3 7 (-37352136240708) false).map Grid.toRows)
private def box27686_29_gram143_left : Option (Grid 12) := box27686_29_gram143_leftRows.map Grid.ofRows
private theorem box27686_29_gram143_left_eq : splitChild? row27686Orientation.signs box27686_29_gram143_run0 0 0 3 7 (-37352136240708) false = box27686_29_gram143_left := by decide +kernel

private def box27686_29_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram143_run0 0 0 3 7 (-37352136240708) true).map Grid.toRows)
private def box27686_29_gram143_right : Option (Grid 12) := box27686_29_gram143_rightRows.map Grid.ofRows
private theorem box27686_29_gram143_right_eq : splitChild? row27686Orientation.signs box27686_29_gram143_run0 0 0 3 7 (-37352136240708) true = box27686_29_gram143_right := by decide +kernel

private def box27686_29_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram143_left.bind (run row27686Orientation.signs 32 0x71a9a9b8917497a3ba939873a397b38797a387a3a973a341a490a9b8b7a8ba81b198b193b398987391739870974087a380a3879390738073a341a041403198709740879343717031))).map Grid.toRows)
private def box27686_29_gram144_run0 : Option (Grid 12) := box27686_29_gram144_run0Rows.map Grid.ofRows
private theorem box27686_29_gram144_run0_eq : (box27686_29_gram143_left.bind (run row27686Orientation.signs 32 0x71a9a9b8917497a3ba939873a397b38797a387a3a973a341a490a9b8b7a8ba81b198b193b398987391739870974087a380a3879390738073a341a041403198709740879343717031)) = box27686_29_gram144_run0 := by decide +kernel

private def box27686_29_gram144_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram144_run0.bind (run row27686Orientation.signs 4 0x71a9a9b8917497a3))).map Grid.toRows)
private def box27686_29_gram144_run32 : Option (Grid 12) := box27686_29_gram144_run32Rows.map Grid.ofRows
private theorem box27686_29_gram144_run32_eq : (box27686_29_gram144_run0.bind (run row27686Orientation.signs 4 0x71a9a9b8917497a3)) = box27686_29_gram144_run32 := by decide +kernel

private theorem box27686_29_gram144_run : box27686_29_gram143_left.bind (run row27686Orientation.signs 36 0x71a9a9b8917497a3ba939873a397b38797a387a3a973a341a490a9b8b7a8ba81b198b193b398987391739870974087a380a3879390738073a341a041403198709740879343717031) = box27686_29_gram144_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x71a9a9b8917497a3ba939873a397b38797a387a3a973a341a490a9b8b7a8ba81b198b193b398987391739870974087a380a3879390738073a341a041403198709740879343717031 box27686_29_gram144_run0_eq (box27686_29_gram144_run32_eq)

def box27686_29_gram144 : Tree 12 := .close 36 0x71a9a9b8917497a3ba939873a397b38797a387a3a973a341a490a9b8b7a8ba81b198b193b398987391739870974087a380a3879390738073a341a041403198709740879343717031
private theorem box27686_29_gram144_checked : box27686_29_gram144.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram143_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram144_run (by decide +kernel)

private def box27686_29_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram143_right.bind (run row27686Orientation.signs 10 0xb39898739870974087a387939073807370319870))).map Grid.toRows)
private def box27686_29_gram145_run0 : Option (Grid 12) := box27686_29_gram145_run0Rows.map Grid.ofRows
private theorem box27686_29_gram145_run0_eq : (box27686_29_gram143_right.bind (run row27686Orientation.signs 10 0xb39898739870974087a387939073807370319870)) = box27686_29_gram145_run0 := by decide +kernel

private theorem box27686_29_gram145_run : box27686_29_gram143_right.bind (run row27686Orientation.signs 10 0xb39898739870974087a387939073807370319870) = box27686_29_gram145_run0 :=
  box27686_29_gram145_run0_eq

private def box27686_29_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram145_run0 0 0 1 7 (-153078703905424) false).map Grid.toRows)
private def box27686_29_gram145_left : Option (Grid 12) := box27686_29_gram145_leftRows.map Grid.ofRows
private theorem box27686_29_gram145_left_eq : splitChild? row27686Orientation.signs box27686_29_gram145_run0 0 0 1 7 (-153078703905424) false = box27686_29_gram145_left := by decide +kernel

private def box27686_29_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram145_run0 0 0 1 7 (-153078703905424) true).map Grid.toRows)
private def box27686_29_gram145_right : Option (Grid 12) := box27686_29_gram145_rightRows.map Grid.ofRows
private theorem box27686_29_gram145_right_eq : splitChild? row27686Orientation.signs box27686_29_gram145_run0 0 0 1 7 (-153078703905424) true = box27686_29_gram145_right := by decide +kernel

private def box27686_29_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram145_left.bind (run row27686Orientation.signs 13 0x40a9a9b8ba81b198b193a97398739173974087a3a471a3717031))).map Grid.toRows)
private def box27686_29_gram146_run0 : Option (Grid 12) := box27686_29_gram146_run0Rows.map Grid.ofRows
private theorem box27686_29_gram146_run0_eq : (box27686_29_gram145_left.bind (run row27686Orientation.signs 13 0x40a9a9b8ba81b198b193a97398739173974087a3a471a3717031)) = box27686_29_gram146_run0 := by decide +kernel

private theorem box27686_29_gram146_run : box27686_29_gram145_left.bind (run row27686Orientation.signs 13 0x40a9a9b8ba81b198b193a97398739173974087a3a471a3717031) = box27686_29_gram146_run0 :=
  box27686_29_gram146_run0_eq

def box27686_29_gram146 : Tree 12 := .close 13 0x40a9a9b8ba81b198b193a97398739173974087a3a471a3717031
private theorem box27686_29_gram146_checked : box27686_29_gram146.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram145_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram146_run (by decide +kernel)

private def box27686_29_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram145_right.bind (run row27686Orientation.signs 22 0xa097a09497a39073703197a0a49073a9a9b8a9739873ba819740b198b19398739173817387a3a471a3717031))).map Grid.toRows)
private def box27686_29_gram147_run0 : Option (Grid 12) := box27686_29_gram147_run0Rows.map Grid.ofRows
private theorem box27686_29_gram147_run0_eq : (box27686_29_gram145_right.bind (run row27686Orientation.signs 22 0xa097a09497a39073703197a0a49073a9a9b8a9739873ba819740b198b19398739173817387a3a471a3717031)) = box27686_29_gram147_run0 := by decide +kernel

private theorem box27686_29_gram147_run : box27686_29_gram145_right.bind (run row27686Orientation.signs 22 0xa097a09497a39073703197a0a49073a9a9b8a9739873ba819740b198b19398739173817387a3a471a3717031) = box27686_29_gram147_run0 :=
  box27686_29_gram147_run0_eq

def box27686_29_gram147 : Tree 12 := .close 22 0xa097a09497a39073703197a0a49073a9a9b8a9739873ba819740b198b19398739173817387a3a471a3717031
private theorem box27686_29_gram147_checked : box27686_29_gram147.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram145_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram147_run (by decide +kernel)

def box27686_29_gram145 : Tree 12 := .split 10 0xb39898739870974087a387939073807370319870 1 7 (-153078703905424) box27686_29_gram146 box27686_29_gram147
private theorem box27686_29_gram145_checked : box27686_29_gram145.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram143_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram145_run box27686_29_gram145_left_eq box27686_29_gram145_right_eq box27686_29_gram146_checked box27686_29_gram147_checked

def box27686_29_gram143 : Tree 12 := .split 17 0x879380739870879380739870a94087a380a3a051a341a0415041a97354a1a471a341 3 7 (-37352136240708) box27686_29_gram144 box27686_29_gram145
private theorem box27686_29_gram143_checked : box27686_29_gram143.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram135_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram143_run box27686_29_gram143_left_eq box27686_29_gram143_right_eq box27686_29_gram144_checked box27686_29_gram145_checked

def box27686_29_gram135 : Tree 12 := .split 5 0x97404031437197417031 1 10 (141828560338006) box27686_29_gram136 box27686_29_gram143
private theorem box27686_29_gram135_checked : box27686_29_gram135.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram134_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram135_run box27686_29_gram135_left_eq box27686_29_gram135_right_eq box27686_29_gram136_checked box27686_29_gram143_checked

private def box27686_29_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram134_right.bind (run row27686Orientation.signs 9 0x91739740a941974173414031914343717031))).map Grid.toRows)
private def box27686_29_gram148_run0 : Option (Grid 12) := box27686_29_gram148_run0Rows.map Grid.ofRows
private theorem box27686_29_gram148_run0_eq : (box27686_29_gram134_right.bind (run row27686Orientation.signs 9 0x91739740a941974173414031914343717031)) = box27686_29_gram148_run0 := by decide +kernel

private theorem box27686_29_gram148_run : box27686_29_gram134_right.bind (run row27686Orientation.signs 9 0x91739740a941974173414031914343717031) = box27686_29_gram148_run0 :=
  box27686_29_gram148_run0_eq

private def box27686_29_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram148_run0 0 0 1 10 (141828560338006) false).map Grid.toRows)
private def box27686_29_gram148_left : Option (Grid 12) := box27686_29_gram148_leftRows.map Grid.ofRows
private theorem box27686_29_gram148_left_eq : splitChild? row27686Orientation.signs box27686_29_gram148_run0 0 0 1 10 (141828560338006) false = box27686_29_gram148_left := by decide +kernel

private def box27686_29_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram148_run0 0 0 1 10 (141828560338006) true).map Grid.toRows)
private def box27686_29_gram148_right : Option (Grid 12) := box27686_29_gram148_rightRows.map Grid.ofRows
private theorem box27686_29_gram148_right_eq : splitChild? row27686Orientation.signs box27686_29_gram148_run0 0 0 1 10 (141828560338006) true = box27686_29_gram148_right := by decide +kernel

private def box27686_29_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram148_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_29_gram149_run0 : Option (Grid 12) := box27686_29_gram149_run0Rows.map Grid.ofRows
private theorem box27686_29_gram149_run0_eq : (box27686_29_gram148_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_29_gram149_run0 := by decide +kernel

private theorem box27686_29_gram149_run : box27686_29_gram148_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_29_gram149_run0 :=
  box27686_29_gram149_run0_eq

private def box27686_29_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram149_run0 0 0 3 7 (-37063330826288) false).map Grid.toRows)
private def box27686_29_gram149_left : Option (Grid 12) := box27686_29_gram149_leftRows.map Grid.ofRows
private theorem box27686_29_gram149_left_eq : splitChild? row27686Orientation.signs box27686_29_gram149_run0 0 0 3 7 (-37063330826288) false = box27686_29_gram149_left := by decide +kernel

private def box27686_29_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram149_run0 0 0 3 7 (-37063330826288) true).map Grid.toRows)
private def box27686_29_gram149_right : Option (Grid 12) := box27686_29_gram149_rightRows.map Grid.ofRows
private theorem box27686_29_gram149_right_eq : splitChild? row27686Orientation.signs box27686_29_gram149_run0 0 0 3 7 (-37063330826288) true = box27686_29_gram149_right := by decide +kernel

private def box27686_29_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram149_left.bind (run row27686Orientation.signs 16 0x98408493984080a3849380918471a04198318431403187a391739743a3714371))).map Grid.toRows)
private def box27686_29_gram150_run0 : Option (Grid 12) := box27686_29_gram150_run0Rows.map Grid.ofRows
private theorem box27686_29_gram150_run0_eq : (box27686_29_gram149_left.bind (run row27686Orientation.signs 16 0x98408493984080a3849380918471a04198318431403187a391739743a3714371)) = box27686_29_gram150_run0 := by decide +kernel

private theorem box27686_29_gram150_run : box27686_29_gram149_left.bind (run row27686Orientation.signs 16 0x98408493984080a3849380918471a04198318431403187a391739743a3714371) = box27686_29_gram150_run0 :=
  box27686_29_gram150_run0_eq

private def box27686_29_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram150_run0 0 0 1 7 (-130578416770590) false).map Grid.toRows)
private def box27686_29_gram150_left : Option (Grid 12) := box27686_29_gram150_leftRows.map Grid.ofRows
private theorem box27686_29_gram150_left_eq : splitChild? row27686Orientation.signs box27686_29_gram150_run0 0 0 1 7 (-130578416770590) false = box27686_29_gram150_left := by decide +kernel

private def box27686_29_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram150_run0 0 0 1 7 (-130578416770590) true).map Grid.toRows)
private def box27686_29_gram150_right : Option (Grid 12) := box27686_29_gram150_rightRows.map Grid.ofRows
private theorem box27686_29_gram150_right_eq : splitChild? row27686Orientation.signs box27686_29_gram150_run0 0 0 1 7 (-130578416770590) true = box27686_29_gram150_right := by decide +kernel

private def box27686_29_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram150_left.bind (run row27686Orientation.signs 6 0x73a887939743a37143717341))).map Grid.toRows)
private def box27686_29_gram151_run0 : Option (Grid 12) := box27686_29_gram151_run0Rows.map Grid.ofRows
private theorem box27686_29_gram151_run0_eq : (box27686_29_gram150_left.bind (run row27686Orientation.signs 6 0x73a887939743a37143717341)) = box27686_29_gram151_run0 := by decide +kernel

private theorem box27686_29_gram151_run : box27686_29_gram150_left.bind (run row27686Orientation.signs 6 0x73a887939743a37143717341) = box27686_29_gram151_run0 :=
  box27686_29_gram151_run0_eq

def box27686_29_gram151 : Tree 12 := .close 6 0x73a887939743a37143717341
private theorem box27686_29_gram151_checked : box27686_29_gram151.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram150_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram151_run (by decide +kernel)

private def box27686_29_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram150_right.bind (run row27686Orientation.signs 3 0x714343717341))).map Grid.toRows)
private def box27686_29_gram152_run0 : Option (Grid 12) := box27686_29_gram152_run0Rows.map Grid.ofRows
private theorem box27686_29_gram152_run0_eq : (box27686_29_gram150_right.bind (run row27686Orientation.signs 3 0x714343717341)) = box27686_29_gram152_run0 := by decide +kernel

private theorem box27686_29_gram152_run : box27686_29_gram150_right.bind (run row27686Orientation.signs 3 0x714343717341) = box27686_29_gram152_run0 :=
  box27686_29_gram152_run0_eq

def box27686_29_gram152 : Tree 12 := .close 3 0x714343717341
private theorem box27686_29_gram152_checked : box27686_29_gram152.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram150_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram152_run (by decide +kernel)

def box27686_29_gram150 : Tree 12 := .split 16 0x98408493984080a3849380918471a04198318431403187a391739743a3714371 1 7 (-130578416770590) box27686_29_gram151 box27686_29_gram152
private theorem box27686_29_gram150_checked : box27686_29_gram150.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram149_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram150_run box27686_29_gram150_left_eq box27686_29_gram150_right_eq box27686_29_gram151_checked box27686_29_gram152_checked

private def box27686_29_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram149_right.bind (run row27686Orientation.signs 1 0x9831))).map Grid.toRows)
private def box27686_29_gram153_run0 : Option (Grid 12) := box27686_29_gram153_run0Rows.map Grid.ofRows
private theorem box27686_29_gram153_run0_eq : (box27686_29_gram149_right.bind (run row27686Orientation.signs 1 0x9831)) = box27686_29_gram153_run0 := by decide +kernel

private theorem box27686_29_gram153_run : box27686_29_gram149_right.bind (run row27686Orientation.signs 1 0x9831) = box27686_29_gram153_run0 :=
  box27686_29_gram153_run0_eq

private def box27686_29_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram153_run0 0 0 1 7 (-130578416770590) false).map Grid.toRows)
private def box27686_29_gram153_left : Option (Grid 12) := box27686_29_gram153_leftRows.map Grid.ofRows
private theorem box27686_29_gram153_left_eq : splitChild? row27686Orientation.signs box27686_29_gram153_run0 0 0 1 7 (-130578416770590) false = box27686_29_gram153_left := by decide +kernel

private def box27686_29_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram153_run0 0 0 1 7 (-130578416770590) true).map Grid.toRows)
private def box27686_29_gram153_right : Option (Grid 12) := box27686_29_gram153_rightRows.map Grid.ofRows
private theorem box27686_29_gram153_right_eq : splitChild? row27686Orientation.signs box27686_29_gram153_run0 0 0 1 7 (-130578416770590) true = box27686_29_gram153_right := by decide +kernel

private def box27686_29_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram153_left.bind (run row27686Orientation.signs 16 0x8793984097408493907380738091987184714031974087a38493a37143717031))).map Grid.toRows)
private def box27686_29_gram154_run0 : Option (Grid 12) := box27686_29_gram154_run0Rows.map Grid.ofRows
private theorem box27686_29_gram154_run0_eq : (box27686_29_gram153_left.bind (run row27686Orientation.signs 16 0x8793984097408493907380738091987184714031974087a38493a37143717031)) = box27686_29_gram154_run0 := by decide +kernel

private theorem box27686_29_gram154_run : box27686_29_gram153_left.bind (run row27686Orientation.signs 16 0x8793984097408493907380738091987184714031974087a38493a37143717031) = box27686_29_gram154_run0 :=
  box27686_29_gram154_run0_eq

private def box27686_29_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram154_run0 0 0 1 10 (130578416770589) false).map Grid.toRows)
private def box27686_29_gram154_left : Option (Grid 12) := box27686_29_gram154_leftRows.map Grid.ofRows
private theorem box27686_29_gram154_left_eq : splitChild? row27686Orientation.signs box27686_29_gram154_run0 0 0 1 10 (130578416770589) false = box27686_29_gram154_left := by decide +kernel

private def box27686_29_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram154_run0 0 0 1 10 (130578416770589) true).map Grid.toRows)
private def box27686_29_gram154_right : Option (Grid 12) := box27686_29_gram154_rightRows.map Grid.ofRows
private theorem box27686_29_gram154_right_eq : splitChild? row27686Orientation.signs box27686_29_gram154_run0 0 0 1 10 (130578416770589) true = box27686_29_gram154_right := by decide +kernel

private def box27686_29_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram154_left.bind (run row27686Orientation.signs 7 0xa097a094a983a083a471a371a041))).map Grid.toRows)
private def box27686_29_gram155_run0 : Option (Grid 12) := box27686_29_gram155_run0Rows.map Grid.ofRows
private theorem box27686_29_gram155_run0_eq : (box27686_29_gram154_left.bind (run row27686Orientation.signs 7 0xa097a094a983a083a471a371a041)) = box27686_29_gram155_run0 := by decide +kernel

private theorem box27686_29_gram155_run : box27686_29_gram154_left.bind (run row27686Orientation.signs 7 0xa097a094a983a083a471a371a041) = box27686_29_gram155_run0 :=
  box27686_29_gram155_run0_eq

def box27686_29_gram155 : Tree 12 := .close 7 0xa097a094a983a083a471a371a041
private theorem box27686_29_gram155_checked : box27686_29_gram155.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram154_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram155_run (by decide +kernel)

private def box27686_29_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram154_right.bind (run row27686Orientation.signs 10 0xa09790a4a094a983a073a371703173a8a341a471))).map Grid.toRows)
private def box27686_29_gram156_run0 : Option (Grid 12) := box27686_29_gram156_run0Rows.map Grid.ofRows
private theorem box27686_29_gram156_run0_eq : (box27686_29_gram154_right.bind (run row27686Orientation.signs 10 0xa09790a4a094a983a073a371703173a8a341a471)) = box27686_29_gram156_run0 := by decide +kernel

private theorem box27686_29_gram156_run : box27686_29_gram154_right.bind (run row27686Orientation.signs 10 0xa09790a4a094a983a073a371703173a8a341a471) = box27686_29_gram156_run0 :=
  box27686_29_gram156_run0_eq

def box27686_29_gram156 : Tree 12 := .close 10 0xa09790a4a094a983a073a371703173a8a341a471
private theorem box27686_29_gram156_checked : box27686_29_gram156.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram154_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram156_run (by decide +kernel)

def box27686_29_gram154 : Tree 12 := .split 16 0x8793984097408493907380738091987184714031974087a38493a37143717031 1 10 (130578416770589) box27686_29_gram155 box27686_29_gram156
private theorem box27686_29_gram154_checked : box27686_29_gram154.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram153_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram154_run box27686_29_gram154_left_eq box27686_29_gram154_right_eq box27686_29_gram155_checked box27686_29_gram156_checked

private def box27686_29_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram153_right.bind (run row27686Orientation.signs 21 0x8793b783917390739840974080a3879384939073809198718471a041403187a38493a471a37143717031))).map Grid.toRows)
private def box27686_29_gram157_run0 : Option (Grid 12) := box27686_29_gram157_run0Rows.map Grid.ofRows
private theorem box27686_29_gram157_run0_eq : (box27686_29_gram153_right.bind (run row27686Orientation.signs 21 0x8793b783917390739840974080a3879384939073809198718471a041403187a38493a471a37143717031)) = box27686_29_gram157_run0 := by decide +kernel

private theorem box27686_29_gram157_run : box27686_29_gram153_right.bind (run row27686Orientation.signs 21 0x8793b783917390739840974080a3879384939073809198718471a041403187a38493a471a37143717031) = box27686_29_gram157_run0 :=
  box27686_29_gram157_run0_eq

private def box27686_29_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram157_run0 0 0 1 10 (130578416770589) false).map Grid.toRows)
private def box27686_29_gram157_left : Option (Grid 12) := box27686_29_gram157_leftRows.map Grid.ofRows
private theorem box27686_29_gram157_left_eq : splitChild? row27686Orientation.signs box27686_29_gram157_run0 0 0 1 10 (130578416770589) false = box27686_29_gram157_left := by decide +kernel

private def box27686_29_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram157_run0 0 0 1 10 (130578416770589) true).map Grid.toRows)
private def box27686_29_gram157_right : Option (Grid 12) := box27686_29_gram157_rightRows.map Grid.ofRows
private theorem box27686_29_gram157_right_eq : splitChild? row27686Orientation.signs box27686_29_gram157_run0 0 0 1 10 (130578416770589) true = box27686_29_gram157_right := by decide +kernel

private def box27686_29_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram157_left.bind (run row27686Orientation.signs 2 0x73a8a371))).map Grid.toRows)
private def box27686_29_gram158_run0 : Option (Grid 12) := box27686_29_gram158_run0Rows.map Grid.ofRows
private theorem box27686_29_gram158_run0_eq : (box27686_29_gram157_left.bind (run row27686Orientation.signs 2 0x73a8a371)) = box27686_29_gram158_run0 := by decide +kernel

private theorem box27686_29_gram158_run : box27686_29_gram157_left.bind (run row27686Orientation.signs 2 0x73a8a371) = box27686_29_gram158_run0 :=
  box27686_29_gram158_run0_eq

def box27686_29_gram158 : Tree 12 := .close 2 0x73a8a371
private theorem box27686_29_gram158_checked : box27686_29_gram158.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram157_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram158_run (by decide +kernel)

private def box27686_29_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram157_right.bind (run row27686Orientation.signs 32 0xa3b9a3b8ba98b375ba93b793b573b3a9a9b8b7a8b375ba93b793b573ba81a940b7a8b198b375b193ba83b7839873b573b3a9b398b79497a387a3a98398735371a341a041a94087a3a07375a1a471a371a341a041))).map Grid.toRows)
private def box27686_29_gram159_run0 : Option (Grid 12) := box27686_29_gram159_run0Rows.map Grid.ofRows
private theorem box27686_29_gram159_run0_eq : (box27686_29_gram157_right.bind (run row27686Orientation.signs 32 0xa3b9a3b8ba98b375ba93b793b573b3a9a9b8b7a8b375ba93b793b573ba81a940b7a8b198b375b193ba83b7839873b573b3a9b398b79497a387a3a98398735371a341a041a94087a3a07375a1a471a371a341a041)) = box27686_29_gram159_run0 := by decide +kernel

private def box27686_29_gram159_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram159_run0.bind (run row27686Orientation.signs 10 0xa3b9a3b8ba98b375ba93b793b573b3a9a9b8b7a8))).map Grid.toRows)
private def box27686_29_gram159_run32 : Option (Grid 12) := box27686_29_gram159_run32Rows.map Grid.ofRows
private theorem box27686_29_gram159_run32_eq : (box27686_29_gram159_run0.bind (run row27686Orientation.signs 10 0xa3b9a3b8ba98b375ba93b793b573b3a9a9b8b7a8)) = box27686_29_gram159_run32 := by decide +kernel

private theorem box27686_29_gram159_run : box27686_29_gram157_right.bind (run row27686Orientation.signs 42 0xa3b9a3b8ba98b375ba93b793b573b3a9a9b8b7a8b375ba93b793b573ba81a940b7a8b198b375b193ba83b7839873b573b3a9b398b79497a387a3a98398735371a341a041a94087a3a07375a1a471a371a341a041) = box27686_29_gram159_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0xa3b9a3b8ba98b375ba93b793b573b3a9a9b8b7a8b375ba93b793b573ba81a940b7a8b198b375b193ba83b7839873b573b3a9b398b79497a387a3a98398735371a341a041a94087a3a07375a1a471a371a341a041 box27686_29_gram159_run0_eq (box27686_29_gram159_run32_eq)

def box27686_29_gram159 : Tree 12 := .close 42 0xa3b9a3b8ba98b375ba93b793b573b3a9a9b8b7a8b375ba93b793b573ba81a940b7a8b198b375b193ba83b7839873b573b3a9b398b79497a387a3a98398735371a341a041a94087a3a07375a1a471a371a341a041
private theorem box27686_29_gram159_checked : box27686_29_gram159.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram157_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram159_run (by decide +kernel)

def box27686_29_gram157 : Tree 12 := .split 21 0x8793b783917390739840974080a3879384939073809198718471a041403187a38493a471a37143717031 1 10 (130578416770589) box27686_29_gram158 box27686_29_gram159
private theorem box27686_29_gram157_checked : box27686_29_gram157.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram153_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram157_run box27686_29_gram157_left_eq box27686_29_gram157_right_eq box27686_29_gram158_checked box27686_29_gram159_checked

def box27686_29_gram153 : Tree 12 := .split 1 0x9831 1 7 (-130578416770590) box27686_29_gram154 box27686_29_gram157
private theorem box27686_29_gram153_checked : box27686_29_gram153.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram149_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram153_run box27686_29_gram153_left_eq box27686_29_gram153_right_eq box27686_29_gram154_checked box27686_29_gram157_checked

def box27686_29_gram149 : Tree 12 := .split 1 0xa471 3 7 (-37063330826288) box27686_29_gram150 box27686_29_gram153
private theorem box27686_29_gram149_checked : box27686_29_gram149.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram148_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram149_run box27686_29_gram149_left_eq box27686_29_gram149_right_eq box27686_29_gram150_checked box27686_29_gram153_checked

private def box27686_29_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram148_right.bind (run row27686Orientation.signs 15 0x984084939840847187938493981087a380a38091a341a04175a1a971a471))).map Grid.toRows)
private def box27686_29_gram160_run0 : Option (Grid 12) := box27686_29_gram160_run0Rows.map Grid.ofRows
private theorem box27686_29_gram160_run0_eq : (box27686_29_gram148_right.bind (run row27686Orientation.signs 15 0x984084939840847187938493981087a380a38091a341a04175a1a971a471)) = box27686_29_gram160_run0 := by decide +kernel

private theorem box27686_29_gram160_run : box27686_29_gram148_right.bind (run row27686Orientation.signs 15 0x984084939840847187938493981087a380a38091a341a04175a1a971a471) = box27686_29_gram160_run0 :=
  box27686_29_gram160_run0_eq

private def box27686_29_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram160_run0 0 0 3 7 (-37063330826288) false).map Grid.toRows)
private def box27686_29_gram160_left : Option (Grid 12) := box27686_29_gram160_leftRows.map Grid.ofRows
private theorem box27686_29_gram160_left_eq : splitChild? row27686Orientation.signs box27686_29_gram160_run0 0 0 3 7 (-37063330826288) false = box27686_29_gram160_left := by decide +kernel

private def box27686_29_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram160_run0 0 0 3 7 (-37063330826288) true).map Grid.toRows)
private def box27686_29_gram160_right : Option (Grid 12) := box27686_29_gram160_rightRows.map Grid.ofRows
private theorem box27686_29_gram160_right_eq : splitChild? row27686Orientation.signs box27686_29_gram160_run0 0 0 3 7 (-37063330826288) true = box27686_29_gram160_right := by decide +kernel

private def box27686_29_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram160_left.bind (run row27686Orientation.signs 32 0xa9b89873ba8187a3b173a341a490a9b8b7a8b397b7839873ba81b397b783b173b397b387b783b7a8b39797a387a3a341a490a9b8b7a890838091ba81b198b193b7839140b398987398408471a041403187a387939173a0739743a37143717031))).map Grid.toRows)
private def box27686_29_gram161_run0 : Option (Grid 12) := box27686_29_gram161_run0Rows.map Grid.ofRows
private theorem box27686_29_gram161_run0_eq : (box27686_29_gram160_left.bind (run row27686Orientation.signs 32 0xa9b89873ba8187a3b173a341a490a9b8b7a8b397b7839873ba81b397b783b173b397b387b783b7a8b39797a387a3a341a490a9b8b7a890838091ba81b198b193b7839140b398987398408471a041403187a387939173a0739743a37143717031)) = box27686_29_gram161_run0 := by decide +kernel

private def box27686_29_gram161_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram161_run0.bind (run row27686Orientation.signs 16 0xa9b89873ba8187a3b173a341a490a9b8b7a8b397b7839873ba81b397b783b173))).map Grid.toRows)
private def box27686_29_gram161_run32 : Option (Grid 12) := box27686_29_gram161_run32Rows.map Grid.ofRows
private theorem box27686_29_gram161_run32_eq : (box27686_29_gram161_run0.bind (run row27686Orientation.signs 16 0xa9b89873ba8187a3b173a341a490a9b8b7a8b397b7839873ba81b397b783b173)) = box27686_29_gram161_run32 := by decide +kernel

private theorem box27686_29_gram161_run : box27686_29_gram160_left.bind (run row27686Orientation.signs 48 0xa9b89873ba8187a3b173a341a490a9b8b7a8b397b7839873ba81b397b783b173b397b387b783b7a8b39797a387a3a341a490a9b8b7a890838091ba81b198b193b7839140b398987398408471a041403187a387939173a0739743a37143717031) = box27686_29_gram161_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0xa9b89873ba8187a3b173a341a490a9b8b7a8b397b7839873ba81b397b783b173b397b387b783b7a8b39797a387a3a341a490a9b8b7a890838091ba81b198b193b7839140b398987398408471a041403187a387939173a0739743a37143717031 box27686_29_gram161_run0_eq (box27686_29_gram161_run32_eq)

private def box27686_29_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram161_run32 0 0 1 7 (-130578416770590) false).map Grid.toRows)
private def box27686_29_gram161_left : Option (Grid 12) := box27686_29_gram161_leftRows.map Grid.ofRows
private theorem box27686_29_gram161_left_eq : splitChild? row27686Orientation.signs box27686_29_gram161_run32 0 0 1 7 (-130578416770590) false = box27686_29_gram161_left := by decide +kernel

private def box27686_29_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram161_run32 0 0 1 7 (-130578416770590) true).map Grid.toRows)
private def box27686_29_gram161_right : Option (Grid 12) := box27686_29_gram161_rightRows.map Grid.ofRows
private theorem box27686_29_gram161_right_eq : splitChild? row27686Orientation.signs box27686_29_gram161_run32 0 0 1 7 (-130578416770590) true = box27686_29_gram161_right := by decide +kernel

private def box27686_29_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram161_left.bind (run row27686Orientation.signs 4 0x937497a3a3717341))).map Grid.toRows)
private def box27686_29_gram162_run0 : Option (Grid 12) := box27686_29_gram162_run0Rows.map Grid.ofRows
private theorem box27686_29_gram162_run0_eq : (box27686_29_gram161_left.bind (run row27686Orientation.signs 4 0x937497a3a3717341)) = box27686_29_gram162_run0 := by decide +kernel

private theorem box27686_29_gram162_run : box27686_29_gram161_left.bind (run row27686Orientation.signs 4 0x937497a3a3717341) = box27686_29_gram162_run0 :=
  box27686_29_gram162_run0_eq

def box27686_29_gram162 : Tree 12 := .close 4 0x937497a3a3717341
private theorem box27686_29_gram162_checked : box27686_29_gram162.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram161_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram162_run (by decide +kernel)

private def box27686_29_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram161_right.bind (run row27686Orientation.signs 3 0x714343717341))).map Grid.toRows)
private def box27686_29_gram163_run0 : Option (Grid 12) := box27686_29_gram163_run0Rows.map Grid.ofRows
private theorem box27686_29_gram163_run0_eq : (box27686_29_gram161_right.bind (run row27686Orientation.signs 3 0x714343717341)) = box27686_29_gram163_run0 := by decide +kernel

private theorem box27686_29_gram163_run : box27686_29_gram161_right.bind (run row27686Orientation.signs 3 0x714343717341) = box27686_29_gram163_run0 :=
  box27686_29_gram163_run0_eq

def box27686_29_gram163 : Tree 12 := .close 3 0x714343717341
private theorem box27686_29_gram163_checked : box27686_29_gram163.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram161_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram163_run (by decide +kernel)

def box27686_29_gram161 : Tree 12 := .split 48 0xa9b89873ba8187a3b173a341a490a9b8b7a8b397b7839873ba81b397b783b173b397b387b783b7a8b39797a387a3a341a490a9b8b7a890838091ba81b198b193b7839140b398987398408471a041403187a387939173a0739743a37143717031 1 7 (-130578416770590) box27686_29_gram162 box27686_29_gram163
private theorem box27686_29_gram161_checked : box27686_29_gram161.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram160_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram161_run box27686_29_gram161_left_eq box27686_29_gram161_right_eq box27686_29_gram162_checked box27686_29_gram163_checked

private theorem box27686_29_gram164_run : box27686_29_gram160_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram160_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram160_right

private def box27686_29_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram160_right 0 0 1 7 (-130578416770590) false).map Grid.toRows)
private def box27686_29_gram164_left : Option (Grid 12) := box27686_29_gram164_leftRows.map Grid.ofRows
private theorem box27686_29_gram164_left_eq : splitChild? row27686Orientation.signs box27686_29_gram160_right 0 0 1 7 (-130578416770590) false = box27686_29_gram164_left := by decide +kernel

private def box27686_29_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram160_right 0 0 1 7 (-130578416770590) true).map Grid.toRows)
private def box27686_29_gram164_right : Option (Grid 12) := box27686_29_gram164_rightRows.map Grid.ofRows
private theorem box27686_29_gram164_right_eq : splitChild? row27686Orientation.signs box27686_29_gram160_right 0 0 1 7 (-130578416770590) true = box27686_29_gram164_right := by decide +kernel

private def box27686_29_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram164_left.bind (run row27686Orientation.signs 32 0xb791b731b397b197b1a5917497a3b783b573a341a4909140b3a9a9b8b7a8ba81b781b1988793b1939173817390739740b3988793a9739873a0414031974087a3a073907375a1a471a37143717031))).map Grid.toRows)
private def box27686_29_gram165_run0 : Option (Grid 12) := box27686_29_gram165_run0Rows.map Grid.ofRows
private theorem box27686_29_gram165_run0_eq : (box27686_29_gram164_left.bind (run row27686Orientation.signs 32 0xb791b731b397b197b1a5917497a3b783b573a341a4909140b3a9a9b8b7a8ba81b781b1988793b1939173817390739740b3988793a9739873a0414031974087a3a073907375a1a471a37143717031)) = box27686_29_gram165_run0 := by decide +kernel

private def box27686_29_gram165_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram165_run0.bind (run row27686Orientation.signs 7 0xb791b731b397b197b1a5917497a3))).map Grid.toRows)
private def box27686_29_gram165_run32 : Option (Grid 12) := box27686_29_gram165_run32Rows.map Grid.ofRows
private theorem box27686_29_gram165_run32_eq : (box27686_29_gram165_run0.bind (run row27686Orientation.signs 7 0xb791b731b397b197b1a5917497a3)) = box27686_29_gram165_run32 := by decide +kernel

private theorem box27686_29_gram165_run : box27686_29_gram164_left.bind (run row27686Orientation.signs 39 0xb791b731b397b197b1a5917497a3b783b573a341a4909140b3a9a9b8b7a8ba81b781b1988793b1939173817390739740b3988793a9739873a0414031974087a3a073907375a1a471a37143717031) = box27686_29_gram165_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0xb791b731b397b197b1a5917497a3b783b573a341a4909140b3a9a9b8b7a8ba81b781b1988793b1939173817390739740b3988793a9739873a0414031974087a3a073907375a1a471a37143717031 box27686_29_gram165_run0_eq (box27686_29_gram165_run32_eq)

def box27686_29_gram165 : Tree 12 := .close 39 0xb791b731b397b197b1a5917497a3b783b573a341a4909140b3a9a9b8b7a8ba81b781b1988793b1939173817390739740b3988793a9739873a0414031974087a3a073907375a1a471a37143717031
private theorem box27686_29_gram165_checked : box27686_29_gram165.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram164_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram165_run (by decide +kernel)

private def box27686_29_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram164_right.bind (run row27686Orientation.signs 32 0x71b9b1a5b573b173b791b1a5b793b5739140b397b37597a3b783b3a9a9b8b7a8ba81b398b1988793b193a9739873917381739740b39887939083987380414031984087a3849375a1a371537143717031))).map Grid.toRows)
private def box27686_29_gram166_run0 : Option (Grid 12) := box27686_29_gram166_run0Rows.map Grid.ofRows
private theorem box27686_29_gram166_run0_eq : (box27686_29_gram164_right.bind (run row27686Orientation.signs 32 0x71b9b1a5b573b173b791b1a5b793b5739140b397b37597a3b783b3a9a9b8b7a8ba81b398b1988793b193a9739873917381739740b39887939083987380414031984087a3849375a1a371537143717031)) = box27686_29_gram166_run0 := by decide +kernel

private def box27686_29_gram166_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram166_run0.bind (run row27686Orientation.signs 8 0x71b9b1a5b573b173b791b1a5b793b573))).map Grid.toRows)
private def box27686_29_gram166_run32 : Option (Grid 12) := box27686_29_gram166_run32Rows.map Grid.ofRows
private theorem box27686_29_gram166_run32_eq : (box27686_29_gram166_run0.bind (run row27686Orientation.signs 8 0x71b9b1a5b573b173b791b1a5b793b573)) = box27686_29_gram166_run32 := by decide +kernel

private theorem box27686_29_gram166_run : box27686_29_gram164_right.bind (run row27686Orientation.signs 40 0x71b9b1a5b573b173b791b1a5b793b5739140b397b37597a3b783b3a9a9b8b7a8ba81b398b1988793b193a9739873917381739740b39887939083987380414031984087a3849375a1a371537143717031) = box27686_29_gram166_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x71b9b1a5b573b173b791b1a5b793b5739140b397b37597a3b783b3a9a9b8b7a8ba81b398b1988793b193a9739873917381739740b39887939083987380414031984087a3849375a1a371537143717031 box27686_29_gram166_run0_eq (box27686_29_gram166_run32_eq)

def box27686_29_gram166 : Tree 12 := .close 40 0x71b9b1a5b573b173b791b1a5b793b5739140b397b37597a3b783b3a9a9b8b7a8ba81b398b1988793b193a9739873917381739740b39887939083987380414031984087a3849375a1a371537143717031
private theorem box27686_29_gram166_checked : box27686_29_gram166.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram164_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram166_run (by decide +kernel)

def box27686_29_gram164 : Tree 12 := .split 0 0x0 1 7 (-130578416770590) box27686_29_gram165 box27686_29_gram166
private theorem box27686_29_gram164_checked : box27686_29_gram164.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram160_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram164_run box27686_29_gram164_left_eq box27686_29_gram164_right_eq box27686_29_gram165_checked box27686_29_gram166_checked

def box27686_29_gram160 : Tree 12 := .split 15 0x984084939840847187938493981087a380a38091a341a04175a1a971a471 3 7 (-37063330826288) box27686_29_gram161 box27686_29_gram164
private theorem box27686_29_gram160_checked : box27686_29_gram160.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram148_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram160_run box27686_29_gram160_left_eq box27686_29_gram160_right_eq box27686_29_gram161_checked box27686_29_gram164_checked

def box27686_29_gram148 : Tree 12 := .split 9 0x91739740a941974173414031914343717031 1 10 (141828560338006) box27686_29_gram149 box27686_29_gram160
private theorem box27686_29_gram148_checked : box27686_29_gram148.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram134_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram148_run box27686_29_gram148_left_eq box27686_29_gram148_right_eq box27686_29_gram149_checked box27686_29_gram160_checked

def box27686_29_gram134 : Tree 12 := .split 1 0x4375 1 7 (-141828560338007) box27686_29_gram135 box27686_29_gram148
private theorem box27686_29_gram134_checked : box27686_29_gram134.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram130_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram134_run box27686_29_gram134_left_eq box27686_29_gram134_right_eq box27686_29_gram135_checked box27686_29_gram148_checked

def box27686_29_gram130 : Tree 12 := .split 3 0x75a154a1a471 3 7 (-49098877097051) box27686_29_gram131 box27686_29_gram134
private theorem box27686_29_gram130_checked : box27686_29_gram130.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram129_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram130_run box27686_29_gram130_left_eq box27686_29_gram130_right_eq box27686_29_gram131_checked box27686_29_gram134_checked

private def box27686_29_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram129_right.bind (run row27686Orientation.signs 32 0x917497a391a3a9b8ba81b19891a381a3b193a98398739173a3819740b3a8b39887a381a398739073a38170319840974087a381a380a38493a17380a1a38184717341a0317031403184a787a381a3a073a381a4714371437581a371a387a175a154a173a1a451a351))).map Grid.toRows)
private def box27686_29_gram167_run0 : Option (Grid 12) := box27686_29_gram167_run0Rows.map Grid.ofRows
private theorem box27686_29_gram167_run0_eq : (box27686_29_gram129_right.bind (run row27686Orientation.signs 32 0x917497a391a3a9b8ba81b19891a381a3b193a98398739173a3819740b3a8b39887a381a398739073a38170319840974087a381a380a38493a17380a1a38184717341a0317031403184a787a381a3a073a381a4714371437581a371a387a175a154a173a1a451a351)) = box27686_29_gram167_run0 := by decide +kernel

private def box27686_29_gram167_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram167_run0.bind (run row27686Orientation.signs 20 0x917497a391a3a9b8ba81b19891a381a3b193a98398739173a3819740b3a8b39887a381a398739073))).map Grid.toRows)
private def box27686_29_gram167_run32 : Option (Grid 12) := box27686_29_gram167_run32Rows.map Grid.ofRows
private theorem box27686_29_gram167_run32_eq : (box27686_29_gram167_run0.bind (run row27686Orientation.signs 20 0x917497a391a3a9b8ba81b19891a381a3b193a98398739173a3819740b3a8b39887a381a398739073)) = box27686_29_gram167_run32 := by decide +kernel

private theorem box27686_29_gram167_run : box27686_29_gram129_right.bind (run row27686Orientation.signs 52 0x917497a391a3a9b8ba81b19891a381a3b193a98398739173a3819740b3a8b39887a381a398739073a38170319840974087a381a380a38493a17380a1a38184717341a0317031403184a787a381a3a073a381a4714371437581a371a387a175a154a173a1a451a351) = box27686_29_gram167_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x917497a391a3a9b8ba81b19891a381a3b193a98398739173a3819740b3a8b39887a381a398739073a38170319840974087a381a380a38493a17380a1a38184717341a0317031403184a787a381a3a073a381a4714371437581a371a387a175a154a173a1a451a351 box27686_29_gram167_run0_eq (box27686_29_gram167_run32_eq)

def box27686_29_gram167 : Tree 12 := .close 52 0x917497a391a3a9b8ba81b19891a381a3b193a98398739173a3819740b3a8b39887a381a398739073a38170319840974087a381a380a38493a17380a1a38184717341a0317031403184a787a381a3a073a381a4714371437581a371a387a175a154a173a1a451a351
private theorem box27686_29_gram167_checked : box27686_29_gram167.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram129_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram167_run (by decide +kernel)

def box27686_29_gram129 : Tree 12 := .split 0 0x0 1 10 (164328847472839) box27686_29_gram130 box27686_29_gram167
theorem box27686_29_gram129_checked : box27686_29_gram129.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram123_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram129_run box27686_29_gram129_left_eq box27686_29_gram129_right_eq box27686_29_gram130_checked box27686_29_gram167_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
