module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

/-! # Gram checks for row 27686 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_10_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram269_left.bind (run row27686Orientation.signs 2 0x437575a3))).map Grid.toRows)
private def box27686_10_gram270_run0 : Option (Grid 12) := box27686_10_gram270_run0Rows.map Grid.ofRows
private theorem box27686_10_gram270_run0_eq : (box27686_10_gram269_left.bind (run row27686Orientation.signs 2 0x437575a3)) = box27686_10_gram270_run0 := by decide +kernel

private theorem box27686_10_gram270_run : box27686_10_gram269_left.bind (run row27686Orientation.signs 2 0x437575a3) = box27686_10_gram270_run0 :=
  box27686_10_gram270_run0_eq

private def box27686_10_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram270_run0 0 0 1 7 (-89047139133546) false).map Grid.toRows)
private def box27686_10_gram270_left : Option (Grid 12) := box27686_10_gram270_leftRows.map Grid.ofRows
private theorem box27686_10_gram270_left_eq : splitChild? row27686Orientation.signs box27686_10_gram270_run0 0 0 1 7 (-89047139133546) false = box27686_10_gram270_left := by decide +kernel

private def box27686_10_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram270_run0 0 0 1 7 (-89047139133546) true).map Grid.toRows)
private def box27686_10_gram270_right : Option (Grid 12) := box27686_10_gram270_rightRows.map Grid.ofRows
private theorem box27686_10_gram270_right_eq : splitChild? row27686Orientation.signs box27686_10_gram270_run0 0 0 1 7 (-89047139133546) true = box27686_10_gram270_right := by decide +kernel

private def box27686_10_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram270_left.bind (run row27686Orientation.signs 5 0x97419531403191434371))).map Grid.toRows)
private def box27686_10_gram271_run0 : Option (Grid 12) := box27686_10_gram271_run0Rows.map Grid.ofRows
private theorem box27686_10_gram271_run0_eq : (box27686_10_gram270_left.bind (run row27686Orientation.signs 5 0x97419531403191434371)) = box27686_10_gram271_run0 := by decide +kernel

private theorem box27686_10_gram271_run : box27686_10_gram270_left.bind (run row27686Orientation.signs 5 0x97419531403191434371) = box27686_10_gram271_run0 :=
  box27686_10_gram271_run0_eq

private def box27686_10_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram271_run0 0 0 1 10 (135756195730783) false).map Grid.toRows)
private def box27686_10_gram271_left : Option (Grid 12) := box27686_10_gram271_leftRows.map Grid.ofRows
private theorem box27686_10_gram271_left_eq : splitChild? row27686Orientation.signs box27686_10_gram271_run0 0 0 1 10 (135756195730783) false = box27686_10_gram271_left := by decide +kernel

private def box27686_10_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram271_run0 0 0 1 10 (135756195730783) true).map Grid.toRows)
private def box27686_10_gram271_right : Option (Grid 12) := box27686_10_gram271_rightRows.map Grid.ofRows
private theorem box27686_10_gram271_right_eq : splitChild? row27686Orientation.signs box27686_10_gram271_run0 0 0 1 10 (135756195730783) true = box27686_10_gram271_right := by decide +kernel

private theorem box27686_10_gram272_run : box27686_10_gram271_left.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram271_left :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram271_left

private def box27686_10_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram271_left 0 0 3 7 (-22592081055775) false).map Grid.toRows)
private def box27686_10_gram272_left : Option (Grid 12) := box27686_10_gram272_leftRows.map Grid.ofRows
private theorem box27686_10_gram272_left_eq : splitChild? row27686Orientation.signs box27686_10_gram271_left 0 0 3 7 (-22592081055775) false = box27686_10_gram272_left := by decide +kernel

private def box27686_10_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram271_left 0 0 3 7 (-22592081055775) true).map Grid.toRows)
private def box27686_10_gram272_right : Option (Grid 12) := box27686_10_gram272_rightRows.map Grid.ofRows
private theorem box27686_10_gram272_right_eq : splitChild? row27686Orientation.signs box27686_10_gram271_left 0 0 3 7 (-22592081055775) true = box27686_10_gram272_right := by decide +kernel

private theorem box27686_10_gram273_run : box27686_10_gram272_left.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram272_left :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram272_left

private def box27686_10_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram272_left 0 0 1 7 (-100724403282856) false).map Grid.toRows)
private def box27686_10_gram273_left : Option (Grid 12) := box27686_10_gram273_leftRows.map Grid.ofRows
private theorem box27686_10_gram273_left_eq : splitChild? row27686Orientation.signs box27686_10_gram272_left 0 0 1 7 (-100724403282856) false = box27686_10_gram273_left := by decide +kernel

private def box27686_10_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram272_left 0 0 1 7 (-100724403282856) true).map Grid.toRows)
private def box27686_10_gram273_right : Option (Grid 12) := box27686_10_gram273_rightRows.map Grid.ofRows
private theorem box27686_10_gram273_right_eq : splitChild? row27686Orientation.signs box27686_10_gram272_left 0 0 1 7 (-100724403282856) true = box27686_10_gram273_right := by decide +kernel

private def box27686_10_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram273_left.bind (run row27686Orientation.signs 3 0x417371434371))).map Grid.toRows)
private def box27686_10_gram274_run0 : Option (Grid 12) := box27686_10_gram274_run0Rows.map Grid.ofRows
private theorem box27686_10_gram274_run0_eq : (box27686_10_gram273_left.bind (run row27686Orientation.signs 3 0x417371434371)) = box27686_10_gram274_run0 := by decide +kernel

private theorem box27686_10_gram274_run : box27686_10_gram273_left.bind (run row27686Orientation.signs 3 0x417371434371) = box27686_10_gram274_run0 :=
  box27686_10_gram274_run0_eq

def box27686_10_gram274 : Tree 12 := .close 3 0x417371434371
private theorem box27686_10_gram274_checked : box27686_10_gram274.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram273_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram274_run (by decide +kernel)

private def box27686_10_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram273_right.bind (run row27686Orientation.signs 3 0x714343717341))).map Grid.toRows)
private def box27686_10_gram275_run0 : Option (Grid 12) := box27686_10_gram275_run0Rows.map Grid.ofRows
private theorem box27686_10_gram275_run0_eq : (box27686_10_gram273_right.bind (run row27686Orientation.signs 3 0x714343717341)) = box27686_10_gram275_run0 := by decide +kernel

private theorem box27686_10_gram275_run : box27686_10_gram273_right.bind (run row27686Orientation.signs 3 0x714343717341) = box27686_10_gram275_run0 :=
  box27686_10_gram275_run0_eq

def box27686_10_gram275 : Tree 12 := .close 3 0x714343717341
private theorem box27686_10_gram275_checked : box27686_10_gram275.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram273_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram275_run (by decide +kernel)

def box27686_10_gram273 : Tree 12 := .split 0 0x0 1 7 (-100724403282856) box27686_10_gram274 box27686_10_gram275
private theorem box27686_10_gram273_checked : box27686_10_gram273.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram272_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram273_run box27686_10_gram273_left_eq box27686_10_gram273_right_eq box27686_10_gram274_checked box27686_10_gram275_checked

private theorem box27686_10_gram276_run : box27686_10_gram272_right.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram272_right :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram272_right

private def box27686_10_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram272_right 0 0 1 7 (-100724403282856) false).map Grid.toRows)
private def box27686_10_gram276_left : Option (Grid 12) := box27686_10_gram276_leftRows.map Grid.ofRows
private theorem box27686_10_gram276_left_eq : splitChild? row27686Orientation.signs box27686_10_gram272_right 0 0 1 7 (-100724403282856) false = box27686_10_gram276_left := by decide +kernel

private def box27686_10_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram272_right 0 0 1 7 (-100724403282856) true).map Grid.toRows)
private def box27686_10_gram276_right : Option (Grid 12) := box27686_10_gram276_rightRows.map Grid.ofRows
private theorem box27686_10_gram276_right_eq : splitChild? row27686Orientation.signs box27686_10_gram272_right 0 0 1 7 (-100724403282856) true = box27686_10_gram276_right := by decide +kernel

private def box27686_10_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram276_left.bind (run row27686Orientation.signs 15 0x40a880a4a0948493a983807380919871974087a3a073a471a37143717031))).map Grid.toRows)
private def box27686_10_gram277_run0 : Option (Grid 12) := box27686_10_gram277_run0Rows.map Grid.ofRows
private theorem box27686_10_gram277_run0_eq : (box27686_10_gram276_left.bind (run row27686Orientation.signs 15 0x40a880a4a0948493a983807380919871974087a3a073a471a37143717031)) = box27686_10_gram277_run0 := by decide +kernel

private theorem box27686_10_gram277_run : box27686_10_gram276_left.bind (run row27686Orientation.signs 15 0x40a880a4a0948493a983807380919871974087a3a073a471a37143717031) = box27686_10_gram277_run0 :=
  box27686_10_gram277_run0_eq

def box27686_10_gram277 : Tree 12 := .close 15 0x40a880a4a0948493a983807380919871974087a3a073a471a37143717031
private theorem box27686_10_gram277_checked : box27686_10_gram277.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram276_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram277_run (by decide +kernel)

private def box27686_10_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram276_right.bind (run row27686Orientation.signs 30 0x52b6b265b2a3b573a2735273ba81b7818741b198a387b1938173b398b7948793849397839873987153713270974087a375a3914375a1a37143717031))).map Grid.toRows)
private def box27686_10_gram278_run0 : Option (Grid 12) := box27686_10_gram278_run0Rows.map Grid.ofRows
private theorem box27686_10_gram278_run0_eq : (box27686_10_gram276_right.bind (run row27686Orientation.signs 30 0x52b6b265b2a3b573a2735273ba81b7818741b198a387b1938173b398b7948793849397839873987153713270974087a375a3914375a1a37143717031)) = box27686_10_gram278_run0 := by decide +kernel

private theorem box27686_10_gram278_run : box27686_10_gram276_right.bind (run row27686Orientation.signs 30 0x52b6b265b2a3b573a2735273ba81b7818741b198a387b1938173b398b7948793849397839873987153713270974087a375a3914375a1a37143717031) = box27686_10_gram278_run0 :=
  box27686_10_gram278_run0_eq

def box27686_10_gram278 : Tree 12 := .close 30 0x52b6b265b2a3b573a2735273ba81b7818741b198a387b1938173b398b7948793849397839873987153713270974087a375a3914375a1a37143717031
private theorem box27686_10_gram278_checked : box27686_10_gram278.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram276_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram278_run (by decide +kernel)

def box27686_10_gram276 : Tree 12 := .split 0 0x0 1 7 (-100724403282856) box27686_10_gram277 box27686_10_gram278
private theorem box27686_10_gram276_checked : box27686_10_gram276.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram272_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram276_run box27686_10_gram276_left_eq box27686_10_gram276_right_eq box27686_10_gram277_checked box27686_10_gram278_checked

def box27686_10_gram272 : Tree 12 := .split 0 0x0 3 7 (-22592081055775) box27686_10_gram273 box27686_10_gram276
private theorem box27686_10_gram272_checked : box27686_10_gram272.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram271_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram272_run box27686_10_gram272_left_eq box27686_10_gram272_right_eq box27686_10_gram273_checked box27686_10_gram276_checked

private def box27686_10_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram271_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_10_gram279_run0 : Option (Grid 12) := box27686_10_gram279_run0Rows.map Grid.ofRows
private theorem box27686_10_gram279_run0_eq : (box27686_10_gram271_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_10_gram279_run0 := by decide +kernel

private theorem box27686_10_gram279_run : box27686_10_gram271_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_10_gram279_run0 :=
  box27686_10_gram279_run0_eq

private def box27686_10_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram279_run0 0 0 3 7 (-22592081055775) false).map Grid.toRows)
private def box27686_10_gram279_left : Option (Grid 12) := box27686_10_gram279_leftRows.map Grid.ofRows
private theorem box27686_10_gram279_left_eq : splitChild? row27686Orientation.signs box27686_10_gram279_run0 0 0 3 7 (-22592081055775) false = box27686_10_gram279_left := by decide +kernel

private def box27686_10_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram279_run0 0 0 3 7 (-22592081055775) true).map Grid.toRows)
private def box27686_10_gram279_right : Option (Grid 12) := box27686_10_gram279_rightRows.map Grid.ofRows
private theorem box27686_10_gram279_right_eq : splitChild? row27686Orientation.signs box27686_10_gram279_run0 0 0 3 7 (-22592081055775) true = box27686_10_gram279_right := by decide +kernel

private theorem box27686_10_gram280_run : box27686_10_gram279_left.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram279_left :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram279_left

private def box27686_10_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram279_left 0 0 1 10 (147433459880093) false).map Grid.toRows)
private def box27686_10_gram280_left : Option (Grid 12) := box27686_10_gram280_leftRows.map Grid.ofRows
private theorem box27686_10_gram280_left_eq : splitChild? row27686Orientation.signs box27686_10_gram279_left 0 0 1 10 (147433459880093) false = box27686_10_gram280_left := by decide +kernel

private def box27686_10_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram279_left 0 0 1 10 (147433459880093) true).map Grid.toRows)
private def box27686_10_gram280_right : Option (Grid 12) := box27686_10_gram280_rightRows.map Grid.ofRows
private theorem box27686_10_gram280_right_eq : splitChild? row27686Orientation.signs box27686_10_gram279_left 0 0 1 10 (147433459880093) true = box27686_10_gram280_right := by decide +kernel

private theorem box27686_10_gram281_run : box27686_10_gram280_left.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram280_left :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram280_left

private def box27686_10_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram280_left 0 0 1 7 (-100724403282856) false).map Grid.toRows)
private def box27686_10_gram281_left : Option (Grid 12) := box27686_10_gram281_leftRows.map Grid.ofRows
private theorem box27686_10_gram281_left_eq : splitChild? row27686Orientation.signs box27686_10_gram280_left 0 0 1 7 (-100724403282856) false = box27686_10_gram281_left := by decide +kernel

private def box27686_10_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram280_left 0 0 1 7 (-100724403282856) true).map Grid.toRows)
private def box27686_10_gram281_right : Option (Grid 12) := box27686_10_gram281_rightRows.map Grid.ofRows
private theorem box27686_10_gram281_right_eq : splitChild? row27686Orientation.signs box27686_10_gram280_left 0 0 1 7 (-100724403282856) true = box27686_10_gram281_right := by decide +kernel

private def box27686_10_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram281_left.bind (run row27686Orientation.signs 3 0x417371434371))).map Grid.toRows)
private def box27686_10_gram282_run0 : Option (Grid 12) := box27686_10_gram282_run0Rows.map Grid.ofRows
private theorem box27686_10_gram282_run0_eq : (box27686_10_gram281_left.bind (run row27686Orientation.signs 3 0x417371434371)) = box27686_10_gram282_run0 := by decide +kernel

private theorem box27686_10_gram282_run : box27686_10_gram281_left.bind (run row27686Orientation.signs 3 0x417371434371) = box27686_10_gram282_run0 :=
  box27686_10_gram282_run0_eq

def box27686_10_gram282 : Tree 12 := .close 3 0x417371434371
private theorem box27686_10_gram282_checked : box27686_10_gram282.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram281_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram282_run (by decide +kernel)

private def box27686_10_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram281_right.bind (run row27686Orientation.signs 3 0x714343717341))).map Grid.toRows)
private def box27686_10_gram283_run0 : Option (Grid 12) := box27686_10_gram283_run0Rows.map Grid.ofRows
private theorem box27686_10_gram283_run0_eq : (box27686_10_gram281_right.bind (run row27686Orientation.signs 3 0x714343717341)) = box27686_10_gram283_run0 := by decide +kernel

private theorem box27686_10_gram283_run : box27686_10_gram281_right.bind (run row27686Orientation.signs 3 0x714343717341) = box27686_10_gram283_run0 :=
  box27686_10_gram283_run0_eq

def box27686_10_gram283 : Tree 12 := .close 3 0x714343717341
private theorem box27686_10_gram283_checked : box27686_10_gram283.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram281_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram283_run (by decide +kernel)

def box27686_10_gram281 : Tree 12 := .split 0 0x0 1 7 (-100724403282856) box27686_10_gram282 box27686_10_gram283
private theorem box27686_10_gram281_checked : box27686_10_gram281.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram280_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram281_run box27686_10_gram281_left_eq box27686_10_gram281_right_eq box27686_10_gram282_checked box27686_10_gram283_checked

private theorem box27686_10_gram284_run : box27686_10_gram280_right.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram280_right :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram280_right

private def box27686_10_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram280_right 0 0 1 7 (-100724403282856) false).map Grid.toRows)
private def box27686_10_gram284_left : Option (Grid 12) := box27686_10_gram284_leftRows.map Grid.ofRows
private theorem box27686_10_gram284_left_eq : splitChild? row27686Orientation.signs box27686_10_gram280_right 0 0 1 7 (-100724403282856) false = box27686_10_gram284_left := by decide +kernel

private def box27686_10_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram280_right 0 0 1 7 (-100724403282856) true).map Grid.toRows)
private def box27686_10_gram284_right : Option (Grid 12) := box27686_10_gram284_rightRows.map Grid.ofRows
private theorem box27686_10_gram284_right_eq : splitChild? row27686Orientation.signs box27686_10_gram280_right 0 0 1 7 (-100724403282856) true = box27686_10_gram284_right := by decide +kernel

private def box27686_10_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram284_left.bind (run row27686Orientation.signs 3 0x417371434371))).map Grid.toRows)
private def box27686_10_gram285_run0 : Option (Grid 12) := box27686_10_gram285_run0Rows.map Grid.ofRows
private theorem box27686_10_gram285_run0_eq : (box27686_10_gram284_left.bind (run row27686Orientation.signs 3 0x417371434371)) = box27686_10_gram285_run0 := by decide +kernel

private theorem box27686_10_gram285_run : box27686_10_gram284_left.bind (run row27686Orientation.signs 3 0x417371434371) = box27686_10_gram285_run0 :=
  box27686_10_gram285_run0_eq

def box27686_10_gram285 : Tree 12 := .close 3 0x417371434371
private theorem box27686_10_gram285_checked : box27686_10_gram285.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram284_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram285_run (by decide +kernel)

private def box27686_10_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram284_right.bind (run row27686Orientation.signs 3 0x714343717341))).map Grid.toRows)
private def box27686_10_gram286_run0 : Option (Grid 12) := box27686_10_gram286_run0Rows.map Grid.ofRows
private theorem box27686_10_gram286_run0_eq : (box27686_10_gram284_right.bind (run row27686Orientation.signs 3 0x714343717341)) = box27686_10_gram286_run0 := by decide +kernel

private theorem box27686_10_gram286_run : box27686_10_gram284_right.bind (run row27686Orientation.signs 3 0x714343717341) = box27686_10_gram286_run0 :=
  box27686_10_gram286_run0_eq

def box27686_10_gram286 : Tree 12 := .close 3 0x714343717341
private theorem box27686_10_gram286_checked : box27686_10_gram286.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram284_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram286_run (by decide +kernel)

def box27686_10_gram284 : Tree 12 := .split 0 0x0 1 7 (-100724403282856) box27686_10_gram285 box27686_10_gram286
private theorem box27686_10_gram284_checked : box27686_10_gram284.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram280_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram284_run box27686_10_gram284_left_eq box27686_10_gram284_right_eq box27686_10_gram285_checked box27686_10_gram286_checked

def box27686_10_gram280 : Tree 12 := .split 0 0x0 1 10 (147433459880093) box27686_10_gram281 box27686_10_gram284
private theorem box27686_10_gram280_checked : box27686_10_gram280.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram279_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram280_run box27686_10_gram280_left_eq box27686_10_gram280_right_eq box27686_10_gram281_checked box27686_10_gram284_checked

private def box27686_10_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram279_right.bind (run row27686Orientation.signs 10 0x847187938493809198713270974087a3a3717031))).map Grid.toRows)
private def box27686_10_gram287_run0 : Option (Grid 12) := box27686_10_gram287_run0Rows.map Grid.ofRows
private theorem box27686_10_gram287_run0_eq : (box27686_10_gram279_right.bind (run row27686Orientation.signs 10 0x847187938493809198713270974087a3a3717031)) = box27686_10_gram287_run0 := by decide +kernel

private theorem box27686_10_gram287_run : box27686_10_gram279_right.bind (run row27686Orientation.signs 10 0x847187938493809198713270974087a3a3717031) = box27686_10_gram287_run0 :=
  box27686_10_gram287_run0_eq

private def box27686_10_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram287_run0 0 0 1 10 (147433459880093) false).map Grid.toRows)
private def box27686_10_gram287_left : Option (Grid 12) := box27686_10_gram287_leftRows.map Grid.ofRows
private theorem box27686_10_gram287_left_eq : splitChild? row27686Orientation.signs box27686_10_gram287_run0 0 0 1 10 (147433459880093) false = box27686_10_gram287_left := by decide +kernel

private def box27686_10_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram287_run0 0 0 1 10 (147433459880093) true).map Grid.toRows)
private def box27686_10_gram287_right : Option (Grid 12) := box27686_10_gram287_rightRows.map Grid.ofRows
private theorem box27686_10_gram287_right_eq : splitChild? row27686Orientation.signs box27686_10_gram287_run0 0 0 1 10 (147433459880093) true = box27686_10_gram287_right := by decide +kernel

private def box27686_10_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram287_left.bind (run row27686Orientation.signs 6 0x98408493984080a3a041a471))).map Grid.toRows)
private def box27686_10_gram288_run0 : Option (Grid 12) := box27686_10_gram288_run0Rows.map Grid.ofRows
private theorem box27686_10_gram288_run0_eq : (box27686_10_gram287_left.bind (run row27686Orientation.signs 6 0x98408493984080a3a041a471)) = box27686_10_gram288_run0 := by decide +kernel

private theorem box27686_10_gram288_run : box27686_10_gram287_left.bind (run row27686Orientation.signs 6 0x98408493984080a3a041a471) = box27686_10_gram288_run0 :=
  box27686_10_gram288_run0_eq

private def box27686_10_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram288_run0 0 0 1 7 (-100724403282856) false).map Grid.toRows)
private def box27686_10_gram288_left : Option (Grid 12) := box27686_10_gram288_leftRows.map Grid.ofRows
private theorem box27686_10_gram288_left_eq : splitChild? row27686Orientation.signs box27686_10_gram288_run0 0 0 1 7 (-100724403282856) false = box27686_10_gram288_left := by decide +kernel

private def box27686_10_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram288_run0 0 0 1 7 (-100724403282856) true).map Grid.toRows)
private def box27686_10_gram288_right : Option (Grid 12) := box27686_10_gram288_rightRows.map Grid.ofRows
private theorem box27686_10_gram288_right_eq : splitChild? row27686Orientation.signs box27686_10_gram288_run0 0 0 1 7 (-100724403282856) true = box27686_10_gram288_right := by decide +kernel

private def box27686_10_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram288_left.bind (run row27686Orientation.signs 21 0x52b6b2a3b573a2735273b3a9b398b79498733270a940974087a3a983b783a07375a1a471a37153717031))).map Grid.toRows)
private def box27686_10_gram289_run0 : Option (Grid 12) := box27686_10_gram289_run0Rows.map Grid.ofRows
private theorem box27686_10_gram289_run0_eq : (box27686_10_gram288_left.bind (run row27686Orientation.signs 21 0x52b6b2a3b573a2735273b3a9b398b79498733270a940974087a3a983b783a07375a1a471a37153717031)) = box27686_10_gram289_run0 := by decide +kernel

private theorem box27686_10_gram289_run : box27686_10_gram288_left.bind (run row27686Orientation.signs 21 0x52b6b2a3b573a2735273b3a9b398b79498733270a940974087a3a983b783a07375a1a471a37153717031) = box27686_10_gram289_run0 :=
  box27686_10_gram289_run0_eq

def box27686_10_gram289 : Tree 12 := .close 21 0x52b6b2a3b573a2735273b3a9b398b79498733270a940974087a3a983b783a07375a1a471a37153717031
private theorem box27686_10_gram289_checked : box27686_10_gram289.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram288_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram289_run (by decide +kernel)

private def box27686_10_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram288_right.bind (run row27686Orientation.signs 32 0xb753b562b732b7a8b2a8b375b265b5738273b79292a0ba90a940b398b265b06590a38793b0939873b57360525371a05150415031b398b79497a387a375a390a3a983b7839873a27392735273547153718741a341a04140313270a940974087a375a38493a983a07275a1a4718471a37143717031))).map Grid.toRows)
private def box27686_10_gram290_run0 : Option (Grid 12) := box27686_10_gram290_run0Rows.map Grid.ofRows
private theorem box27686_10_gram290_run0_eq : (box27686_10_gram288_right.bind (run row27686Orientation.signs 32 0xb753b562b732b7a8b2a8b375b265b5738273b79292a0ba90a940b398b265b06590a38793b0939873b57360525371a05150415031b398b79497a387a375a390a3a983b7839873a27392735273547153718741a341a04140313270a940974087a375a38493a983a07275a1a4718471a37143717031)) = box27686_10_gram290_run0 := by decide +kernel

private def box27686_10_gram290_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram290_run0.bind (run row27686Orientation.signs 26 0xb753b562b732b7a8b2a8b375b265b5738273b79292a0ba90a940b398b265b06590a38793b0939873b57360525371a05150415031))).map Grid.toRows)
private def box27686_10_gram290_run32 : Option (Grid 12) := box27686_10_gram290_run32Rows.map Grid.ofRows
private theorem box27686_10_gram290_run32_eq : (box27686_10_gram290_run0.bind (run row27686Orientation.signs 26 0xb753b562b732b7a8b2a8b375b265b5738273b79292a0ba90a940b398b265b06590a38793b0939873b57360525371a05150415031)) = box27686_10_gram290_run32 := by decide +kernel

private theorem box27686_10_gram290_run : box27686_10_gram288_right.bind (run row27686Orientation.signs 58 0xb753b562b732b7a8b2a8b375b265b5738273b79292a0ba90a940b398b265b06590a38793b0939873b57360525371a05150415031b398b79497a387a375a390a3a983b7839873a27392735273547153718741a341a04140313270a940974087a375a38493a983a07275a1a4718471a37143717031) = box27686_10_gram290_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0xb753b562b732b7a8b2a8b375b265b5738273b79292a0ba90a940b398b265b06590a38793b0939873b57360525371a05150415031b398b79497a387a375a390a3a983b7839873a27392735273547153718741a341a04140313270a940974087a375a38493a983a07275a1a4718471a37143717031 box27686_10_gram290_run0_eq (box27686_10_gram290_run32_eq)

def box27686_10_gram290 : Tree 12 := .close 58 0xb753b562b732b7a8b2a8b375b265b5738273b79292a0ba90a940b398b265b06590a38793b0939873b57360525371a05150415031b398b79497a387a375a390a3a983b7839873a27392735273547153718741a341a04140313270a940974087a375a38493a983a07275a1a4718471a37143717031
private theorem box27686_10_gram290_checked : box27686_10_gram290.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram288_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram290_run (by decide +kernel)

def box27686_10_gram288 : Tree 12 := .split 6 0x98408493984080a3a041a471 1 7 (-100724403282856) box27686_10_gram289 box27686_10_gram290
private theorem box27686_10_gram288_checked : box27686_10_gram288.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram287_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram288_run box27686_10_gram288_left_eq box27686_10_gram288_right_eq box27686_10_gram289_checked box27686_10_gram290_checked

private def box27686_10_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram287_right.bind (run row27686Orientation.signs 3 0x984080a3a041))).map Grid.toRows)
private def box27686_10_gram291_run0 : Option (Grid 12) := box27686_10_gram291_run0Rows.map Grid.ofRows
private theorem box27686_10_gram291_run0_eq : (box27686_10_gram287_right.bind (run row27686Orientation.signs 3 0x984080a3a041)) = box27686_10_gram291_run0 := by decide +kernel

private theorem box27686_10_gram291_run : box27686_10_gram287_right.bind (run row27686Orientation.signs 3 0x984080a3a041) = box27686_10_gram291_run0 :=
  box27686_10_gram291_run0_eq

private def box27686_10_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram291_run0 0 0 1 7 (-100724403282856) false).map Grid.toRows)
private def box27686_10_gram291_left : Option (Grid 12) := box27686_10_gram291_leftRows.map Grid.ofRows
private theorem box27686_10_gram291_left_eq : splitChild? row27686Orientation.signs box27686_10_gram291_run0 0 0 1 7 (-100724403282856) false = box27686_10_gram291_left := by decide +kernel

private def box27686_10_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram291_run0 0 0 1 7 (-100724403282856) true).map Grid.toRows)
private def box27686_10_gram291_right : Option (Grid 12) := box27686_10_gram291_rightRows.map Grid.ofRows
private theorem box27686_10_gram291_right_eq : splitChild? row27686Orientation.signs box27686_10_gram291_run0 0 0 1 7 (-100724403282856) true = box27686_10_gram291_right := by decide +kernel

private def box27686_10_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram291_left.bind (run row27686Orientation.signs 32 0xb7a3b783b753b562b352ba32b73252b6b265b2a3ba83b783b57352735371b398b79475a3b78397839873a273537187413270974087a3849375a1a37143717031))).map Grid.toRows)
private def box27686_10_gram292_run0 : Option (Grid 12) := box27686_10_gram292_run0Rows.map Grid.ofRows
private theorem box27686_10_gram292_run0_eq : (box27686_10_gram291_left.bind (run row27686Orientation.signs 32 0xb7a3b783b753b562b352ba32b73252b6b265b2a3ba83b783b57352735371b398b79475a3b78397839873a273537187413270974087a3849375a1a37143717031)) = box27686_10_gram292_run0 := by decide +kernel

private theorem box27686_10_gram292_run : box27686_10_gram291_left.bind (run row27686Orientation.signs 32 0xb7a3b783b753b562b352ba32b73252b6b265b2a3ba83b783b57352735371b398b79475a3b78397839873a273537187413270974087a3849375a1a37143717031) = box27686_10_gram292_run0 :=
  box27686_10_gram292_run0_eq

def box27686_10_gram292 : Tree 12 := .close 32 0xb7a3b783b753b562b352ba32b73252b6b265b2a3ba83b783b57352735371b398b79475a3b78397839873a273537187413270974087a3849375a1a37143717031
private theorem box27686_10_gram292_checked : box27686_10_gram292.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram291_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram292_run (by decide +kernel)

private def box27686_10_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram291_right.bind (run row27686Orientation.signs 32 0x845185b995b6b5738573b7929610b39861a5b265b7949873b5739573a65363526052973192a0a940974091406320b398a675b794b783928390839873827352739173605254715371a0518741a0418041504197315031403132709740914087a38493a273527375a154a1a471a371537143717031))).map Grid.toRows)
private def box27686_10_gram293_run0 : Option (Grid 12) := box27686_10_gram293_run0Rows.map Grid.ofRows
private theorem box27686_10_gram293_run0_eq : (box27686_10_gram291_right.bind (run row27686Orientation.signs 32 0x845185b995b6b5738573b7929610b39861a5b265b7949873b5739573a65363526052973192a0a940974091406320b398a675b794b783928390839873827352739173605254715371a0518741a0418041504197315031403132709740914087a38493a273527375a154a1a471a371537143717031)) = box27686_10_gram293_run0 := by decide +kernel

private def box27686_10_gram293_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram293_run0.bind (run row27686Orientation.signs 26 0x845185b995b6b5738573b7929610b39861a5b265b7949873b5739573a65363526052973192a0a940974091406320b398a675b794))).map Grid.toRows)
private def box27686_10_gram293_run32 : Option (Grid 12) := box27686_10_gram293_run32Rows.map Grid.ofRows
private theorem box27686_10_gram293_run32_eq : (box27686_10_gram293_run0.bind (run row27686Orientation.signs 26 0x845185b995b6b5738573b7929610b39861a5b265b7949873b5739573a65363526052973192a0a940974091406320b398a675b794)) = box27686_10_gram293_run32 := by decide +kernel

private theorem box27686_10_gram293_run : box27686_10_gram291_right.bind (run row27686Orientation.signs 58 0x845185b995b6b5738573b7929610b39861a5b265b7949873b5739573a65363526052973192a0a940974091406320b398a675b794b783928390839873827352739173605254715371a0518741a0418041504197315031403132709740914087a38493a273527375a154a1a471a371537143717031) = box27686_10_gram293_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x845185b995b6b5738573b7929610b39861a5b265b7949873b5739573a65363526052973192a0a940974091406320b398a675b794b783928390839873827352739173605254715371a0518741a0418041504197315031403132709740914087a38493a273527375a154a1a471a371537143717031 box27686_10_gram293_run0_eq (box27686_10_gram293_run32_eq)

def box27686_10_gram293 : Tree 12 := .close 58 0x845185b995b6b5738573b7929610b39861a5b265b7949873b5739573a65363526052973192a0a940974091406320b398a675b794b783928390839873827352739173605254715371a0518741a0418041504197315031403132709740914087a38493a273527375a154a1a471a371537143717031
private theorem box27686_10_gram293_checked : box27686_10_gram293.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram291_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram293_run (by decide +kernel)

def box27686_10_gram291 : Tree 12 := .split 3 0x984080a3a041 1 7 (-100724403282856) box27686_10_gram292 box27686_10_gram293
private theorem box27686_10_gram291_checked : box27686_10_gram291.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram287_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram291_run box27686_10_gram291_left_eq box27686_10_gram291_right_eq box27686_10_gram292_checked box27686_10_gram293_checked

def box27686_10_gram287 : Tree 12 := .split 10 0x847187938493809198713270974087a3a3717031 1 10 (147433459880093) box27686_10_gram288 box27686_10_gram291
private theorem box27686_10_gram287_checked : box27686_10_gram287.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram279_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram287_run box27686_10_gram287_left_eq box27686_10_gram287_right_eq box27686_10_gram288_checked box27686_10_gram291_checked

def box27686_10_gram279 : Tree 12 := .split 1 0xa471 3 7 (-22592081055775) box27686_10_gram280 box27686_10_gram287
private theorem box27686_10_gram279_checked : box27686_10_gram279.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram271_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram279_run box27686_10_gram279_left_eq box27686_10_gram279_right_eq box27686_10_gram280_checked box27686_10_gram287_checked

def box27686_10_gram271 : Tree 12 := .split 5 0x97419531403191434371 1 10 (135756195730783) box27686_10_gram272 box27686_10_gram279
private theorem box27686_10_gram271_checked : box27686_10_gram271.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram270_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram271_run box27686_10_gram271_left_eq box27686_10_gram271_right_eq box27686_10_gram272_checked box27686_10_gram279_checked

private def box27686_10_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram270_right.bind (run row27686Orientation.signs 17 0x2173321021739140923021308431503140313270a9749574a4715371437197317031))).map Grid.toRows)
private def box27686_10_gram294_run0 : Option (Grid 12) := box27686_10_gram294_run0Rows.map Grid.ofRows
private theorem box27686_10_gram294_run0_eq : (box27686_10_gram270_right.bind (run row27686Orientation.signs 17 0x2173321021739140923021308431503140313270a9749574a4715371437197317031)) = box27686_10_gram294_run0 := by decide +kernel

private theorem box27686_10_gram294_run : box27686_10_gram270_right.bind (run row27686Orientation.signs 17 0x2173321021739140923021308431503140313270a9749574a4715371437197317031) = box27686_10_gram294_run0 :=
  box27686_10_gram294_run0_eq

private def box27686_10_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram294_run0 0 0 1 10 (135756195730783) false).map Grid.toRows)
private def box27686_10_gram294_left : Option (Grid 12) := box27686_10_gram294_leftRows.map Grid.ofRows
private theorem box27686_10_gram294_left_eq : splitChild? row27686Orientation.signs box27686_10_gram294_run0 0 0 1 10 (135756195730783) false = box27686_10_gram294_left := by decide +kernel

private def box27686_10_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram294_run0 0 0 1 10 (135756195730783) true).map Grid.toRows)
private def box27686_10_gram294_right : Option (Grid 12) := box27686_10_gram294_rightRows.map Grid.ofRows
private theorem box27686_10_gram294_right_eq : splitChild? row27686Orientation.signs box27686_10_gram294_run0 0 0 1 10 (135756195730783) true = box27686_10_gram294_right := by decide +kernel

private def box27686_10_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram294_left.bind (run row27686Orientation.signs 12 0x6052321052735031213032102173537150412130321075a1))).map Grid.toRows)
private def box27686_10_gram295_run0 : Option (Grid 12) := box27686_10_gram295_run0Rows.map Grid.ofRows
private theorem box27686_10_gram295_run0_eq : (box27686_10_gram294_left.bind (run row27686Orientation.signs 12 0x6052321052735031213032102173537150412130321075a1)) = box27686_10_gram295_run0 := by decide +kernel

private theorem box27686_10_gram295_run : box27686_10_gram294_left.bind (run row27686Orientation.signs 12 0x6052321052735031213032102173537150412130321075a1) = box27686_10_gram295_run0 :=
  box27686_10_gram295_run0_eq

private def box27686_10_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram295_run0 0 0 3 7 (-22592081055775) false).map Grid.toRows)
private def box27686_10_gram295_left : Option (Grid 12) := box27686_10_gram295_leftRows.map Grid.ofRows
private theorem box27686_10_gram295_left_eq : splitChild? row27686Orientation.signs box27686_10_gram295_run0 0 0 3 7 (-22592081055775) false = box27686_10_gram295_left := by decide +kernel

private def box27686_10_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram295_run0 0 0 3 7 (-22592081055775) true).map Grid.toRows)
private def box27686_10_gram295_right : Option (Grid 12) := box27686_10_gram295_rightRows.map Grid.ofRows
private theorem box27686_10_gram295_right_eq : splitChild? row27686Orientation.signs box27686_10_gram295_run0 0 0 3 7 (-22592081055775) true = box27686_10_gram295_right := by decide +kernel

private def box27686_10_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram295_left.bind (run row27686Orientation.signs 10 0x21736352213052736320321075a3217391434371))).map Grid.toRows)
private def box27686_10_gram296_run0 : Option (Grid 12) := box27686_10_gram296_run0Rows.map Grid.ofRows
private theorem box27686_10_gram296_run0_eq : (box27686_10_gram295_left.bind (run row27686Orientation.signs 10 0x21736352213052736320321075a3217391434371)) = box27686_10_gram296_run0 := by decide +kernel

private theorem box27686_10_gram296_run : box27686_10_gram295_left.bind (run row27686Orientation.signs 10 0x21736352213052736320321075a3217391434371) = box27686_10_gram296_run0 :=
  box27686_10_gram296_run0_eq

private def box27686_10_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram296_run0 0 0 1 7 (-77369874984236) false).map Grid.toRows)
private def box27686_10_gram296_left : Option (Grid 12) := box27686_10_gram296_leftRows.map Grid.ofRows
private theorem box27686_10_gram296_left_eq : splitChild? row27686Orientation.signs box27686_10_gram296_run0 0 0 1 7 (-77369874984236) false = box27686_10_gram296_left := by decide +kernel

private def box27686_10_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram296_run0 0 0 1 7 (-77369874984236) true).map Grid.toRows)
private def box27686_10_gram296_right : Option (Grid 12) := box27686_10_gram296_rightRows.map Grid.ofRows
private theorem box27686_10_gram296_right_eq : splitChild? row27686Orientation.signs box27686_10_gram296_run0 0 0 1 7 (-77369874984236) true = box27686_10_gram296_right := by decide +kernel

private def box27686_10_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram296_left.bind (run row27686Orientation.signs 1 0x3174))).map Grid.toRows)
private def box27686_10_gram297_run0 : Option (Grid 12) := box27686_10_gram297_run0Rows.map Grid.ofRows
private theorem box27686_10_gram297_run0_eq : (box27686_10_gram296_left.bind (run row27686Orientation.signs 1 0x3174)) = box27686_10_gram297_run0 := by decide +kernel

private theorem box27686_10_gram297_run : box27686_10_gram296_left.bind (run row27686Orientation.signs 1 0x3174) = box27686_10_gram297_run0 :=
  box27686_10_gram297_run0_eq

def box27686_10_gram297 : Tree 12 := .close 1 0x3174
private theorem box27686_10_gram297_checked : box27686_10_gram297.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram296_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram297_run (by decide +kernel)

private def box27686_10_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram296_right.bind (run row27686Orientation.signs 28 0x5296967395739273527376929672635276329231632197402130921032105273217391439043703275a15371437197417341973170313210))).map Grid.toRows)
private def box27686_10_gram298_run0 : Option (Grid 12) := box27686_10_gram298_run0Rows.map Grid.ofRows
private theorem box27686_10_gram298_run0_eq : (box27686_10_gram296_right.bind (run row27686Orientation.signs 28 0x5296967395739273527376929672635276329231632197402130921032105273217391439043703275a15371437197417341973170313210)) = box27686_10_gram298_run0 := by decide +kernel

private theorem box27686_10_gram298_run : box27686_10_gram296_right.bind (run row27686Orientation.signs 28 0x5296967395739273527376929672635276329231632197402130921032105273217391439043703275a15371437197417341973170313210) = box27686_10_gram298_run0 :=
  box27686_10_gram298_run0_eq

def box27686_10_gram298 : Tree 12 := .close 28 0x5296967395739273527376929672635276329231632197402130921032105273217391439043703275a15371437197417341973170313210
private theorem box27686_10_gram298_checked : box27686_10_gram298.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram296_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram298_run (by decide +kernel)

def box27686_10_gram296 : Tree 12 := .split 10 0x21736352213052736320321075a3217391434371 1 7 (-77369874984236) box27686_10_gram297 box27686_10_gram298
private theorem box27686_10_gram296_checked : box27686_10_gram296.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram295_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram296_run box27686_10_gram296_left_eq box27686_10_gram296_right_eq box27686_10_gram297_checked box27686_10_gram298_checked

private def box27686_10_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram295_right.bind (run row27686Orientation.signs 32 0x61a5a273a6212130321061a5a2732173a6212130321061a5a273a6212130321061a5a2732173a6212130321061a5a2732173a6212130321061a5a6212130a273321061a52173a6536352213032105273217321306320321087a375a32173a371))).map Grid.toRows)
private def box27686_10_gram299_run0 : Option (Grid 12) := box27686_10_gram299_run0Rows.map Grid.ofRows
private theorem box27686_10_gram299_run0_eq : (box27686_10_gram295_right.bind (run row27686Orientation.signs 32 0x61a5a273a6212130321061a5a2732173a6212130321061a5a273a6212130321061a5a2732173a6212130321061a5a2732173a6212130321061a5a6212130a273321061a52173a6536352213032105273217321306320321087a375a32173a371)) = box27686_10_gram299_run0 := by decide +kernel

private def box27686_10_gram299_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram299_run0.bind (run row27686Orientation.signs 16 0x61a5a273a6212130321061a5a2732173a6212130321061a5a273a62121303210))).map Grid.toRows)
private def box27686_10_gram299_run32 : Option (Grid 12) := box27686_10_gram299_run32Rows.map Grid.ofRows
private theorem box27686_10_gram299_run32_eq : (box27686_10_gram299_run0.bind (run row27686Orientation.signs 16 0x61a5a273a6212130321061a5a2732173a6212130321061a5a273a62121303210)) = box27686_10_gram299_run32 := by decide +kernel

private theorem box27686_10_gram299_run : box27686_10_gram295_right.bind (run row27686Orientation.signs 48 0x61a5a273a6212130321061a5a2732173a6212130321061a5a273a6212130321061a5a2732173a6212130321061a5a2732173a6212130321061a5a6212130a273321061a52173a6536352213032105273217321306320321087a375a32173a371) = box27686_10_gram299_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x61a5a273a6212130321061a5a2732173a6212130321061a5a273a6212130321061a5a2732173a6212130321061a5a2732173a6212130321061a5a6212130a273321061a52173a6536352213032105273217321306320321087a375a32173a371 box27686_10_gram299_run0_eq (box27686_10_gram299_run32_eq)

private def box27686_10_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram299_run32 0 0 1 7 (-77369874984236) false).map Grid.toRows)
private def box27686_10_gram299_left : Option (Grid 12) := box27686_10_gram299_leftRows.map Grid.ofRows
private theorem box27686_10_gram299_left_eq : splitChild? row27686Orientation.signs box27686_10_gram299_run32 0 0 1 7 (-77369874984236) false = box27686_10_gram299_left := by decide +kernel

private def box27686_10_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram299_run32 0 0 1 7 (-77369874984236) true).map Grid.toRows)
private def box27686_10_gram299_right : Option (Grid 12) := box27686_10_gram299_rightRows.map Grid.ofRows
private theorem box27686_10_gram299_right_eq : splitChild? row27686Orientation.signs box27686_10_gram299_run32 0 0 1 7 (-77369874984236) true = box27686_10_gram299_right := by decide +kernel

private def box27686_10_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram299_left.bind (run row27686Orientation.signs 32 0x76939673769296726372976276919681637197318621914086b996b861a592a3a9839083987382738173763280918741a6218621a9409840974091408230961061a58493a2738273807390436352605280919871847153719741a041843150314031a6212130321061a587a375a3a27352732173a073914375a1a471a3715371437197317031a62121303210))).map Grid.toRows)
private def box27686_10_gram300_run0 : Option (Grid 12) := box27686_10_gram300_run0Rows.map Grid.ofRows
private theorem box27686_10_gram300_run0_eq : (box27686_10_gram299_left.bind (run row27686Orientation.signs 32 0x76939673769296726372976276919681637197318621914086b996b861a592a3a9839083987382738173763280918741a6218621a9409840974091408230961061a58493a2738273807390436352605280919871847153719741a041843150314031a6212130321061a587a375a3a27352732173a073914375a1a471a3715371437197317031a62121303210)) = box27686_10_gram300_run0 := by decide +kernel

private def box27686_10_gram300_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram300_run0.bind (run row27686Orientation.signs 32 0x76939673769296726372976276919681637197318621914086b996b861a592a3a9839083987382738173763280918741a6218621a9409840974091408230961061a58493a273827380739043))).map Grid.toRows)
private def box27686_10_gram300_run32 : Option (Grid 12) := box27686_10_gram300_run32Rows.map Grid.ofRows
private theorem box27686_10_gram300_run32_eq : (box27686_10_gram300_run0.bind (run row27686Orientation.signs 32 0x76939673769296726372976276919681637197318621914086b996b861a592a3a9839083987382738173763280918741a6218621a9409840974091408230961061a58493a273827380739043)) = box27686_10_gram300_run32 := by decide +kernel

private def box27686_10_gram300_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram300_run32.bind (run row27686Orientation.signs 6 0x769396737692967263729762))).map Grid.toRows)
private def box27686_10_gram300_run64 : Option (Grid 12) := box27686_10_gram300_run64Rows.map Grid.ofRows
private theorem box27686_10_gram300_run64_eq : (box27686_10_gram300_run32.bind (run row27686Orientation.signs 6 0x769396737692967263729762)) = box27686_10_gram300_run64 := by decide +kernel

private theorem box27686_10_gram300_run : box27686_10_gram299_left.bind (run row27686Orientation.signs 70 0x76939673769296726372976276919681637197318621914086b996b861a592a3a9839083987382738173763280918741a6218621a9409840974091408230961061a58493a2738273807390436352605280919871847153719741a041843150314031a6212130321061a587a375a3a27352732173a073914375a1a471a3715371437197317031a62121303210) = box27686_10_gram300_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x76939673769296726372976276919681637197318621914086b996b861a592a3a9839083987382738173763280918741a6218621a9409840974091408230961061a58493a2738273807390436352605280919871847153719741a041843150314031a6212130321061a587a375a3a27352732173a073914375a1a471a3715371437197317031a62121303210 box27686_10_gram300_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x76939673769296726372976276919681637197318621914086b996b861a592a3a9839083987382738173763280918741a6218621a9409840974091408230961061a58493a273827380739043 box27686_10_gram300_run32_eq (box27686_10_gram300_run64_eq))

def box27686_10_gram300 : Tree 12 := .close 70 0x76939673769296726372976276919681637197318621914086b996b861a592a3a9839083987382738173763280918741a6218621a9409840974091408230961061a58493a2738273807390436352605280919871847153719741a041843150314031a6212130321061a587a375a3a27352732173a073914375a1a471a3715371437197317031a62121303210
private theorem box27686_10_gram300_checked : box27686_10_gram300.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram299_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram300_run (by decide +kernel)

private def box27686_10_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram299_right.bind (run row27686Orientation.signs 32 0xa283a2738273a38282612130321086b996b898b661a5967197419731a62186217621984091402130321061a58493a273827321738073904376a270328091847198314031a6212130321061a587a38473a2732173914387a1a3714371a621))).map Grid.toRows)
private def box27686_10_gram301_run0 : Option (Grid 12) := box27686_10_gram301_run0Rows.map Grid.ofRows
private theorem box27686_10_gram301_run0_eq : (box27686_10_gram299_right.bind (run row27686Orientation.signs 32 0xa283a2738273a38282612130321086b996b898b661a5967197419731a62186217621984091402130321061a58493a273827321738073904376a270328091847198314031a6212130321061a587a38473a2732173914387a1a3714371a621)) = box27686_10_gram301_run0 := by decide +kernel

private def box27686_10_gram301_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram301_run0.bind (run row27686Orientation.signs 15 0xa283a2738273a38282612130321086b996b898b661a5967197419731a621))).map Grid.toRows)
private def box27686_10_gram301_run32 : Option (Grid 12) := box27686_10_gram301_run32Rows.map Grid.ofRows
private theorem box27686_10_gram301_run32_eq : (box27686_10_gram301_run0.bind (run row27686Orientation.signs 15 0xa283a2738273a38282612130321086b996b898b661a5967197419731a621)) = box27686_10_gram301_run32 := by decide +kernel

private theorem box27686_10_gram301_run : box27686_10_gram299_right.bind (run row27686Orientation.signs 47 0xa283a2738273a38282612130321086b996b898b661a5967197419731a62186217621984091402130321061a58493a273827321738073904376a270328091847198314031a6212130321061a587a38473a2732173914387a1a3714371a621) = box27686_10_gram301_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0xa283a2738273a38282612130321086b996b898b661a5967197419731a62186217621984091402130321061a58493a273827321738073904376a270328091847198314031a6212130321061a587a38473a2732173914387a1a3714371a621 box27686_10_gram301_run0_eq (box27686_10_gram301_run32_eq)

def box27686_10_gram301 : Tree 12 := .close 47 0xa283a2738273a38282612130321086b996b898b661a5967197419731a62186217621984091402130321061a58493a273827321738073904376a270328091847198314031a6212130321061a587a38473a2732173914387a1a3714371a621
private theorem box27686_10_gram301_checked : box27686_10_gram301.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram299_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram301_run (by decide +kernel)

def box27686_10_gram299 : Tree 12 := .split 48 0x61a5a273a6212130321061a5a2732173a6212130321061a5a273a6212130321061a5a2732173a6212130321061a5a2732173a6212130321061a5a6212130a273321061a52173a6536352213032105273217321306320321087a375a32173a371 1 7 (-77369874984236) box27686_10_gram300 box27686_10_gram301
private theorem box27686_10_gram299_checked : box27686_10_gram299.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram295_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram299_run box27686_10_gram299_left_eq box27686_10_gram299_right_eq box27686_10_gram300_checked box27686_10_gram301_checked

def box27686_10_gram295 : Tree 12 := .split 12 0x6052321052735031213032102173537150412130321075a1 3 7 (-22592081055775) box27686_10_gram296 box27686_10_gram299
private theorem box27686_10_gram295_checked : box27686_10_gram295.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram294_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram295_run box27686_10_gram295_left_eq box27686_10_gram295_right_eq box27686_10_gram296_checked box27686_10_gram299_checked

private def box27686_10_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram294_right.bind (run row27686Orientation.signs 23 0x321021732130321021736152503121306320321052732173605253715041213032105273217387a175a121303210))).map Grid.toRows)
private def box27686_10_gram302_run0 : Option (Grid 12) := box27686_10_gram302_run0Rows.map Grid.ofRows
private theorem box27686_10_gram302_run0_eq : (box27686_10_gram294_right.bind (run row27686Orientation.signs 23 0x321021732130321021736152503121306320321052732173605253715041213032105273217387a175a121303210)) = box27686_10_gram302_run0 := by decide +kernel

private theorem box27686_10_gram302_run : box27686_10_gram294_right.bind (run row27686Orientation.signs 23 0x321021732130321021736152503121306320321052732173605253715041213032105273217387a175a121303210) = box27686_10_gram302_run0 :=
  box27686_10_gram302_run0_eq

private def box27686_10_gram302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram302_run0 0 0 3 7 (-22592081055775) false).map Grid.toRows)
private def box27686_10_gram302_left : Option (Grid 12) := box27686_10_gram302_leftRows.map Grid.ofRows
private theorem box27686_10_gram302_left_eq : splitChild? row27686Orientation.signs box27686_10_gram302_run0 0 0 3 7 (-22592081055775) false = box27686_10_gram302_left := by decide +kernel

private def box27686_10_gram302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram302_run0 0 0 3 7 (-22592081055775) true).map Grid.toRows)
private def box27686_10_gram302_right : Option (Grid 12) := box27686_10_gram302_rightRows.map Grid.ofRows
private theorem box27686_10_gram302_right_eq : splitChild? row27686Orientation.signs box27686_10_gram302_run0 0 0 3 7 (-22592081055775) true = box27686_10_gram302_right := by decide +kernel

private def box27686_10_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram302_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6961086b996b898b661a5a621862163216021984021309610321086b961a58493a27382732173807370328041a621984021309610321061a58493a273217360525031a62198402130321061a58493a2735273217380735073a653635270328091847153719831843140312130321087a375a3527321739143a37153714371))).map Grid.toRows)
private def box27686_10_gram303_run0 : Option (Grid 12) := box27686_10_gram303_run0Rows.map Grid.ofRows
private theorem box27686_10_gram303_run0_eq : (box27686_10_gram302_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6961086b996b898b661a5a621862163216021984021309610321086b961a58493a27382732173807370328041a621984021309610321061a58493a273217360525031a62198402130321061a58493a2735273217380735073a653635270328091847153719831843140312130321087a375a3527321739143a37153714371)) = box27686_10_gram303_run0 := by decide +kernel

private def box27686_10_gram303_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram303_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6961086b996b898b661a5a621862163216021984021309610321086b961a58493a27382732173807370328041a621984021309610321061a58493a2732173))).map Grid.toRows)
private def box27686_10_gram303_run32 : Option (Grid 12) := box27686_10_gram303_run32Rows.map Grid.ofRows
private theorem box27686_10_gram303_run32_eq : (box27686_10_gram303_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6961086b996b898b661a5a621862163216021984021309610321086b961a58493a27382732173807370328041a621984021309610321061a58493a2732173)) = box27686_10_gram303_run32 := by decide +kernel

private def box27686_10_gram303_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram303_run32.bind (run row27686Orientation.signs 3 0x63b996b8b398))).map Grid.toRows)
private def box27686_10_gram303_run64 : Option (Grid 12) := box27686_10_gram303_run64Rows.map Grid.ofRows
private theorem box27686_10_gram303_run64_eq : (box27686_10_gram303_run32.bind (run row27686Orientation.signs 3 0x63b996b8b398)) = box27686_10_gram303_run64 := by decide +kernel

private theorem box27686_10_gram303_run : box27686_10_gram302_left.bind (run row27686Orientation.signs 67 0x63b996b8b39898b6961086b996b898b661a5a621862163216021984021309610321086b961a58493a27382732173807370328041a621984021309610321061a58493a273217360525031a62198402130321061a58493a2735273217380735073a653635270328091847153719831843140312130321087a375a3527321739143a37153714371) = box27686_10_gram303_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x63b996b8b39898b6961086b996b898b661a5a621862163216021984021309610321086b961a58493a27382732173807370328041a621984021309610321061a58493a273217360525031a62198402130321061a58493a2735273217380735073a653635270328091847153719831843140312130321087a375a3527321739143a37153714371 box27686_10_gram303_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x63b996b8b39898b6961086b996b898b661a5a621862163216021984021309610321086b961a58493a27382732173807370328041a621984021309610321061a58493a2732173 box27686_10_gram303_run32_eq (box27686_10_gram303_run64_eq))

def box27686_10_gram303 : Tree 12 := .close 67 0x63b996b8b39898b6961086b996b898b661a5a621862163216021984021309610321086b961a58493a27382732173807370328041a621984021309610321061a58493a273217360525031a62198402130321061a58493a2735273217380735073a653635270328091847153719831843140312130321087a375a3527321739143a37153714371
private theorem box27686_10_gram303_checked : box27686_10_gram303.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram302_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram303_run (by decide +kernel)

private def box27686_10_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram302_right.bind (run row27686Orientation.signs 25 0x61a57032a62161a5a62161a5a62161a5a62121303210a27352732173321021732130321021732130321087a375a32173a371))).map Grid.toRows)
private def box27686_10_gram304_run0 : Option (Grid 12) := box27686_10_gram304_run0Rows.map Grid.ofRows
private theorem box27686_10_gram304_run0_eq : (box27686_10_gram302_right.bind (run row27686Orientation.signs 25 0x61a57032a62161a5a62161a5a62161a5a62121303210a27352732173321021732130321021732130321087a375a32173a371)) = box27686_10_gram304_run0 := by decide +kernel

private theorem box27686_10_gram304_run : box27686_10_gram302_right.bind (run row27686Orientation.signs 25 0x61a57032a62161a5a62161a5a62161a5a62121303210a27352732173321021732130321021732130321087a375a32173a371) = box27686_10_gram304_run0 :=
  box27686_10_gram304_run0_eq

private def box27686_10_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram304_run0 0 0 1 7 (-77369874984236) false).map Grid.toRows)
private def box27686_10_gram304_left : Option (Grid 12) := box27686_10_gram304_leftRows.map Grid.ofRows
private theorem box27686_10_gram304_left_eq : splitChild? row27686Orientation.signs box27686_10_gram304_run0 0 0 1 7 (-77369874984236) false = box27686_10_gram304_left := by decide +kernel

private def box27686_10_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram304_run0 0 0 1 7 (-77369874984236) true).map Grid.toRows)
private def box27686_10_gram304_right : Option (Grid 12) := box27686_10_gram304_rightRows.map Grid.ofRows
private theorem box27686_10_gram304_right_eq : splitChild? row27686Orientation.signs box27686_10_gram304_run0 0 0 1 7 (-77369874984236) true = box27686_10_gram304_right := by decide +kernel

private def box27686_10_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram304_left.bind (run row27686Orientation.signs 32 0x8621619086b996b898b661a5987360528261a62186219740961086b961a5a27382735273904360529741504150314031a621984021309610321061a587a375a38493a273527321738073985395439143605275a1857184715471a371537143717031a621))).map Grid.toRows)
private def box27686_10_gram305_run0 : Option (Grid 12) := box27686_10_gram305_run0Rows.map Grid.ofRows
private theorem box27686_10_gram305_run0_eq : (box27686_10_gram304_left.bind (run row27686Orientation.signs 32 0x8621619086b996b898b661a5987360528261a62186219740961086b961a5a27382735273904360529741504150314031a621984021309610321061a587a375a38493a273527321738073985395439143605275a1857184715471a371537143717031a621)) = box27686_10_gram305_run0 := by decide +kernel

private def box27686_10_gram305_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram305_run0.bind (run row27686Orientation.signs 18 0x8621619086b996b898b661a5987360528261a62186219740961086b961a5a27382735273))).map Grid.toRows)
private def box27686_10_gram305_run32 : Option (Grid 12) := box27686_10_gram305_run32Rows.map Grid.ofRows
private theorem box27686_10_gram305_run32_eq : (box27686_10_gram305_run0.bind (run row27686Orientation.signs 18 0x8621619086b996b898b661a5987360528261a62186219740961086b961a5a27382735273)) = box27686_10_gram305_run32 := by decide +kernel

private theorem box27686_10_gram305_run : box27686_10_gram304_left.bind (run row27686Orientation.signs 50 0x8621619086b996b898b661a5987360528261a62186219740961086b961a5a27382735273904360529741504150314031a621984021309610321061a587a375a38493a273527321738073985395439143605275a1857184715471a371537143717031a621) = box27686_10_gram305_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x8621619086b996b898b661a5987360528261a62186219740961086b961a5a27382735273904360529741504150314031a621984021309610321061a587a375a38493a273527321738073985395439143605275a1857184715471a371537143717031a621 box27686_10_gram305_run0_eq (box27686_10_gram305_run32_eq)

def box27686_10_gram305 : Tree 12 := .close 50 0x8621619086b996b898b661a5987360528261a62186219740961086b961a5a27382735273904360529741504150314031a621984021309610321061a587a375a38493a273527321738073985395439143605275a1857184715471a371537143717031a621
private theorem box27686_10_gram305_checked : box27686_10_gram305.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram304_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram305_run (by decide +kernel)

private def box27686_10_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram304_right.bind (run row27686Orientation.signs 32 0x76919671976197417621914061a5a6932173904363529671974140317621a9402130321061a552a3a27352732173a073914376a2a471a37163715371437197317031a621))).map Grid.toRows)
private def box27686_10_gram306_run0 : Option (Grid 12) := box27686_10_gram306_run0Rows.map Grid.ofRows
private theorem box27686_10_gram306_run0_eq : (box27686_10_gram304_right.bind (run row27686Orientation.signs 32 0x76919671976197417621914061a5a6932173904363529671974140317621a9402130321061a552a3a27352732173a073914376a2a471a37163715371437197317031a621)) = box27686_10_gram306_run0 := by decide +kernel

private def box27686_10_gram306_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram306_run0.bind (run row27686Orientation.signs 2 0x76919671))).map Grid.toRows)
private def box27686_10_gram306_run32 : Option (Grid 12) := box27686_10_gram306_run32Rows.map Grid.ofRows
private theorem box27686_10_gram306_run32_eq : (box27686_10_gram306_run0.bind (run row27686Orientation.signs 2 0x76919671)) = box27686_10_gram306_run32 := by decide +kernel

private theorem box27686_10_gram306_run : box27686_10_gram304_right.bind (run row27686Orientation.signs 34 0x76919671976197417621914061a5a6932173904363529671974140317621a9402130321061a552a3a27352732173a073914376a2a471a37163715371437197317031a621) = box27686_10_gram306_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x76919671976197417621914061a5a6932173904363529671974140317621a9402130321061a552a3a27352732173a073914376a2a471a37163715371437197317031a621 box27686_10_gram306_run0_eq (box27686_10_gram306_run32_eq)

def box27686_10_gram306 : Tree 12 := .close 34 0x76919671976197417621914061a5a6932173904363529671974140317621a9402130321061a552a3a27352732173a073914376a2a471a37163715371437197317031a621
private theorem box27686_10_gram306_checked : box27686_10_gram306.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram304_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram306_run (by decide +kernel)

def box27686_10_gram304 : Tree 12 := .split 25 0x61a57032a62161a5a62161a5a62161a5a62121303210a27352732173321021732130321021732130321087a375a32173a371 1 7 (-77369874984236) box27686_10_gram305 box27686_10_gram306
private theorem box27686_10_gram304_checked : box27686_10_gram304.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram302_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram304_run box27686_10_gram304_left_eq box27686_10_gram304_right_eq box27686_10_gram305_checked box27686_10_gram306_checked

def box27686_10_gram302 : Tree 12 := .split 23 0x321021732130321021736152503121306320321052732173605253715041213032105273217387a175a121303210 3 7 (-22592081055775) box27686_10_gram303 box27686_10_gram304
private theorem box27686_10_gram302_checked : box27686_10_gram302.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram294_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram302_run box27686_10_gram302_left_eq box27686_10_gram302_right_eq box27686_10_gram303_checked box27686_10_gram304_checked

def box27686_10_gram294 : Tree 12 := .split 17 0x2173321021739140923021308431503140313270a9749574a4715371437197317031 1 10 (135756195730783) box27686_10_gram295 box27686_10_gram302
private theorem box27686_10_gram294_checked : box27686_10_gram294.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram270_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram294_run box27686_10_gram294_left_eq box27686_10_gram294_right_eq box27686_10_gram295_checked box27686_10_gram302_checked

def box27686_10_gram270 : Tree 12 := .split 2 0x437575a3 1 7 (-89047139133546) box27686_10_gram271 box27686_10_gram294
theorem box27686_10_gram270_checked : box27686_10_gram270.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram269_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram270_run box27686_10_gram270_left_eq box27686_10_gram270_right_eq box27686_10_gram271_checked box27686_10_gram294_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
