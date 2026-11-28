module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box29.Bounds

/-! # Gram checks for row 30328 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_29_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram23_right.bind (run row30328Orientation.signs 3 0x65a7a1b5ba75))).map Grid.toRows)
private def box30328_29_gram129_run0 : Option (Grid 12) := box30328_29_gram129_run0Rows.map Grid.ofRows
private theorem box30328_29_gram129_run0_eq : (box30328_29_gram23_right.bind (run row30328Orientation.signs 3 0x65a7a1b5ba75)) = box30328_29_gram129_run0 := by decide +kernel

private theorem box30328_29_gram129_run : box30328_29_gram23_right.bind (run row30328Orientation.signs 3 0x65a7a1b5ba75) = box30328_29_gram129_run0 :=
  box30328_29_gram129_run0_eq

private def box30328_29_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram129_run0 0 0 0 5 (96827986068339) false).map Grid.toRows)
private def box30328_29_gram129_left : Option (Grid 12) := box30328_29_gram129_leftRows.map Grid.ofRows
private theorem box30328_29_gram129_left_eq : splitChild? row30328Orientation.signs box30328_29_gram129_run0 0 0 0 5 (96827986068339) false = box30328_29_gram129_left := by decide +kernel

private def box30328_29_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram129_run0 0 0 0 5 (96827986068339) true).map Grid.toRows)
private def box30328_29_gram129_right : Option (Grid 12) := box30328_29_gram129_rightRows.map Grid.ofRows
private theorem box30328_29_gram129_right_eq : splitChild? row30328Orientation.signs box30328_29_gram129_run0 0 0 0 5 (96827986068339) true = box30328_29_gram129_right := by decide +kernel

private def box30328_29_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram129_left.bind (run row30328Orientation.signs 3 0xa052b0512150))).map Grid.toRows)
private def box30328_29_gram130_run0 : Option (Grid 12) := box30328_29_gram130_run0Rows.map Grid.ofRows
private theorem box30328_29_gram130_run0_eq : (box30328_29_gram129_left.bind (run row30328Orientation.signs 3 0xa052b0512150)) = box30328_29_gram130_run0 := by decide +kernel

private theorem box30328_29_gram130_run : box30328_29_gram129_left.bind (run row30328Orientation.signs 3 0xa052b0512150) = box30328_29_gram130_run0 :=
  box30328_29_gram130_run0_eq

private def box30328_29_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram130_run0 0 0 0 7 (96827986068339) false).map Grid.toRows)
private def box30328_29_gram130_left : Option (Grid 12) := box30328_29_gram130_leftRows.map Grid.ofRows
private theorem box30328_29_gram130_left_eq : splitChild? row30328Orientation.signs box30328_29_gram130_run0 0 0 0 7 (96827986068339) false = box30328_29_gram130_left := by decide +kernel

private def box30328_29_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram130_run0 0 0 0 7 (96827986068339) true).map Grid.toRows)
private def box30328_29_gram130_right : Option (Grid 12) := box30328_29_gram130_rightRows.map Grid.ofRows
private theorem box30328_29_gram130_right_eq : splitChild? row30328Orientation.signs box30328_29_gram130_run0 0 0 0 7 (96827986068339) true = box30328_29_gram130_right := by decide +kernel

private def box30328_29_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram130_left.bind (run row30328Orientation.signs 1 0xb0a7))).map Grid.toRows)
private def box30328_29_gram131_run0 : Option (Grid 12) := box30328_29_gram131_run0Rows.map Grid.ofRows
private theorem box30328_29_gram131_run0_eq : (box30328_29_gram130_left.bind (run row30328Orientation.signs 1 0xb0a7)) = box30328_29_gram131_run0 := by decide +kernel

private theorem box30328_29_gram131_run : box30328_29_gram130_left.bind (run row30328Orientation.signs 1 0xb0a7) = box30328_29_gram131_run0 :=
  box30328_29_gram131_run0_eq

private def box30328_29_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram131_run0 0 0 5 7 (-149416916714766) false).map Grid.toRows)
private def box30328_29_gram131_left : Option (Grid 12) := box30328_29_gram131_leftRows.map Grid.ofRows
private theorem box30328_29_gram131_left_eq : splitChild? row30328Orientation.signs box30328_29_gram131_run0 0 0 5 7 (-149416916714766) false = box30328_29_gram131_left := by decide +kernel

private def box30328_29_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram131_run0 0 0 5 7 (-149416916714766) true).map Grid.toRows)
private def box30328_29_gram131_right : Option (Grid 12) := box30328_29_gram131_rightRows.map Grid.ofRows
private theorem box30328_29_gram131_right_eq : splitChild? row30328Orientation.signs box30328_29_gram131_run0 0 0 5 7 (-149416916714766) true = box30328_29_gram131_right := by decide +kernel

private def box30328_29_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram131_left.bind (run row30328Orientation.signs 8 0x70a5a075a051a120a0b7b0a7ba75a072))).map Grid.toRows)
private def box30328_29_gram132_run0 : Option (Grid 12) := box30328_29_gram132_run0Rows.map Grid.ofRows
private theorem box30328_29_gram132_run0_eq : (box30328_29_gram131_left.bind (run row30328Orientation.signs 8 0x70a5a075a051a120a0b7b0a7ba75a072)) = box30328_29_gram132_run0 := by decide +kernel

private theorem box30328_29_gram132_run : box30328_29_gram131_left.bind (run row30328Orientation.signs 8 0x70a5a075a051a120a0b7b0a7ba75a072) = box30328_29_gram132_run0 :=
  box30328_29_gram132_run0_eq

def box30328_29_gram132 : Tree 12 := .close 8 0x70a5a075a051a120a0b7b0a7ba75a072
private theorem box30328_29_gram132_checked : box30328_29_gram132.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram131_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram132_run (by decide +kernel)

private def box30328_29_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram131_right.bind (run row30328Orientation.signs 4 0x50b7b0a7a0b5ba75))).map Grid.toRows)
private def box30328_29_gram133_run0 : Option (Grid 12) := box30328_29_gram133_run0Rows.map Grid.ofRows
private theorem box30328_29_gram133_run0_eq : (box30328_29_gram131_right.bind (run row30328Orientation.signs 4 0x50b7b0a7a0b5ba75)) = box30328_29_gram133_run0 := by decide +kernel

private theorem box30328_29_gram133_run : box30328_29_gram131_right.bind (run row30328Orientation.signs 4 0x50b7b0a7a0b5ba75) = box30328_29_gram133_run0 :=
  box30328_29_gram133_run0_eq

def box30328_29_gram133 : Tree 12 := .close 4 0x50b7b0a7a0b5ba75
private theorem box30328_29_gram133_checked : box30328_29_gram133.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram131_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram133_run (by decide +kernel)

def box30328_29_gram131 : Tree 12 := .split 1 0xb0a7 5 7 (-149416916714766) box30328_29_gram132 box30328_29_gram133
private theorem box30328_29_gram131_checked : box30328_29_gram131.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram130_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram131_run box30328_29_gram131_left_eq box30328_29_gram131_right_eq box30328_29_gram132_checked box30328_29_gram133_checked

private def box30328_29_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram130_right.bind (run row30328Orientation.signs 8 0xa0726072712072a6a67272a6a6727230))).map Grid.toRows)
private def box30328_29_gram134_run0 : Option (Grid 12) := box30328_29_gram134_run0Rows.map Grid.ofRows
private theorem box30328_29_gram134_run0_eq : (box30328_29_gram130_right.bind (run row30328Orientation.signs 8 0xa0726072712072a6a67272a6a6727230)) = box30328_29_gram134_run0 := by decide +kernel

private theorem box30328_29_gram134_run : box30328_29_gram130_right.bind (run row30328Orientation.signs 8 0xa0726072712072a6a67272a6a6727230) = box30328_29_gram134_run0 :=
  box30328_29_gram134_run0_eq

private def box30328_29_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram134_run0 0 0 5 7 (-149416916714766) false).map Grid.toRows)
private def box30328_29_gram134_left : Option (Grid 12) := box30328_29_gram134_leftRows.map Grid.ofRows
private theorem box30328_29_gram134_left_eq : splitChild? row30328Orientation.signs box30328_29_gram134_run0 0 0 5 7 (-149416916714766) false = box30328_29_gram134_left := by decide +kernel

private def box30328_29_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram134_run0 0 0 5 7 (-149416916714766) true).map Grid.toRows)
private def box30328_29_gram134_right : Option (Grid 12) := box30328_29_gram134_rightRows.map Grid.ofRows
private theorem box30328_29_gram134_right_eq : splitChild? row30328Orientation.signs box30328_29_gram134_run0 0 0 5 7 (-149416916714766) true = box30328_29_gram134_right := by decide +kernel

private def box30328_29_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram134_left.bind (run row30328Orientation.signs 4 0x71a5a051a1b5ba75))).map Grid.toRows)
private def box30328_29_gram135_run0 : Option (Grid 12) := box30328_29_gram135_run0Rows.map Grid.ofRows
private theorem box30328_29_gram135_run0_eq : (box30328_29_gram134_left.bind (run row30328Orientation.signs 4 0x71a5a051a1b5ba75)) = box30328_29_gram135_run0 := by decide +kernel

private theorem box30328_29_gram135_run : box30328_29_gram134_left.bind (run row30328Orientation.signs 4 0x71a5a051a1b5ba75) = box30328_29_gram135_run0 :=
  box30328_29_gram135_run0_eq

private def box30328_29_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram135_run0 0 0 0 7 (108078129635756) false).map Grid.toRows)
private def box30328_29_gram135_left : Option (Grid 12) := box30328_29_gram135_leftRows.map Grid.ofRows
private theorem box30328_29_gram135_left_eq : splitChild? row30328Orientation.signs box30328_29_gram135_run0 0 0 0 7 (108078129635756) false = box30328_29_gram135_left := by decide +kernel

private def box30328_29_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram135_run0 0 0 0 7 (108078129635756) true).map Grid.toRows)
private def box30328_29_gram135_right : Option (Grid 12) := box30328_29_gram135_rightRows.map Grid.ofRows
private theorem box30328_29_gram135_right_eq : splitChild? row30328Orientation.signs box30328_29_gram135_run0 0 0 0 7 (108078129635756) true = box30328_29_gram135_right := by decide +kernel

private def box30328_29_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram135_left.bind (run row30328Orientation.signs 7 0x70525071725171507120721072a0))).map Grid.toRows)
private def box30328_29_gram136_run0 : Option (Grid 12) := box30328_29_gram136_run0Rows.map Grid.ofRows
private theorem box30328_29_gram136_run0_eq : (box30328_29_gram135_left.bind (run row30328Orientation.signs 7 0x70525071725171507120721072a0)) = box30328_29_gram136_run0 := by decide +kernel

private theorem box30328_29_gram136_run : box30328_29_gram135_left.bind (run row30328Orientation.signs 7 0x70525071725171507120721072a0) = box30328_29_gram136_run0 :=
  box30328_29_gram136_run0_eq

def box30328_29_gram136 : Tree 12 := .close 7 0x70525071725171507120721072a0
private theorem box30328_29_gram136_checked : box30328_29_gram136.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram135_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram136_run (by decide +kernel)

private def box30328_29_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram135_right.bind (run row30328Orientation.signs 9 0x50a7a075a0b7b0a5a07272a0a073a0727230))).map Grid.toRows)
private def box30328_29_gram137_run0 : Option (Grid 12) := box30328_29_gram137_run0Rows.map Grid.ofRows
private theorem box30328_29_gram137_run0_eq : (box30328_29_gram135_right.bind (run row30328Orientation.signs 9 0x50a7a075a0b7b0a5a07272a0a073a0727230)) = box30328_29_gram137_run0 := by decide +kernel

private theorem box30328_29_gram137_run : box30328_29_gram135_right.bind (run row30328Orientation.signs 9 0x50a7a075a0b7b0a5a07272a0a073a0727230) = box30328_29_gram137_run0 :=
  box30328_29_gram137_run0_eq

def box30328_29_gram137 : Tree 12 := .close 9 0x50a7a075a0b7b0a5a07272a0a073a0727230
private theorem box30328_29_gram137_checked : box30328_29_gram137.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram135_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram137_run (by decide +kernel)

def box30328_29_gram135 : Tree 12 := .split 4 0x71a5a051a1b5ba75 0 7 (108078129635756) box30328_29_gram136 box30328_29_gram137
private theorem box30328_29_gram135_checked : box30328_29_gram135.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram134_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram135_run box30328_29_gram135_left_eq box30328_29_gram135_right_eq box30328_29_gram136_checked box30328_29_gram137_checked

private def box30328_29_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram134_right.bind (run row30328Orientation.signs 15 0x765165707650652071206120721071a56075652065b7a1b771a5ba756075))).map Grid.toRows)
private def box30328_29_gram138_run0 : Option (Grid 12) := box30328_29_gram138_run0Rows.map Grid.ofRows
private theorem box30328_29_gram138_run0_eq : (box30328_29_gram134_right.bind (run row30328Orientation.signs 15 0x765165707650652071206120721071a56075652065b7a1b771a5ba756075)) = box30328_29_gram138_run0 := by decide +kernel

private theorem box30328_29_gram138_run : box30328_29_gram134_right.bind (run row30328Orientation.signs 15 0x765165707650652071206120721071a56075652065b7a1b771a5ba756075) = box30328_29_gram138_run0 :=
  box30328_29_gram138_run0_eq

def box30328_29_gram138 : Tree 12 := .close 15 0x765165707650652071206120721071a56075652065b7a1b771a5ba756075
private theorem box30328_29_gram138_checked : box30328_29_gram138.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram134_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram138_run (by decide +kernel)

def box30328_29_gram134 : Tree 12 := .split 8 0xa0726072712072a6a67272a6a6727230 5 7 (-149416916714766) box30328_29_gram135 box30328_29_gram138
private theorem box30328_29_gram134_checked : box30328_29_gram134.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram130_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram134_run box30328_29_gram134_left_eq box30328_29_gram134_right_eq box30328_29_gram135_checked box30328_29_gram138_checked

def box30328_29_gram130 : Tree 12 := .split 3 0xa052b0512150 0 7 (96827986068339) box30328_29_gram131 box30328_29_gram134
private theorem box30328_29_gram130_checked : box30328_29_gram130.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram129_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram130_run box30328_29_gram130_left_eq box30328_29_gram130_right_eq box30328_29_gram131_checked box30328_29_gram134_checked

private def box30328_29_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram129_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_29_gram139_run0 : Option (Grid 12) := box30328_29_gram139_run0Rows.map Grid.ofRows
private theorem box30328_29_gram139_run0_eq : (box30328_29_gram129_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_29_gram139_run0 := by decide +kernel

private theorem box30328_29_gram139_run : box30328_29_gram129_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_29_gram139_run0 :=
  box30328_29_gram139_run0_eq

private def box30328_29_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram139_run0 0 0 0 7 (96827986068339) false).map Grid.toRows)
private def box30328_29_gram139_left : Option (Grid 12) := box30328_29_gram139_leftRows.map Grid.ofRows
private theorem box30328_29_gram139_left_eq : splitChild? row30328Orientation.signs box30328_29_gram139_run0 0 0 0 7 (96827986068339) false = box30328_29_gram139_left := by decide +kernel

private def box30328_29_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram139_run0 0 0 0 7 (96827986068339) true).map Grid.toRows)
private def box30328_29_gram139_right : Option (Grid 12) := box30328_29_gram139_rightRows.map Grid.ofRows
private theorem box30328_29_gram139_right_eq : splitChild? row30328Orientation.signs box30328_29_gram139_run0 0 0 0 7 (96827986068339) true = box30328_29_gram139_right := by decide +kernel

private def box30328_29_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram139_left.bind (run row30328Orientation.signs 1 0x7120))).map Grid.toRows)
private def box30328_29_gram140_run0 : Option (Grid 12) := box30328_29_gram140_run0Rows.map Grid.ofRows
private theorem box30328_29_gram140_run0_eq : (box30328_29_gram139_left.bind (run row30328Orientation.signs 1 0x7120)) = box30328_29_gram140_run0 := by decide +kernel

private theorem box30328_29_gram140_run : box30328_29_gram139_left.bind (run row30328Orientation.signs 1 0x7120) = box30328_29_gram140_run0 :=
  box30328_29_gram140_run0_eq

private def box30328_29_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram140_run0 0 0 5 7 (-149416916714766) false).map Grid.toRows)
private def box30328_29_gram140_left : Option (Grid 12) := box30328_29_gram140_leftRows.map Grid.ofRows
private theorem box30328_29_gram140_left_eq : splitChild? row30328Orientation.signs box30328_29_gram140_run0 0 0 5 7 (-149416916714766) false = box30328_29_gram140_left := by decide +kernel

private def box30328_29_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram140_run0 0 0 5 7 (-149416916714766) true).map Grid.toRows)
private def box30328_29_gram140_right : Option (Grid 12) := box30328_29_gram140_rightRows.map Grid.ofRows
private theorem box30328_29_gram140_right_eq : splitChild? row30328Orientation.signs box30328_29_gram140_run0 0 0 5 7 (-149416916714766) true = box30328_29_gram140_right := by decide +kernel

private def box30328_29_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram140_left.bind (run row30328Orientation.signs 12 0x70a5a075a051a1b7a0b7a072b052712072b5b2a571a5ba75))).map Grid.toRows)
private def box30328_29_gram141_run0 : Option (Grid 12) := box30328_29_gram141_run0Rows.map Grid.ofRows
private theorem box30328_29_gram141_run0_eq : (box30328_29_gram140_left.bind (run row30328Orientation.signs 12 0x70a5a075a051a1b7a0b7a072b052712072b5b2a571a5ba75)) = box30328_29_gram141_run0 := by decide +kernel

private theorem box30328_29_gram141_run : box30328_29_gram140_left.bind (run row30328Orientation.signs 12 0x70a5a075a051a1b7a0b7a072b052712072b5b2a571a5ba75) = box30328_29_gram141_run0 :=
  box30328_29_gram141_run0_eq

def box30328_29_gram141 : Tree 12 := .close 12 0x70a5a075a051a1b7a0b7a072b052712072b5b2a571a5ba75
private theorem box30328_29_gram141_checked : box30328_29_gram141.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram140_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram141_run (by decide +kernel)

private def box30328_29_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram140_right.bind (run row30328Orientation.signs 10 0xb0a7a075a072b052a051a1b772b5b2a571a5ba75))).map Grid.toRows)
private def box30328_29_gram142_run0 : Option (Grid 12) := box30328_29_gram142_run0Rows.map Grid.ofRows
private theorem box30328_29_gram142_run0_eq : (box30328_29_gram140_right.bind (run row30328Orientation.signs 10 0xb0a7a075a072b052a051a1b772b5b2a571a5ba75)) = box30328_29_gram142_run0 := by decide +kernel

private theorem box30328_29_gram142_run : box30328_29_gram140_right.bind (run row30328Orientation.signs 10 0xb0a7a075a072b052a051a1b772b5b2a571a5ba75) = box30328_29_gram142_run0 :=
  box30328_29_gram142_run0_eq

def box30328_29_gram142 : Tree 12 := .close 10 0xb0a7a075a072b052a051a1b772b5b2a571a5ba75
private theorem box30328_29_gram142_checked : box30328_29_gram142.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram140_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram142_run (by decide +kernel)

def box30328_29_gram140 : Tree 12 := .split 1 0x7120 5 7 (-149416916714766) box30328_29_gram141 box30328_29_gram142
private theorem box30328_29_gram140_checked : box30328_29_gram140.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram139_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram140_run box30328_29_gram140_left_eq box30328_29_gram140_right_eq box30328_29_gram141_checked box30328_29_gram142_checked

private def box30328_29_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram139_right.bind (run row30328Orientation.signs 4 0x712072a6a6727230))).map Grid.toRows)
private def box30328_29_gram143_run0 : Option (Grid 12) := box30328_29_gram143_run0Rows.map Grid.ofRows
private theorem box30328_29_gram143_run0_eq : (box30328_29_gram139_right.bind (run row30328Orientation.signs 4 0x712072a6a6727230)) = box30328_29_gram143_run0 := by decide +kernel

private theorem box30328_29_gram143_run : box30328_29_gram139_right.bind (run row30328Orientation.signs 4 0x712072a6a6727230) = box30328_29_gram143_run0 :=
  box30328_29_gram143_run0_eq

private def box30328_29_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram143_run0 0 0 5 7 (-149416916714766) false).map Grid.toRows)
private def box30328_29_gram143_left : Option (Grid 12) := box30328_29_gram143_leftRows.map Grid.ofRows
private theorem box30328_29_gram143_left_eq : splitChild? row30328Orientation.signs box30328_29_gram143_run0 0 0 5 7 (-149416916714766) false = box30328_29_gram143_left := by decide +kernel

private def box30328_29_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram143_run0 0 0 5 7 (-149416916714766) true).map Grid.toRows)
private def box30328_29_gram143_right : Option (Grid 12) := box30328_29_gram143_rightRows.map Grid.ofRows
private theorem box30328_29_gram143_right_eq : splitChild? row30328Orientation.signs box30328_29_gram143_run0 0 0 5 7 (-149416916714766) true = box30328_29_gram143_right := by decide +kernel

private def box30328_29_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram143_left.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75))).map Grid.toRows)
private def box30328_29_gram144_run0 : Option (Grid 12) := box30328_29_gram144_run0Rows.map Grid.ofRows
private theorem box30328_29_gram144_run0_eq : (box30328_29_gram143_left.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75)) = box30328_29_gram144_run0 := by decide +kernel

private theorem box30328_29_gram144_run : box30328_29_gram143_left.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75) = box30328_29_gram144_run0 :=
  box30328_29_gram144_run0_eq

private def box30328_29_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram144_run0 0 0 0 5 (108078129635756) false).map Grid.toRows)
private def box30328_29_gram144_left : Option (Grid 12) := box30328_29_gram144_leftRows.map Grid.ofRows
private theorem box30328_29_gram144_left_eq : splitChild? row30328Orientation.signs box30328_29_gram144_run0 0 0 0 5 (108078129635756) false = box30328_29_gram144_left := by decide +kernel

private def box30328_29_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram144_run0 0 0 0 5 (108078129635756) true).map Grid.toRows)
private def box30328_29_gram144_right : Option (Grid 12) := box30328_29_gram144_rightRows.map Grid.ofRows
private theorem box30328_29_gram144_right_eq : splitChild? row30328Orientation.signs box30328_29_gram144_run0 0 0 0 5 (108078129635756) true = box30328_29_gram144_right := by decide +kernel

private def box30328_29_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram144_left.bind (run row30328Orientation.signs 8 0x71a5a1b7712072a0a072a05172502150))).map Grid.toRows)
private def box30328_29_gram145_run0 : Option (Grid 12) := box30328_29_gram145_run0Rows.map Grid.ofRows
private theorem box30328_29_gram145_run0_eq : (box30328_29_gram144_left.bind (run row30328Orientation.signs 8 0x71a5a1b7712072a0a072a05172502150)) = box30328_29_gram145_run0 := by decide +kernel

private theorem box30328_29_gram145_run : box30328_29_gram144_left.bind (run row30328Orientation.signs 8 0x71a5a1b7712072a0a072a05172502150) = box30328_29_gram145_run0 :=
  box30328_29_gram145_run0_eq

private def box30328_29_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram145_run0 0 0 0 7 (108078129635756) false).map Grid.toRows)
private def box30328_29_gram145_left : Option (Grid 12) := box30328_29_gram145_leftRows.map Grid.ofRows
private theorem box30328_29_gram145_left_eq : splitChild? row30328Orientation.signs box30328_29_gram145_run0 0 0 0 7 (108078129635756) false = box30328_29_gram145_left := by decide +kernel

private def box30328_29_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram145_run0 0 0 0 7 (108078129635756) true).map Grid.toRows)
private def box30328_29_gram145_right : Option (Grid 12) := box30328_29_gram145_rightRows.map Grid.ofRows
private theorem box30328_29_gram145_right_eq : splitChild? row30328Orientation.signs box30328_29_gram145_run0 0 0 0 7 (108078129635756) true = box30328_29_gram145_right := by decide +kernel

private def box30328_29_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram145_left.bind (run row30328Orientation.signs 3 0x517071507120))).map Grid.toRows)
private def box30328_29_gram146_run0 : Option (Grid 12) := box30328_29_gram146_run0Rows.map Grid.ofRows
private theorem box30328_29_gram146_run0_eq : (box30328_29_gram145_left.bind (run row30328Orientation.signs 3 0x517071507120)) = box30328_29_gram146_run0 := by decide +kernel

private theorem box30328_29_gram146_run : box30328_29_gram145_left.bind (run row30328Orientation.signs 3 0x517071507120) = box30328_29_gram146_run0 :=
  box30328_29_gram146_run0_eq

def box30328_29_gram146 : Tree 12 := .close 3 0x517071507120
private theorem box30328_29_gram146_checked : box30328_29_gram146.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram145_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram146_run (by decide +kernel)

private def box30328_29_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram145_right.bind (run row30328Orientation.signs 8 0x50717150712071a5a172723071207210))).map Grid.toRows)
private def box30328_29_gram147_run0 : Option (Grid 12) := box30328_29_gram147_run0Rows.map Grid.ofRows
private theorem box30328_29_gram147_run0_eq : (box30328_29_gram145_right.bind (run row30328Orientation.signs 8 0x50717150712071a5a172723071207210)) = box30328_29_gram147_run0 := by decide +kernel

private theorem box30328_29_gram147_run : box30328_29_gram145_right.bind (run row30328Orientation.signs 8 0x50717150712071a5a172723071207210) = box30328_29_gram147_run0 :=
  box30328_29_gram147_run0_eq

def box30328_29_gram147 : Tree 12 := .close 8 0x50717150712071a5a172723071207210
private theorem box30328_29_gram147_checked : box30328_29_gram147.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram145_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram147_run (by decide +kernel)

def box30328_29_gram145 : Tree 12 := .split 8 0x71a5a1b7712072a0a072a05172502150 0 7 (108078129635756) box30328_29_gram146 box30328_29_gram147
private theorem box30328_29_gram145_checked : box30328_29_gram145.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram144_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram145_run box30328_29_gram145_left_eq box30328_29_gram145_right_eq box30328_29_gram146_checked box30328_29_gram147_checked

private def box30328_29_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram144_right.bind (run row30328Orientation.signs 6 0x721071a5a1b7712031202150))).map Grid.toRows)
private def box30328_29_gram148_run0 : Option (Grid 12) := box30328_29_gram148_run0Rows.map Grid.ofRows
private theorem box30328_29_gram148_run0_eq : (box30328_29_gram144_right.bind (run row30328Orientation.signs 6 0x721071a5a1b7712031202150)) = box30328_29_gram148_run0 := by decide +kernel

private theorem box30328_29_gram148_run : box30328_29_gram144_right.bind (run row30328Orientation.signs 6 0x721071a5a1b7712031202150) = box30328_29_gram148_run0 :=
  box30328_29_gram148_run0_eq

private def box30328_29_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram148_run0 0 0 0 7 (108078129635756) false).map Grid.toRows)
private def box30328_29_gram148_left : Option (Grid 12) := box30328_29_gram148_leftRows.map Grid.ofRows
private theorem box30328_29_gram148_left_eq : splitChild? row30328Orientation.signs box30328_29_gram148_run0 0 0 0 7 (108078129635756) false = box30328_29_gram148_left := by decide +kernel

private def box30328_29_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram148_run0 0 0 0 7 (108078129635756) true).map Grid.toRows)
private def box30328_29_gram148_right : Option (Grid 12) := box30328_29_gram148_rightRows.map Grid.ofRows
private theorem box30328_29_gram148_right_eq : splitChild? row30328Orientation.signs box30328_29_gram148_run0 0 0 0 7 (108078129635756) true = box30328_29_gram148_right := by decide +kernel

private def box30328_29_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram148_left.bind (run row30328Orientation.signs 8 0x10a5a175a075a0725071725171507120))).map Grid.toRows)
private def box30328_29_gram149_run0 : Option (Grid 12) := box30328_29_gram149_run0Rows.map Grid.ofRows
private theorem box30328_29_gram149_run0_eq : (box30328_29_gram148_left.bind (run row30328Orientation.signs 8 0x10a5a175a075a0725071725171507120)) = box30328_29_gram149_run0 := by decide +kernel

private theorem box30328_29_gram149_run : box30328_29_gram148_left.bind (run row30328Orientation.signs 8 0x10a5a175a075a0725071725171507120) = box30328_29_gram149_run0 :=
  box30328_29_gram149_run0_eq

def box30328_29_gram149 : Tree 12 := .close 8 0x10a5a175a075a0725071725171507120
private theorem box30328_29_gram149_checked : box30328_29_gram149.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram148_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram149_run (by decide +kernel)

private def box30328_29_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram148_right.bind (run row30328Orientation.signs 32 0xb2656583b2738653657263726352725165b053708650715071305320321053b7b07365b0b3a03170a3723172a0726072b052b271b071a05132707210b1a571a5a1756572a1207120b0a7a0738073a0727230))).map Grid.toRows)
private def box30328_29_gram150_run0 : Option (Grid 12) := box30328_29_gram150_run0Rows.map Grid.ofRows
private theorem box30328_29_gram150_run0_eq : (box30328_29_gram148_right.bind (run row30328Orientation.signs 32 0xb2656583b2738653657263726352725165b053708650715071305320321053b7b07365b0b3a03170a3723172a0726072b052b271b071a05132707210b1a571a5a1756572a1207120b0a7a0738073a0727230)) = box30328_29_gram150_run0 := by decide +kernel

private def box30328_29_gram150_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram150_run0.bind (run row30328Orientation.signs 9 0xb2656583b2738653657263726352725165b0))).map Grid.toRows)
private def box30328_29_gram150_run32 : Option (Grid 12) := box30328_29_gram150_run32Rows.map Grid.ofRows
private theorem box30328_29_gram150_run32_eq : (box30328_29_gram150_run0.bind (run row30328Orientation.signs 9 0xb2656583b2738653657263726352725165b0)) = box30328_29_gram150_run32 := by decide +kernel

private theorem box30328_29_gram150_run : box30328_29_gram148_right.bind (run row30328Orientation.signs 41 0xb2656583b2738653657263726352725165b053708650715071305320321053b7b07365b0b3a03170a3723172a0726072b052b271b071a05132707210b1a571a5a1756572a1207120b0a7a0738073a0727230) = box30328_29_gram150_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0xb2656583b2738653657263726352725165b053708650715071305320321053b7b07365b0b3a03170a3723172a0726072b052b271b071a05132707210b1a571a5a1756572a1207120b0a7a0738073a0727230 box30328_29_gram150_run0_eq (box30328_29_gram150_run32_eq)

def box30328_29_gram150 : Tree 12 := .close 41 0xb2656583b2738653657263726352725165b053708650715071305320321053b7b07365b0b3a03170a3723172a0726072b052b271b071a05132707210b1a571a5a1756572a1207120b0a7a0738073a0727230
private theorem box30328_29_gram150_checked : box30328_29_gram150.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram148_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram150_run (by decide +kernel)

def box30328_29_gram148 : Tree 12 := .split 6 0x721071a5a1b7712031202150 0 7 (108078129635756) box30328_29_gram149 box30328_29_gram150
private theorem box30328_29_gram148_checked : box30328_29_gram148.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram144_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram148_run box30328_29_gram148_left_eq box30328_29_gram148_right_eq box30328_29_gram149_checked box30328_29_gram150_checked

def box30328_29_gram144 : Tree 12 := .split 3 0x71a5a1b5ba75 0 5 (108078129635756) box30328_29_gram145 box30328_29_gram148
private theorem box30328_29_gram144_checked : box30328_29_gram144.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram143_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram144_run box30328_29_gram144_left_eq box30328_29_gram144_right_eq box30328_29_gram145_checked box30328_29_gram148_checked

private def box30328_29_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram143_right.bind (run row30328Orientation.signs 11 0xa075a0b7a0b5b052b210b0a7b052a051a1b771a5ba75))).map Grid.toRows)
private def box30328_29_gram151_run0 : Option (Grid 12) := box30328_29_gram151_run0Rows.map Grid.ofRows
private theorem box30328_29_gram151_run0_eq : (box30328_29_gram143_right.bind (run row30328Orientation.signs 11 0xa075a0b7a0b5b052b210b0a7b052a051a1b771a5ba75)) = box30328_29_gram151_run0 := by decide +kernel

private theorem box30328_29_gram151_run : box30328_29_gram143_right.bind (run row30328Orientation.signs 11 0xa075a0b7a0b5b052b210b0a7b052a051a1b771a5ba75) = box30328_29_gram151_run0 :=
  box30328_29_gram151_run0_eq

def box30328_29_gram151 : Tree 12 := .close 11 0xa075a0b7a0b5b052b210b0a7b052a051a1b771a5ba75
private theorem box30328_29_gram151_checked : box30328_29_gram151.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram143_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram151_run (by decide +kernel)

def box30328_29_gram143 : Tree 12 := .split 4 0x712072a6a6727230 5 7 (-149416916714766) box30328_29_gram144 box30328_29_gram151
private theorem box30328_29_gram143_checked : box30328_29_gram143.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram139_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram143_run box30328_29_gram143_left_eq box30328_29_gram143_right_eq box30328_29_gram144_checked box30328_29_gram151_checked

def box30328_29_gram139 : Tree 12 := .split 1 0x2150 0 7 (96827986068339) box30328_29_gram140 box30328_29_gram143
private theorem box30328_29_gram139_checked : box30328_29_gram139.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram129_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram139_run box30328_29_gram139_left_eq box30328_29_gram139_right_eq box30328_29_gram140_checked box30328_29_gram143_checked

def box30328_29_gram129 : Tree 12 := .split 3 0x65a7a1b5ba75 0 5 (96827986068339) box30328_29_gram130 box30328_29_gram139
theorem box30328_29_gram129_checked : box30328_29_gram129.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram23_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram129_run box30328_29_gram129_left_eq box30328_29_gram129_right_eq box30328_29_gram130_checked box30328_29_gram139_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
