module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box13.Bounds

/-! # Gram checks for row 8141 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box8141_13_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram52_right.bind (run row8141Orientation.signs 1 0x76b9))).map Grid.toRows)
private def box8141_13_gram130_run0 : Option (Grid 12) := box8141_13_gram130_run0Rows.map Grid.ofRows
private theorem box8141_13_gram130_run0_eq : (box8141_13_gram52_right.bind (run row8141Orientation.signs 1 0x76b9)) = box8141_13_gram130_run0 := by decide +kernel

private theorem box8141_13_gram130_run : box8141_13_gram52_right.bind (run row8141Orientation.signs 1 0x76b9) = box8141_13_gram130_run0 :=
  box8141_13_gram130_run0_eq

private def box8141_13_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram130_run0 0 0 1 7 (99402893836332) false).map Grid.toRows)
private def box8141_13_gram130_left : Option (Grid 12) := box8141_13_gram130_leftRows.map Grid.ofRows
private theorem box8141_13_gram130_left_eq : splitChild? row8141Orientation.signs box8141_13_gram130_run0 0 0 1 7 (99402893836332) false = box8141_13_gram130_left := by decide +kernel

private def box8141_13_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram130_run0 0 0 1 7 (99402893836332) true).map Grid.toRows)
private def box8141_13_gram130_right : Option (Grid 12) := box8141_13_gram130_rightRows.map Grid.ofRows
private theorem box8141_13_gram130_right_eq : splitChild? row8141Orientation.signs box8141_13_gram130_run0 0 0 1 7 (99402893836332) true = box8141_13_gram130_right := by decide +kernel

private theorem box8141_13_gram131_run : box8141_13_gram130_left.bind (run row8141Orientation.signs 0 0x0) = box8141_13_gram130_left :=
  run_from_zero row8141Orientation.signs 0 box8141_13_gram130_left

private def box8141_13_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram130_left 0 0 1 9 (144961224811986) false).map Grid.toRows)
private def box8141_13_gram131_left : Option (Grid 12) := box8141_13_gram131_leftRows.map Grid.ofRows
private theorem box8141_13_gram131_left_eq : splitChild? row8141Orientation.signs box8141_13_gram130_left 0 0 1 9 (144961224811986) false = box8141_13_gram131_left := by decide +kernel

private def box8141_13_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram130_left 0 0 1 9 (144961224811986) true).map Grid.toRows)
private def box8141_13_gram131_right : Option (Grid 12) := box8141_13_gram131_rightRows.map Grid.ofRows
private theorem box8141_13_gram131_right_eq : splitChild? row8141Orientation.signs box8141_13_gram130_left 0 0 1 9 (144961224811986) true = box8141_13_gram131_right := by decide +kernel

private def box8141_13_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram131_left.bind (run row8141Orientation.signs 2 0x76b1b197))).map Grid.toRows)
private def box8141_13_gram132_run0 : Option (Grid 12) := box8141_13_gram132_run0Rows.map Grid.ofRows
private theorem box8141_13_gram132_run0_eq : (box8141_13_gram131_left.bind (run row8141Orientation.signs 2 0x76b1b197)) = box8141_13_gram132_run0 := by decide +kernel

private theorem box8141_13_gram132_run : box8141_13_gram131_left.bind (run row8141Orientation.signs 2 0x76b1b197) = box8141_13_gram132_run0 :=
  box8141_13_gram132_run0_eq

private def box8141_13_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram132_run0 0 0 1 7 (87449460213998) false).map Grid.toRows)
private def box8141_13_gram132_left : Option (Grid 12) := box8141_13_gram132_leftRows.map Grid.ofRows
private theorem box8141_13_gram132_left_eq : splitChild? row8141Orientation.signs box8141_13_gram132_run0 0 0 1 7 (87449460213998) false = box8141_13_gram132_left := by decide +kernel

private def box8141_13_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram132_run0 0 0 1 7 (87449460213998) true).map Grid.toRows)
private def box8141_13_gram132_right : Option (Grid 12) := box8141_13_gram132_rightRows.map Grid.ofRows
private theorem box8141_13_gram132_right_eq : splitChild? row8141Orientation.signs box8141_13_gram132_run0 0 0 1 7 (87449460213998) true = box8141_13_gram132_right := by decide +kernel

private def box8141_13_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram132_left.bind (run row8141Orientation.signs 6 0xb470b062b071607140717031))).map Grid.toRows)
private def box8141_13_gram133_run0 : Option (Grid 12) := box8141_13_gram133_run0Rows.map Grid.ofRows
private theorem box8141_13_gram133_run0_eq : (box8141_13_gram132_left.bind (run row8141Orientation.signs 6 0xb470b062b071607140717031)) = box8141_13_gram133_run0 := by decide +kernel

private theorem box8141_13_gram133_run : box8141_13_gram132_left.bind (run row8141Orientation.signs 6 0xb470b062b071607140717031) = box8141_13_gram133_run0 :=
  box8141_13_gram133_run0_eq

private def box8141_13_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram133_run0 0 0 1 9 (134252325745020) false).map Grid.toRows)
private def box8141_13_gram133_left : Option (Grid 12) := box8141_13_gram133_leftRows.map Grid.ofRows
private theorem box8141_13_gram133_left_eq : splitChild? row8141Orientation.signs box8141_13_gram133_run0 0 0 1 9 (134252325745020) false = box8141_13_gram133_left := by decide +kernel

private def box8141_13_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram133_run0 0 0 1 9 (134252325745020) true).map Grid.toRows)
private def box8141_13_gram133_right : Option (Grid 12) := box8141_13_gram133_rightRows.map Grid.ofRows
private theorem box8141_13_gram133_right_eq : splitChild? row8141Orientation.signs box8141_13_gram133_run0 0 0 1 9 (134252325745020) true = box8141_13_gram133_right := by decide +kernel

private def box8141_13_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram133_left.bind (run row8141Orientation.signs 5 0x519090b7b07181b9b194))).map Grid.toRows)
private def box8141_13_gram134_run0 : Option (Grid 12) := box8141_13_gram134_run0Rows.map Grid.ofRows
private theorem box8141_13_gram134_run0_eq : (box8141_13_gram133_left.bind (run row8141Orientation.signs 5 0x519090b7b07181b9b194)) = box8141_13_gram134_run0 := by decide +kernel

private theorem box8141_13_gram134_run : box8141_13_gram133_left.bind (run row8141Orientation.signs 5 0x519090b7b07181b9b194) = box8141_13_gram134_run0 :=
  box8141_13_gram134_run0_eq

private def box8141_13_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram134_run0 0 0 1 7 (81472743402831) false).map Grid.toRows)
private def box8141_13_gram134_left : Option (Grid 12) := box8141_13_gram134_leftRows.map Grid.ofRows
private theorem box8141_13_gram134_left_eq : splitChild? row8141Orientation.signs box8141_13_gram134_run0 0 0 1 7 (81472743402831) false = box8141_13_gram134_left := by decide +kernel

private def box8141_13_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram134_run0 0 0 1 7 (81472743402831) true).map Grid.toRows)
private def box8141_13_gram134_right : Option (Grid 12) := box8141_13_gram134_rightRows.map Grid.ofRows
private theorem box8141_13_gram134_right_eq : splitChild? row8141Orientation.signs box8141_13_gram134_run0 0 0 1 7 (81472743402831) true = box8141_13_gram134_right := by decide +kernel

private def box8141_13_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram134_left.bind (run row8141Orientation.signs 32 0x50b2b5925092b26192412170721072b642b621b6b2a592a5a2435091a971a471a371a1b8816432402140b276a1b5619496b1b4914371b0715190724051b8b1977491907140717031))).map Grid.toRows)
private def box8141_13_gram135_run0 : Option (Grid 12) := box8141_13_gram135_run0Rows.map Grid.ofRows
private theorem box8141_13_gram135_run0_eq : (box8141_13_gram134_left.bind (run row8141Orientation.signs 32 0x50b2b5925092b26192412170721072b642b621b6b2a592a5a2435091a971a471a371a1b8816432402140b276a1b5619496b1b4914371b0715190724051b8b1977491907140717031)) = box8141_13_gram135_run0 := by decide +kernel

private def box8141_13_gram135_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram135_run0.bind (run row8141Orientation.signs 4 0x50b2b5925092b261))).map Grid.toRows)
private def box8141_13_gram135_run32 : Option (Grid 12) := box8141_13_gram135_run32Rows.map Grid.ofRows
private theorem box8141_13_gram135_run32_eq : (box8141_13_gram135_run0.bind (run row8141Orientation.signs 4 0x50b2b5925092b261)) = box8141_13_gram135_run32 := by decide +kernel

private theorem box8141_13_gram135_run : box8141_13_gram134_left.bind (run row8141Orientation.signs 36 0x50b2b5925092b26192412170721072b642b621b6b2a592a5a2435091a971a471a371a1b8816432402140b276a1b5619496b1b4914371b0715190724051b8b1977491907140717031) = box8141_13_gram135_run32 :=
  run_from_eq row8141Orientation.signs 32 4 0x50b2b5925092b26192412170721072b642b621b6b2a592a5a2435091a971a471a371a1b8816432402140b276a1b5619496b1b4914371b0715190724051b8b1977491907140717031 box8141_13_gram135_run0_eq (box8141_13_gram135_run32_eq)

def box8141_13_gram135 : Tree 12 := .close 36 0x50b2b5925092b26192412170721072b642b621b6b2a592a5a2435091a971a471a371a1b8816432402140b276a1b5619496b1b4914371b0715190724051b8b1977491907140717031
private theorem box8141_13_gram135_checked : box8141_13_gram135.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram134_left = true :=
  Tree.checkToFrom_close_eq box8141_13_gram135_run (by decide +kernel)

private def box8141_13_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram134_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_13_gram136_run0 : Option (Grid 12) := box8141_13_gram136_run0Rows.map Grid.ofRows
private theorem box8141_13_gram136_run0_eq : (box8141_13_gram134_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_13_gram136_run0 := by decide +kernel

private theorem box8141_13_gram136_run : box8141_13_gram134_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_13_gram136_run0 :=
  box8141_13_gram136_run0_eq

def box8141_13_gram136 : Tree 12 := .close 1 0x9071
private theorem box8141_13_gram136_checked : box8141_13_gram136.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram134_right = true :=
  Tree.checkToFrom_close_eq box8141_13_gram136_run (by decide +kernel)

def box8141_13_gram134 : Tree 12 := .split 5 0x519090b7b07181b9b194 1 7 (81472743402831) box8141_13_gram135 box8141_13_gram136
private theorem box8141_13_gram134_checked : box8141_13_gram134.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram133_left = true :=
  Tree.checkToFrom_split_eq box8141_13_gram134_run box8141_13_gram134_left_eq box8141_13_gram134_right_eq box8141_13_gram135_checked box8141_13_gram136_checked

private def box8141_13_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram133_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_13_gram137_run0 : Option (Grid 12) := box8141_13_gram137_run0Rows.map Grid.ofRows
private theorem box8141_13_gram137_run0_eq : (box8141_13_gram133_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_13_gram137_run0 := by decide +kernel

private theorem box8141_13_gram137_run : box8141_13_gram133_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_13_gram137_run0 :=
  box8141_13_gram137_run0_eq

def box8141_13_gram137 : Tree 12 := .close 1 0x9071
private theorem box8141_13_gram137_checked : box8141_13_gram137.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram133_right = true :=
  Tree.checkToFrom_close_eq box8141_13_gram137_run (by decide +kernel)

def box8141_13_gram133 : Tree 12 := .split 6 0xb470b062b071607140717031 1 9 (134252325745020) box8141_13_gram134 box8141_13_gram137
private theorem box8141_13_gram133_checked : box8141_13_gram133.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram132_left = true :=
  Tree.checkToFrom_split_eq box8141_13_gram133_run box8141_13_gram133_left_eq box8141_13_gram133_right_eq box8141_13_gram134_checked box8141_13_gram137_checked

private def box8141_13_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram132_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_13_gram138_run0 : Option (Grid 12) := box8141_13_gram138_run0Rows.map Grid.ofRows
private theorem box8141_13_gram138_run0_eq : (box8141_13_gram132_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_13_gram138_run0 := by decide +kernel

private theorem box8141_13_gram138_run : box8141_13_gram132_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_13_gram138_run0 :=
  box8141_13_gram138_run0_eq

def box8141_13_gram138 : Tree 12 := .close 1 0x9071
private theorem box8141_13_gram138_checked : box8141_13_gram138.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram132_right = true :=
  Tree.checkToFrom_close_eq box8141_13_gram138_run (by decide +kernel)

def box8141_13_gram132 : Tree 12 := .split 2 0x76b1b197 1 7 (87449460213998) box8141_13_gram133 box8141_13_gram138
private theorem box8141_13_gram132_checked : box8141_13_gram132.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram131_left = true :=
  Tree.checkToFrom_split_eq box8141_13_gram132_run box8141_13_gram132_left_eq box8141_13_gram132_right_eq box8141_13_gram133_checked box8141_13_gram138_checked

private def box8141_13_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram131_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_13_gram139_run0 : Option (Grid 12) := box8141_13_gram139_run0Rows.map Grid.ofRows
private theorem box8141_13_gram139_run0_eq : (box8141_13_gram131_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_13_gram139_run0 := by decide +kernel

private theorem box8141_13_gram139_run : box8141_13_gram131_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_13_gram139_run0 :=
  box8141_13_gram139_run0_eq

def box8141_13_gram139 : Tree 12 := .close 1 0x9071
private theorem box8141_13_gram139_checked : box8141_13_gram139.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram131_right = true :=
  Tree.checkToFrom_close_eq box8141_13_gram139_run (by decide +kernel)

def box8141_13_gram131 : Tree 12 := .split 0 0x0 1 9 (144961224811986) box8141_13_gram132 box8141_13_gram139
private theorem box8141_13_gram131_checked : box8141_13_gram131.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram130_left = true :=
  Tree.checkToFrom_split_eq box8141_13_gram131_run box8141_13_gram131_left_eq box8141_13_gram131_right_eq box8141_13_gram132_checked box8141_13_gram139_checked

private def box8141_13_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram130_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_13_gram140_run0 : Option (Grid 12) := box8141_13_gram140_run0Rows.map Grid.ofRows
private theorem box8141_13_gram140_run0_eq : (box8141_13_gram130_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_13_gram140_run0 := by decide +kernel

private theorem box8141_13_gram140_run : box8141_13_gram130_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_13_gram140_run0 :=
  box8141_13_gram140_run0_eq

def box8141_13_gram140 : Tree 12 := .close 1 0x9071
private theorem box8141_13_gram140_checked : box8141_13_gram140.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram130_right = true :=
  Tree.checkToFrom_close_eq box8141_13_gram140_run (by decide +kernel)

def box8141_13_gram130 : Tree 12 := .split 1 0x76b9 1 7 (99402893836332) box8141_13_gram131 box8141_13_gram140
theorem box8141_13_gram130_checked : box8141_13_gram130.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram52_right = true :=
  Tree.checkToFrom_split_eq box8141_13_gram130_run box8141_13_gram130_left_eq box8141_13_gram130_right_eq box8141_13_gram131_checked box8141_13_gram140_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
