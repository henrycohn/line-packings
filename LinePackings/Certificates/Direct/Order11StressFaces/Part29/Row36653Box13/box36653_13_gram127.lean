module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box13.Bounds

/-! # Gram checks for row 36653 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_13_gram127_run : box36653_13_gram67_right.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram67_right :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram67_right

private def box36653_13_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram67_right 0 0 0 8 (150724620255937) false).map Grid.toRows)
private def box36653_13_gram127_left : Option (Grid 11) := box36653_13_gram127_leftRows.map Grid.ofRows
private theorem box36653_13_gram127_left_eq : splitChild? row36653Orientation.signs box36653_13_gram67_right 0 0 0 8 (150724620255937) false = box36653_13_gram127_left := by decide +kernel

private def box36653_13_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram67_right 0 0 0 8 (150724620255937) true).map Grid.toRows)
private def box36653_13_gram127_right : Option (Grid 11) := box36653_13_gram127_rightRows.map Grid.ofRows
private theorem box36653_13_gram127_right_eq : splitChild? row36653Orientation.signs box36653_13_gram67_right 0 0 0 8 (150724620255937) true = box36653_13_gram127_right := by decide +kernel

private theorem box36653_13_gram128_run : box36653_13_gram127_left.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram127_left :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram127_left

private def box36653_13_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram127_left 0 0 5 8 (-51702171059240) false).map Grid.toRows)
private def box36653_13_gram128_left : Option (Grid 11) := box36653_13_gram128_leftRows.map Grid.ofRows
private theorem box36653_13_gram128_left_eq : splitChild? row36653Orientation.signs box36653_13_gram127_left 0 0 5 8 (-51702171059240) false = box36653_13_gram128_left := by decide +kernel

private def box36653_13_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram127_left 0 0 5 8 (-51702171059240) true).map Grid.toRows)
private def box36653_13_gram128_right : Option (Grid 11) := box36653_13_gram128_rightRows.map Grid.ofRows
private theorem box36653_13_gram128_right_eq : splitChild? row36653Orientation.signs box36653_13_gram127_left 0 0 5 8 (-51702171059240) true = box36653_13_gram128_right := by decide +kernel

private def box36653_13_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram128_left.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_13_gram129_run0 : Option (Grid 11) := box36653_13_gram129_run0Rows.map Grid.ofRows
private theorem box36653_13_gram129_run0_eq : (box36653_13_gram128_left.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_13_gram129_run0 := by decide +kernel

private theorem box36653_13_gram129_run : box36653_13_gram128_left.bind (run row36653Orientation.signs 1 0x53a8) = box36653_13_gram129_run0 :=
  box36653_13_gram129_run0_eq

private def box36653_13_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram129_run0 0 0 0 5 (60434718210763) false).map Grid.toRows)
private def box36653_13_gram129_left : Option (Grid 11) := box36653_13_gram129_leftRows.map Grid.ofRows
private theorem box36653_13_gram129_left_eq : splitChild? row36653Orientation.signs box36653_13_gram129_run0 0 0 0 5 (60434718210763) false = box36653_13_gram129_left := by decide +kernel

private def box36653_13_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram129_run0 0 0 0 5 (60434718210763) true).map Grid.toRows)
private def box36653_13_gram129_right : Option (Grid 11) := box36653_13_gram129_rightRows.map Grid.ofRows
private theorem box36653_13_gram129_right_eq : splitChild? row36653Orientation.signs box36653_13_gram129_run0 0 0 0 5 (60434718210763) true = box36653_13_gram129_right := by decide +kernel

private def box36653_13_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram129_left.bind (run row36653Orientation.signs 4 0x8053538050835320))).map Grid.toRows)
private def box36653_13_gram130_run0 : Option (Grid 11) := box36653_13_gram130_run0Rows.map Grid.ofRows
private theorem box36653_13_gram130_run0_eq : (box36653_13_gram129_left.bind (run row36653Orientation.signs 4 0x8053538050835320)) = box36653_13_gram130_run0 := by decide +kernel

private theorem box36653_13_gram130_run : box36653_13_gram129_left.bind (run row36653Orientation.signs 4 0x8053538050835320) = box36653_13_gram130_run0 :=
  box36653_13_gram130_run0_eq

def box36653_13_gram130 : Tree 11 := .close 4 0x8053538050835320
private theorem box36653_13_gram130_checked : box36653_13_gram130.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram129_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram130_run (by decide +kernel)

private theorem box36653_13_gram131_run : box36653_13_gram129_right.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram129_right :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram129_right

private def box36653_13_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram129_right 0 0 0 8 (125969007956762) false).map Grid.toRows)
private def box36653_13_gram131_left : Option (Grid 11) := box36653_13_gram131_leftRows.map Grid.ofRows
private theorem box36653_13_gram131_left_eq : splitChild? row36653Orientation.signs box36653_13_gram129_right 0 0 0 8 (125969007956762) false = box36653_13_gram131_left := by decide +kernel

private def box36653_13_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram129_right 0 0 0 8 (125969007956762) true).map Grid.toRows)
private def box36653_13_gram131_right : Option (Grid 11) := box36653_13_gram131_rightRows.map Grid.ofRows
private theorem box36653_13_gram131_right_eq : splitChild? row36653Orientation.signs box36653_13_gram129_right 0 0 0 8 (125969007956762) true = box36653_13_gram131_right := by decide +kernel

private theorem box36653_13_gram132_run : box36653_13_gram131_left.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram131_left :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram131_left

private def box36653_13_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram131_left 0 0 5 8 (-76457783358415) false).map Grid.toRows)
private def box36653_13_gram132_left : Option (Grid 11) := box36653_13_gram132_leftRows.map Grid.ofRows
private theorem box36653_13_gram132_left_eq : splitChild? row36653Orientation.signs box36653_13_gram131_left 0 0 5 8 (-76457783358415) false = box36653_13_gram132_left := by decide +kernel

private def box36653_13_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram131_left 0 0 5 8 (-76457783358415) true).map Grid.toRows)
private def box36653_13_gram132_right : Option (Grid 11) := box36653_13_gram132_rightRows.map Grid.ofRows
private theorem box36653_13_gram132_right_eq : splitChild? row36653Orientation.signs box36653_13_gram131_left 0 0 5 8 (-76457783358415) true = box36653_13_gram132_right := by decide +kernel

private def box36653_13_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram132_left.bind (run row36653Orientation.signs 4 0x531053a831808150))).map Grid.toRows)
private def box36653_13_gram133_run0 : Option (Grid 11) := box36653_13_gram133_run0Rows.map Grid.ofRows
private theorem box36653_13_gram133_run0_eq : (box36653_13_gram132_left.bind (run row36653Orientation.signs 4 0x531053a831808150)) = box36653_13_gram133_run0 := by decide +kernel

private theorem box36653_13_gram133_run : box36653_13_gram132_left.bind (run row36653Orientation.signs 4 0x531053a831808150) = box36653_13_gram133_run0 :=
  box36653_13_gram133_run0_eq

private def box36653_13_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram133_run0 0 0 0 5 (80824056934175) false).map Grid.toRows)
private def box36653_13_gram133_left : Option (Grid 11) := box36653_13_gram133_leftRows.map Grid.ofRows
private theorem box36653_13_gram133_left_eq : splitChild? row36653Orientation.signs box36653_13_gram133_run0 0 0 0 5 (80824056934175) false = box36653_13_gram133_left := by decide +kernel

private def box36653_13_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram133_run0 0 0 0 5 (80824056934175) true).map Grid.toRows)
private def box36653_13_gram133_right : Option (Grid 11) := box36653_13_gram133_rightRows.map Grid.ofRows
private theorem box36653_13_gram133_right_eq : splitChild? row36653Orientation.signs box36653_13_gram133_run0 0 0 0 5 (80824056934175) true = box36653_13_gram133_right := by decide +kernel

private def box36653_13_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram133_left.bind (run row36653Orientation.signs 2 0x80535380))).map Grid.toRows)
private def box36653_13_gram134_run0 : Option (Grid 11) := box36653_13_gram134_run0Rows.map Grid.ofRows
private theorem box36653_13_gram134_run0_eq : (box36653_13_gram133_left.bind (run row36653Orientation.signs 2 0x80535380)) = box36653_13_gram134_run0 := by decide +kernel

private theorem box36653_13_gram134_run : box36653_13_gram133_left.bind (run row36653Orientation.signs 2 0x80535380) = box36653_13_gram134_run0 :=
  box36653_13_gram134_run0_eq

def box36653_13_gram134 : Tree 11 := .close 2 0x80535380
private theorem box36653_13_gram134_checked : box36653_13_gram134.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram133_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram134_run (by decide +kernel)

private def box36653_13_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram133_right.bind (run row36653Orientation.signs 2 0x80535380))).map Grid.toRows)
private def box36653_13_gram135_run0 : Option (Grid 11) := box36653_13_gram135_run0Rows.map Grid.ofRows
private theorem box36653_13_gram135_run0_eq : (box36653_13_gram133_right.bind (run row36653Orientation.signs 2 0x80535380)) = box36653_13_gram135_run0 := by decide +kernel

private theorem box36653_13_gram135_run : box36653_13_gram133_right.bind (run row36653Orientation.signs 2 0x80535380) = box36653_13_gram135_run0 :=
  box36653_13_gram135_run0_eq

def box36653_13_gram135 : Tree 11 := .close 2 0x80535380
private theorem box36653_13_gram135_checked : box36653_13_gram135.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram133_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram135_run (by decide +kernel)

def box36653_13_gram133 : Tree 11 := .split 4 0x531053a831808150 0 5 (80824056934175) box36653_13_gram134 box36653_13_gram135
private theorem box36653_13_gram133_checked : box36653_13_gram133.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram132_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram133_run box36653_13_gram133_left_eq box36653_13_gram133_right_eq box36653_13_gram134_checked box36653_13_gram135_checked

private def box36653_13_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram132_right.bind (run row36653Orientation.signs 3 0x53a8a3855380))).map Grid.toRows)
private def box36653_13_gram136_run0 : Option (Grid 11) := box36653_13_gram136_run0Rows.map Grid.ofRows
private theorem box36653_13_gram136_run0_eq : (box36653_13_gram132_right.bind (run row36653Orientation.signs 3 0x53a8a3855380)) = box36653_13_gram136_run0 := by decide +kernel

private theorem box36653_13_gram136_run : box36653_13_gram132_right.bind (run row36653Orientation.signs 3 0x53a8a3855380) = box36653_13_gram136_run0 :=
  box36653_13_gram136_run0_eq

def box36653_13_gram136 : Tree 11 := .close 3 0x53a8a3855380
private theorem box36653_13_gram136_checked : box36653_13_gram136.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram132_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram136_run (by decide +kernel)

def box36653_13_gram132 : Tree 11 := .split 0 0x0 5 8 (-76457783358415) box36653_13_gram133 box36653_13_gram136
private theorem box36653_13_gram132_checked : box36653_13_gram132.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram131_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram132_run box36653_13_gram132_left_eq box36653_13_gram132_right_eq box36653_13_gram133_checked box36653_13_gram136_checked

private theorem box36653_13_gram137_run : box36653_13_gram131_right.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram131_right :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram131_right

private def box36653_13_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram131_right 0 0 5 8 (-76457783358415) false).map Grid.toRows)
private def box36653_13_gram137_left : Option (Grid 11) := box36653_13_gram137_leftRows.map Grid.ofRows
private theorem box36653_13_gram137_left_eq : splitChild? row36653Orientation.signs box36653_13_gram131_right 0 0 5 8 (-76457783358415) false = box36653_13_gram137_left := by decide +kernel

private def box36653_13_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram131_right 0 0 5 8 (-76457783358415) true).map Grid.toRows)
private def box36653_13_gram137_right : Option (Grid 11) := box36653_13_gram137_rightRows.map Grid.ofRows
private theorem box36653_13_gram137_right_eq : splitChild? row36653Orientation.signs box36653_13_gram131_right 0 0 5 8 (-76457783358415) true = box36653_13_gram137_right := by decide +kernel

private def box36653_13_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram137_left.bind (run row36653Orientation.signs 7 0x853053a8a3855380531031808150))).map Grid.toRows)
private def box36653_13_gram138_run0 : Option (Grid 11) := box36653_13_gram138_run0Rows.map Grid.ofRows
private theorem box36653_13_gram138_run0_eq : (box36653_13_gram137_left.bind (run row36653Orientation.signs 7 0x853053a8a3855380531031808150)) = box36653_13_gram138_run0 := by decide +kernel

private theorem box36653_13_gram138_run : box36653_13_gram137_left.bind (run row36653Orientation.signs 7 0x853053a8a3855380531031808150) = box36653_13_gram138_run0 :=
  box36653_13_gram138_run0_eq

def box36653_13_gram138 : Tree 11 := .close 7 0x853053a8a3855380531031808150
private theorem box36653_13_gram138_checked : box36653_13_gram138.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram137_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram138_run (by decide +kernel)

private def box36653_13_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram137_right.bind (run row36653Orientation.signs 3 0x53a8a3855380))).map Grid.toRows)
private def box36653_13_gram139_run0 : Option (Grid 11) := box36653_13_gram139_run0Rows.map Grid.ofRows
private theorem box36653_13_gram139_run0_eq : (box36653_13_gram137_right.bind (run row36653Orientation.signs 3 0x53a8a3855380)) = box36653_13_gram139_run0 := by decide +kernel

private theorem box36653_13_gram139_run : box36653_13_gram137_right.bind (run row36653Orientation.signs 3 0x53a8a3855380) = box36653_13_gram139_run0 :=
  box36653_13_gram139_run0_eq

def box36653_13_gram139 : Tree 11 := .close 3 0x53a8a3855380
private theorem box36653_13_gram139_checked : box36653_13_gram139.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram137_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram139_run (by decide +kernel)

def box36653_13_gram137 : Tree 11 := .split 0 0x0 5 8 (-76457783358415) box36653_13_gram138 box36653_13_gram139
private theorem box36653_13_gram137_checked : box36653_13_gram137.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram131_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram137_run box36653_13_gram137_left_eq box36653_13_gram137_right_eq box36653_13_gram138_checked box36653_13_gram139_checked

def box36653_13_gram131 : Tree 11 := .split 0 0x0 0 8 (125969007956762) box36653_13_gram132 box36653_13_gram137
private theorem box36653_13_gram131_checked : box36653_13_gram131.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram129_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram131_run box36653_13_gram131_left_eq box36653_13_gram131_right_eq box36653_13_gram132_checked box36653_13_gram137_checked

def box36653_13_gram129 : Tree 11 := .split 1 0x53a8 0 5 (60434718210763) box36653_13_gram130 box36653_13_gram131
private theorem box36653_13_gram129_checked : box36653_13_gram129.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram128_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram129_run box36653_13_gram129_left_eq box36653_13_gram129_right_eq box36653_13_gram130_checked box36653_13_gram131_checked

private def box36653_13_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram128_right.bind (run row36653Orientation.signs 3 0x508353a8a285))).map Grid.toRows)
private def box36653_13_gram140_run0 : Option (Grid 11) := box36653_13_gram140_run0Rows.map Grid.ofRows
private theorem box36653_13_gram140_run0_eq : (box36653_13_gram128_right.bind (run row36653Orientation.signs 3 0x508353a8a285)) = box36653_13_gram140_run0 := by decide +kernel

private theorem box36653_13_gram140_run : box36653_13_gram128_right.bind (run row36653Orientation.signs 3 0x508353a8a285) = box36653_13_gram140_run0 :=
  box36653_13_gram140_run0_eq

private def box36653_13_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram140_run0 0 0 0 5 (68766390754296) false).map Grid.toRows)
private def box36653_13_gram140_left : Option (Grid 11) := box36653_13_gram140_leftRows.map Grid.ofRows
private theorem box36653_13_gram140_left_eq : splitChild? row36653Orientation.signs box36653_13_gram140_run0 0 0 0 5 (68766390754296) false = box36653_13_gram140_left := by decide +kernel

private def box36653_13_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram140_run0 0 0 0 5 (68766390754296) true).map Grid.toRows)
private def box36653_13_gram140_right : Option (Grid 11) := box36653_13_gram140_rightRows.map Grid.ofRows
private theorem box36653_13_gram140_right_eq : splitChild? row36653Orientation.signs box36653_13_gram140_run0 0 0 0 5 (68766390754296) true = box36653_13_gram140_right := by decide +kernel

private def box36653_13_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram140_left.bind (run row36653Orientation.signs 8 0x40a5a083a052a240a3854085a083a05242514051548053802150a38550838053405154805380))).map Grid.toRows)
private def box36653_13_gram141_run0 : Option (Grid 11) := box36653_13_gram141_run0Rows.map Grid.ofRows
private theorem box36653_13_gram141_run0_eq : (box36653_13_gram140_left.bind (run row36653Orientation.signs 8 0x40a5a083a052a240a3854085a083a05242514051548053802150a38550838053405154805380)) = box36653_13_gram141_run0 := by decide +kernel

private def box36653_13_gram141_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram141_run0.bind (run row36653Orientation.signs 8 0x40a5a083a052a240a3854085a083a052425140515480))).map Grid.toRows)
private def box36653_13_gram141_run8 : Option (Grid 11) := box36653_13_gram141_run8Rows.map Grid.ofRows
private theorem box36653_13_gram141_run8_eq : (box36653_13_gram141_run0.bind (run row36653Orientation.signs 8 0x40a5a083a052a240a3854085a083a052425140515480)) = box36653_13_gram141_run8 := by decide +kernel

private def box36653_13_gram141_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram141_run8.bind (run row36653Orientation.signs 3 0x40a5a083a052))).map Grid.toRows)
private def box36653_13_gram141_run16 : Option (Grid 11) := box36653_13_gram141_run16Rows.map Grid.ofRows
private theorem box36653_13_gram141_run16_eq : (box36653_13_gram141_run8.bind (run row36653Orientation.signs 3 0x40a5a083a052)) = box36653_13_gram141_run16 := by decide +kernel

private theorem box36653_13_gram141_run : box36653_13_gram140_left.bind (run row36653Orientation.signs 19 0x40a5a083a052a240a3854085a083a05242514051548053802150a38550838053405154805380) = box36653_13_gram141_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x40a5a083a052a240a3854085a083a05242514051548053802150a38550838053405154805380 box36653_13_gram141_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x40a5a083a052a240a3854085a083a052425140515480 box36653_13_gram141_run8_eq (box36653_13_gram141_run16_eq))

def box36653_13_gram141 : Tree 11 := .close 19 0x40a5a083a052a240a3854085a083a05242514051548053802150a38550838053405154805380
private theorem box36653_13_gram141_checked : box36653_13_gram141.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram140_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram141_run (by decide +kernel)

private def box36653_13_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram140_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_13_gram142_run0 : Option (Grid 11) := box36653_13_gram142_run0Rows.map Grid.ofRows
private theorem box36653_13_gram142_run0_eq : (box36653_13_gram140_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_13_gram142_run0 := by decide +kernel

private theorem box36653_13_gram142_run : box36653_13_gram140_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_13_gram142_run0 :=
  box36653_13_gram142_run0_eq

private def box36653_13_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram142_run0 0 0 5 8 (-26946558760065) false).map Grid.toRows)
private def box36653_13_gram142_left : Option (Grid 11) := box36653_13_gram142_leftRows.map Grid.ofRows
private theorem box36653_13_gram142_left_eq : splitChild? row36653Orientation.signs box36653_13_gram142_run0 0 0 5 8 (-26946558760065) false = box36653_13_gram142_left := by decide +kernel

private def box36653_13_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram142_run0 0 0 5 8 (-26946558760065) true).map Grid.toRows)
private def box36653_13_gram142_right : Option (Grid 11) := box36653_13_gram142_rightRows.map Grid.ofRows
private theorem box36653_13_gram142_right_eq : splitChild? row36653Orientation.signs box36653_13_gram142_run0 0 0 5 8 (-26946558760065) true = box36653_13_gram142_right := by decide +kernel

private def box36653_13_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram142_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380))).map Grid.toRows)
private def box36653_13_gram143_run0 : Option (Grid 11) := box36653_13_gram143_run0Rows.map Grid.ofRows
private theorem box36653_13_gram143_run0_eq : (box36653_13_gram142_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380)) = box36653_13_gram143_run0 := by decide +kernel

private theorem box36653_13_gram143_run : box36653_13_gram142_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380) = box36653_13_gram143_run0 :=
  box36653_13_gram143_run0_eq

def box36653_13_gram143 : Tree 11 := .close 4 0x853053a8a3855380
private theorem box36653_13_gram143_checked : box36653_13_gram143.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram142_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram143_run (by decide +kernel)

private def box36653_13_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram142_right.bind (run row36653Orientation.signs 8 0x20a4a254a0544263a243a0434362643254a1a4514251405154a0a450a150324021a54385a054a08354a14251405154a0a450a250a150a340a21040a54385a185a083a0525480438081508140a385a2854085405154805380))).map Grid.toRows)
private def box36653_13_gram144_run0 : Option (Grid 11) := box36653_13_gram144_run0Rows.map Grid.ofRows
private theorem box36653_13_gram144_run0_eq : (box36653_13_gram142_right.bind (run row36653Orientation.signs 8 0x20a4a254a0544263a243a0434362643254a1a4514251405154a0a450a150324021a54385a054a08354a14251405154a0a450a250a150a340a21040a54385a185a083a0525480438081508140a385a2854085405154805380)) = box36653_13_gram144_run0 := by decide +kernel

private def box36653_13_gram144_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram144_run0.bind (run row36653Orientation.signs 8 0x20a4a254a0544263a243a0434362643254a1a4514251405154a0a450a150324021a54385a054a08354a14251405154a0a450a250a150a340a21040a54385a185a083a05254804380))).map Grid.toRows)
private def box36653_13_gram144_run8 : Option (Grid 11) := box36653_13_gram144_run8Rows.map Grid.ofRows
private theorem box36653_13_gram144_run8_eq : (box36653_13_gram144_run0.bind (run row36653Orientation.signs 8 0x20a4a254a0544263a243a0434362643254a1a4514251405154a0a450a150324021a54385a054a08354a14251405154a0a450a250a150a340a21040a54385a185a083a05254804380)) = box36653_13_gram144_run8 := by decide +kernel

private def box36653_13_gram144_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram144_run8.bind (run row36653Orientation.signs 8 0x20a4a254a0544263a243a0434362643254a1a4514251405154a0a450a150324021a54385a054a08354a14251405154a0a450a250a150a340))).map Grid.toRows)
private def box36653_13_gram144_run16 : Option (Grid 11) := box36653_13_gram144_run16Rows.map Grid.ofRows
private theorem box36653_13_gram144_run16_eq : (box36653_13_gram144_run8.bind (run row36653Orientation.signs 8 0x20a4a254a0544263a243a0434362643254a1a4514251405154a0a450a150324021a54385a054a08354a14251405154a0a450a250a150a340)) = box36653_13_gram144_run16 := by decide +kernel

private def box36653_13_gram144_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram144_run16.bind (run row36653Orientation.signs 8 0x20a4a254a0544263a243a0434362643254a1a4514251405154a0a450a150324021a54385a054a083))).map Grid.toRows)
private def box36653_13_gram144_run24 : Option (Grid 11) := box36653_13_gram144_run24Rows.map Grid.ofRows
private theorem box36653_13_gram144_run24_eq : (box36653_13_gram144_run16.bind (run row36653Orientation.signs 8 0x20a4a254a0544263a243a0434362643254a1a4514251405154a0a450a150324021a54385a054a083)) = box36653_13_gram144_run24 := by decide +kernel

private def box36653_13_gram144_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram144_run24.bind (run row36653Orientation.signs 8 0x20a4a254a0544263a243a0434362643254a1a45142514051))).map Grid.toRows)
private def box36653_13_gram144_run32 : Option (Grid 11) := box36653_13_gram144_run32Rows.map Grid.ofRows
private theorem box36653_13_gram144_run32_eq : (box36653_13_gram144_run24.bind (run row36653Orientation.signs 8 0x20a4a254a0544263a243a0434362643254a1a45142514051)) = box36653_13_gram144_run32 := by decide +kernel

private def box36653_13_gram144_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram144_run32.bind (run row36653Orientation.signs 4 0x20a4a254a0544263))).map Grid.toRows)
private def box36653_13_gram144_run40 : Option (Grid 11) := box36653_13_gram144_run40Rows.map Grid.ofRows
private theorem box36653_13_gram144_run40_eq : (box36653_13_gram144_run32.bind (run row36653Orientation.signs 4 0x20a4a254a0544263)) = box36653_13_gram144_run40 := by decide +kernel

private theorem box36653_13_gram144_run : box36653_13_gram142_right.bind (run row36653Orientation.signs 44 0x20a4a254a0544263a243a0434362643254a1a4514251405154a0a450a150324021a54385a054a08354a14251405154a0a450a250a150a340a21040a54385a185a083a0525480438081508140a385a2854085405154805380) = box36653_13_gram144_run40 :=
  run_from_eq row36653Orientation.signs 8 36 0x20a4a254a0544263a243a0434362643254a1a4514251405154a0a450a150324021a54385a054a08354a14251405154a0a450a250a150a340a21040a54385a185a083a0525480438081508140a385a2854085405154805380 box36653_13_gram144_run0_eq (run_from_eq row36653Orientation.signs 8 28 0x20a4a254a0544263a243a0434362643254a1a4514251405154a0a450a150324021a54385a054a08354a14251405154a0a450a250a150a340a21040a54385a185a083a05254804380 box36653_13_gram144_run8_eq (run_from_eq row36653Orientation.signs 8 20 0x20a4a254a0544263a243a0434362643254a1a4514251405154a0a450a150324021a54385a054a08354a14251405154a0a450a250a150a340 box36653_13_gram144_run16_eq (run_from_eq row36653Orientation.signs 8 12 0x20a4a254a0544263a243a0434362643254a1a4514251405154a0a450a150324021a54385a054a083 box36653_13_gram144_run24_eq (run_from_eq row36653Orientation.signs 8 4 0x20a4a254a0544263a243a0434362643254a1a45142514051 box36653_13_gram144_run32_eq (box36653_13_gram144_run40_eq)))))

def box36653_13_gram144 : Tree 11 := .close 44 0x20a4a254a0544263a243a0434362643254a1a4514251405154a0a450a150324021a54385a054a08354a14251405154a0a450a250a150a340a21040a54385a185a083a0525480438081508140a385a2854085405154805380
private theorem box36653_13_gram144_checked : box36653_13_gram144.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram142_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram144_run (by decide +kernel)

def box36653_13_gram142 : Tree 11 := .split 1 0x2150 5 8 (-26946558760065) box36653_13_gram143 box36653_13_gram144
private theorem box36653_13_gram142_checked : box36653_13_gram142.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram140_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram142_run box36653_13_gram142_left_eq box36653_13_gram142_right_eq box36653_13_gram143_checked box36653_13_gram144_checked

def box36653_13_gram140 : Tree 11 := .split 3 0x508353a8a285 0 5 (68766390754296) box36653_13_gram141 box36653_13_gram142
private theorem box36653_13_gram140_checked : box36653_13_gram140.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram128_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram140_run box36653_13_gram140_left_eq box36653_13_gram140_right_eq box36653_13_gram141_checked box36653_13_gram142_checked

def box36653_13_gram128 : Tree 11 := .split 0 0x0 5 8 (-51702171059240) box36653_13_gram129 box36653_13_gram140
private theorem box36653_13_gram128_checked : box36653_13_gram128.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram127_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram128_run box36653_13_gram128_left_eq box36653_13_gram128_right_eq box36653_13_gram129_checked box36653_13_gram140_checked

private def box36653_13_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram127_right.bind (run row36653Orientation.signs 3 0x326060838130))).map Grid.toRows)
private def box36653_13_gram145_run0 : Option (Grid 11) := box36653_13_gram145_run0Rows.map Grid.ofRows
private theorem box36653_13_gram145_run0_eq : (box36653_13_gram127_right.bind (run row36653Orientation.signs 3 0x326060838130)) = box36653_13_gram145_run0 := by decide +kernel

private theorem box36653_13_gram145_run : box36653_13_gram127_right.bind (run row36653Orientation.signs 3 0x326060838130) = box36653_13_gram145_run0 :=
  box36653_13_gram145_run0_eq

private def box36653_13_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram145_run0 0 0 5 8 (-51702171059240) false).map Grid.toRows)
private def box36653_13_gram145_left : Option (Grid 11) := box36653_13_gram145_leftRows.map Grid.ofRows
private theorem box36653_13_gram145_left_eq : splitChild? row36653Orientation.signs box36653_13_gram145_run0 0 0 5 8 (-51702171059240) false = box36653_13_gram145_left := by decide +kernel

private def box36653_13_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram145_run0 0 0 5 8 (-51702171059240) true).map Grid.toRows)
private def box36653_13_gram145_right : Option (Grid 11) := box36653_13_gram145_rightRows.map Grid.ofRows
private theorem box36653_13_gram145_right_eq : splitChild? row36653Orientation.signs box36653_13_gram145_run0 0 0 5 8 (-51702171059240) true = box36653_13_gram145_right := by decide +kernel

private def box36653_13_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram145_left.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_13_gram146_run0 : Option (Grid 11) := box36653_13_gram146_run0Rows.map Grid.ofRows
private theorem box36653_13_gram146_run0_eq : (box36653_13_gram145_left.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_13_gram146_run0 := by decide +kernel

private theorem box36653_13_gram146_run : box36653_13_gram145_left.bind (run row36653Orientation.signs 1 0x53a8) = box36653_13_gram146_run0 :=
  box36653_13_gram146_run0_eq

private def box36653_13_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram146_run0 0 0 0 5 (51702171059239) false).map Grid.toRows)
private def box36653_13_gram146_left : Option (Grid 11) := box36653_13_gram146_leftRows.map Grid.ofRows
private theorem box36653_13_gram146_left_eq : splitChild? row36653Orientation.signs box36653_13_gram146_run0 0 0 0 5 (51702171059239) false = box36653_13_gram146_left := by decide +kernel

private def box36653_13_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram146_run0 0 0 0 5 (51702171059239) true).map Grid.toRows)
private def box36653_13_gram146_right : Option (Grid 11) := box36653_13_gram146_rightRows.map Grid.ofRows
private theorem box36653_13_gram146_right_eq : splitChild? row36653Orientation.signs box36653_13_gram146_run0 0 0 0 5 (51702171059239) true = box36653_13_gram146_right := by decide +kernel

private def box36653_13_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram146_left.bind (run row36653Orientation.signs 8 0x8530531053a85021316021508530615250212150653065205320))).map Grid.toRows)
private def box36653_13_gram147_run0 : Option (Grid 11) := box36653_13_gram147_run0Rows.map Grid.ofRows
private theorem box36653_13_gram147_run0_eq : (box36653_13_gram146_left.bind (run row36653Orientation.signs 8 0x8530531053a85021316021508530615250212150653065205320)) = box36653_13_gram147_run0 := by decide +kernel

private def box36653_13_gram147_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram147_run0.bind (run row36653Orientation.signs 5 0x8530531053a850213160))).map Grid.toRows)
private def box36653_13_gram147_run8 : Option (Grid 11) := box36653_13_gram147_run8Rows.map Grid.ofRows
private theorem box36653_13_gram147_run8_eq : (box36653_13_gram147_run0.bind (run row36653Orientation.signs 5 0x8530531053a850213160)) = box36653_13_gram147_run8 := by decide +kernel

private theorem box36653_13_gram147_run : box36653_13_gram146_left.bind (run row36653Orientation.signs 13 0x8530531053a85021316021508530615250212150653065205320) = box36653_13_gram147_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x8530531053a85021316021508530615250212150653065205320 box36653_13_gram147_run0_eq (box36653_13_gram147_run8_eq)

def box36653_13_gram147 : Tree 11 := .close 13 0x8530531053a85021316021508530615250212150653065205320
private theorem box36653_13_gram147_checked : box36653_13_gram147.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram146_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram147_run (by decide +kernel)

private def box36653_13_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram146_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_13_gram148_run0 : Option (Grid 11) := box36653_13_gram148_run0Rows.map Grid.ofRows
private theorem box36653_13_gram148_run0_eq : (box36653_13_gram146_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_13_gram148_run0 := by decide +kernel

private theorem box36653_13_gram148_run : box36653_13_gram146_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_13_gram148_run0 :=
  box36653_13_gram148_run0_eq

private def box36653_13_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram148_run0 0 0 0 8 (175480232555112) false).map Grid.toRows)
private def box36653_13_gram148_left : Option (Grid 11) := box36653_13_gram148_leftRows.map Grid.ofRows
private theorem box36653_13_gram148_left_eq : splitChild? row36653Orientation.signs box36653_13_gram148_run0 0 0 0 8 (175480232555112) false = box36653_13_gram148_left := by decide +kernel

private def box36653_13_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram148_run0 0 0 0 8 (175480232555112) true).map Grid.toRows)
private def box36653_13_gram148_right : Option (Grid 11) := box36653_13_gram148_rightRows.map Grid.ofRows
private theorem box36653_13_gram148_right_eq : splitChild? row36653Orientation.signs box36653_13_gram148_run0 0 0 0 8 (175480232555112) true = box36653_13_gram148_right := by decide +kernel

private def box36653_13_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram148_left.bind (run row36653Orientation.signs 2 0x53103180))).map Grid.toRows)
private def box36653_13_gram149_run0 : Option (Grid 11) := box36653_13_gram149_run0Rows.map Grid.ofRows
private theorem box36653_13_gram149_run0_eq : (box36653_13_gram148_left.bind (run row36653Orientation.signs 2 0x53103180)) = box36653_13_gram149_run0 := by decide +kernel

private theorem box36653_13_gram149_run : box36653_13_gram148_left.bind (run row36653Orientation.signs 2 0x53103180) = box36653_13_gram149_run0 :=
  box36653_13_gram149_run0_eq

private def box36653_13_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram149_run0 0 0 0 5 (76457783358413) false).map Grid.toRows)
private def box36653_13_gram149_left : Option (Grid 11) := box36653_13_gram149_leftRows.map Grid.ofRows
private theorem box36653_13_gram149_left_eq : splitChild? row36653Orientation.signs box36653_13_gram149_run0 0 0 0 5 (76457783358413) false = box36653_13_gram149_left := by decide +kernel

private def box36653_13_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram149_run0 0 0 0 5 (76457783358413) true).map Grid.toRows)
private def box36653_13_gram149_right : Option (Grid 11) := box36653_13_gram149_rightRows.map Grid.ofRows
private theorem box36653_13_gram149_right_eq : splitChild? row36653Orientation.signs box36653_13_gram149_run0 0 0 0 5 (76457783358413) true = box36653_13_gram149_right := by decide +kernel

private def box36653_13_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram149_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380))).map Grid.toRows)
private def box36653_13_gram150_run0 : Option (Grid 11) := box36653_13_gram150_run0Rows.map Grid.ofRows
private theorem box36653_13_gram150_run0_eq : (box36653_13_gram149_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380)) = box36653_13_gram150_run0 := by decide +kernel

private theorem box36653_13_gram150_run : box36653_13_gram149_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380) = box36653_13_gram150_run0 :=
  box36653_13_gram150_run0_eq

def box36653_13_gram150 : Tree 11 := .close 4 0x853053a8a3855380
private theorem box36653_13_gram150_checked : box36653_13_gram150.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram149_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram150_run (by decide +kernel)

private def box36653_13_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram149_right.bind (run row36653Orientation.signs 4 0x8210815282102150))).map Grid.toRows)
private def box36653_13_gram151_run0 : Option (Grid 11) := box36653_13_gram151_run0Rows.map Grid.ofRows
private theorem box36653_13_gram151_run0_eq : (box36653_13_gram149_right.bind (run row36653Orientation.signs 4 0x8210815282102150)) = box36653_13_gram151_run0 := by decide +kernel

private theorem box36653_13_gram151_run : box36653_13_gram149_right.bind (run row36653Orientation.signs 4 0x8210815282102150) = box36653_13_gram151_run0 :=
  box36653_13_gram151_run0_eq

private def box36653_13_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram151_run0 0 0 5 8 (-76457783358415) false).map Grid.toRows)
private def box36653_13_gram151_left : Option (Grid 11) := box36653_13_gram151_leftRows.map Grid.ofRows
private theorem box36653_13_gram151_left_eq : splitChild? row36653Orientation.signs box36653_13_gram151_run0 0 0 5 8 (-76457783358415) false = box36653_13_gram151_left := by decide +kernel

private def box36653_13_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram151_run0 0 0 5 8 (-76457783358415) true).map Grid.toRows)
private def box36653_13_gram151_right : Option (Grid 11) := box36653_13_gram151_rightRows.map Grid.ofRows
private theorem box36653_13_gram151_right_eq : splitChild? row36653Orientation.signs box36653_13_gram151_run0 0 0 5 8 (-76457783358415) true = box36653_13_gram151_right := by decide +kernel

private def box36653_13_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram151_left.bind (run row36653Orientation.signs 8 0x853053a8a321538021503285508353a8a285a185538031808150))).map Grid.toRows)
private def box36653_13_gram152_run0 : Option (Grid 11) := box36653_13_gram152_run0Rows.map Grid.ofRows
private theorem box36653_13_gram152_run0_eq : (box36653_13_gram151_left.bind (run row36653Orientation.signs 8 0x853053a8a321538021503285508353a8a285a185538031808150)) = box36653_13_gram152_run0 := by decide +kernel

private def box36653_13_gram152_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram152_run0.bind (run row36653Orientation.signs 5 0x853053a8a32153802150))).map Grid.toRows)
private def box36653_13_gram152_run8 : Option (Grid 11) := box36653_13_gram152_run8Rows.map Grid.ofRows
private theorem box36653_13_gram152_run8_eq : (box36653_13_gram152_run0.bind (run row36653Orientation.signs 5 0x853053a8a32153802150)) = box36653_13_gram152_run8 := by decide +kernel

private theorem box36653_13_gram152_run : box36653_13_gram151_left.bind (run row36653Orientation.signs 13 0x853053a8a321538021503285508353a8a285a185538031808150) = box36653_13_gram152_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x853053a8a321538021503285508353a8a285a185538031808150 box36653_13_gram152_run0_eq (box36653_13_gram152_run8_eq)

def box36653_13_gram152 : Tree 11 := .close 13 0x853053a8a321538021503285508353a8a285a185538031808150
private theorem box36653_13_gram152_checked : box36653_13_gram152.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram151_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram152_run (by decide +kernel)

private def box36653_13_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram151_right.bind (run row36653Orientation.signs 3 0x53a8a3855380))).map Grid.toRows)
private def box36653_13_gram153_run0 : Option (Grid 11) := box36653_13_gram153_run0Rows.map Grid.ofRows
private theorem box36653_13_gram153_run0_eq : (box36653_13_gram151_right.bind (run row36653Orientation.signs 3 0x53a8a3855380)) = box36653_13_gram153_run0 := by decide +kernel

private theorem box36653_13_gram153_run : box36653_13_gram151_right.bind (run row36653Orientation.signs 3 0x53a8a3855380) = box36653_13_gram153_run0 :=
  box36653_13_gram153_run0_eq

def box36653_13_gram153 : Tree 11 := .close 3 0x53a8a3855380
private theorem box36653_13_gram153_checked : box36653_13_gram153.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram151_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram153_run (by decide +kernel)

def box36653_13_gram151 : Tree 11 := .split 4 0x8210815282102150 5 8 (-76457783358415) box36653_13_gram152 box36653_13_gram153
private theorem box36653_13_gram151_checked : box36653_13_gram151.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram149_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram151_run box36653_13_gram151_left_eq box36653_13_gram151_right_eq box36653_13_gram152_checked box36653_13_gram153_checked

def box36653_13_gram149 : Tree 11 := .split 2 0x53103180 0 5 (76457783358413) box36653_13_gram150 box36653_13_gram151
private theorem box36653_13_gram149_checked : box36653_13_gram149.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram148_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram149_run box36653_13_gram149_left_eq box36653_13_gram149_right_eq box36653_13_gram150_checked box36653_13_gram151_checked

private def box36653_13_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram148_right.bind (run row36653Orientation.signs 8 0x4380421053a8a3844083615243805360a2854083438053108210608340836582318081308210))).map Grid.toRows)
private def box36653_13_gram154_run0 : Option (Grid 11) := box36653_13_gram154_run0Rows.map Grid.ofRows
private theorem box36653_13_gram154_run0_eq : (box36653_13_gram148_right.bind (run row36653Orientation.signs 8 0x4380421053a8a3844083615243805360a2854083438053108210608340836582318081308210)) = box36653_13_gram154_run0 := by decide +kernel

private def box36653_13_gram154_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram154_run0.bind (run row36653Orientation.signs 8 0x4380421053a8a3844083615243805360a28540834380))).map Grid.toRows)
private def box36653_13_gram154_run8 : Option (Grid 11) := box36653_13_gram154_run8Rows.map Grid.ofRows
private theorem box36653_13_gram154_run8_eq : (box36653_13_gram154_run0.bind (run row36653Orientation.signs 8 0x4380421053a8a3844083615243805360a28540834380)) = box36653_13_gram154_run8 := by decide +kernel

private def box36653_13_gram154_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram154_run8.bind (run row36653Orientation.signs 3 0x4380421053a8))).map Grid.toRows)
private def box36653_13_gram154_run16 : Option (Grid 11) := box36653_13_gram154_run16Rows.map Grid.ofRows
private theorem box36653_13_gram154_run16_eq : (box36653_13_gram154_run8.bind (run row36653Orientation.signs 3 0x4380421053a8)) = box36653_13_gram154_run16 := by decide +kernel

private theorem box36653_13_gram154_run : box36653_13_gram148_right.bind (run row36653Orientation.signs 19 0x4380421053a8a3844083615243805360a2854083438053108210608340836582318081308210) = box36653_13_gram154_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x4380421053a8a3844083615243805360a2854083438053108210608340836582318081308210 box36653_13_gram154_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x4380421053a8a3844083615243805360a28540834380 box36653_13_gram154_run8_eq (box36653_13_gram154_run16_eq))

private def box36653_13_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram154_run16 0 0 0 5 (76457783358413) false).map Grid.toRows)
private def box36653_13_gram154_left : Option (Grid 11) := box36653_13_gram154_leftRows.map Grid.ofRows
private theorem box36653_13_gram154_left_eq : splitChild? row36653Orientation.signs box36653_13_gram154_run16 0 0 0 5 (76457783358413) false = box36653_13_gram154_left := by decide +kernel

private def box36653_13_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram154_run16 0 0 0 5 (76457783358413) true).map Grid.toRows)
private def box36653_13_gram154_right : Option (Grid 11) := box36653_13_gram154_rightRows.map Grid.ofRows
private theorem box36653_13_gram154_right_eq : splitChild? row36653Orientation.signs box36653_13_gram154_run16 0 0 0 5 (76457783358413) true = box36653_13_gram154_right := by decide +kernel

private def box36653_13_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram154_left.bind (run row36653Orientation.signs 8 0x853053a8a3424231536031606150215085306530))).map Grid.toRows)
private def box36653_13_gram155_run0 : Option (Grid 11) := box36653_13_gram155_run0Rows.map Grid.ofRows
private theorem box36653_13_gram155_run0_eq : (box36653_13_gram154_left.bind (run row36653Orientation.signs 8 0x853053a8a3424231536031606150215085306530)) = box36653_13_gram155_run0 := by decide +kernel

private def box36653_13_gram155_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram155_run0.bind (run row36653Orientation.signs 2 0x853053a8))).map Grid.toRows)
private def box36653_13_gram155_run8 : Option (Grid 11) := box36653_13_gram155_run8Rows.map Grid.ofRows
private theorem box36653_13_gram155_run8_eq : (box36653_13_gram155_run0.bind (run row36653Orientation.signs 2 0x853053a8)) = box36653_13_gram155_run8 := by decide +kernel

private theorem box36653_13_gram155_run : box36653_13_gram154_left.bind (run row36653Orientation.signs 10 0x853053a8a3424231536031606150215085306530) = box36653_13_gram155_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x853053a8a3424231536031606150215085306530 box36653_13_gram155_run0_eq (box36653_13_gram155_run8_eq)

def box36653_13_gram155 : Tree 11 := .close 10 0x853053a8a3424231536031606150215085306530
private theorem box36653_13_gram155_checked : box36653_13_gram155.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram154_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram155_run (by decide +kernel)

private def box36653_13_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram154_right.bind (run row36653Orientation.signs 8 0x6350653053a8a35454313150312053a8a3424286a2853285821042102150))).map Grid.toRows)
private def box36653_13_gram156_run0 : Option (Grid 11) := box36653_13_gram156_run0Rows.map Grid.ofRows
private theorem box36653_13_gram156_run0_eq : (box36653_13_gram154_right.bind (run row36653Orientation.signs 8 0x6350653053a8a35454313150312053a8a3424286a2853285821042102150)) = box36653_13_gram156_run0 := by decide +kernel

private def box36653_13_gram156_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram156_run0.bind (run row36653Orientation.signs 7 0x6350653053a8a354543131503120))).map Grid.toRows)
private def box36653_13_gram156_run8 : Option (Grid 11) := box36653_13_gram156_run8Rows.map Grid.ofRows
private theorem box36653_13_gram156_run8_eq : (box36653_13_gram156_run0.bind (run row36653Orientation.signs 7 0x6350653053a8a354543131503120)) = box36653_13_gram156_run8 := by decide +kernel

private theorem box36653_13_gram156_run : box36653_13_gram154_right.bind (run row36653Orientation.signs 15 0x6350653053a8a35454313150312053a8a3424286a2853285821042102150) = box36653_13_gram156_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x6350653053a8a35454313150312053a8a3424286a2853285821042102150 box36653_13_gram156_run0_eq (box36653_13_gram156_run8_eq)

def box36653_13_gram156 : Tree 11 := .close 15 0x6350653053a8a35454313150312053a8a3424286a2853285821042102150
private theorem box36653_13_gram156_checked : box36653_13_gram156.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram154_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram156_run (by decide +kernel)

def box36653_13_gram154 : Tree 11 := .split 19 0x4380421053a8a3844083615243805360a2854083438053108210608340836582318081308210 0 5 (76457783358413) box36653_13_gram155 box36653_13_gram156
private theorem box36653_13_gram154_checked : box36653_13_gram154.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram148_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram154_run box36653_13_gram154_left_eq box36653_13_gram154_right_eq box36653_13_gram155_checked box36653_13_gram156_checked

def box36653_13_gram148 : Tree 11 := .split 1 0x2150 0 8 (175480232555112) box36653_13_gram149 box36653_13_gram154
private theorem box36653_13_gram148_checked : box36653_13_gram148.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram146_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram148_run box36653_13_gram148_left_eq box36653_13_gram148_right_eq box36653_13_gram149_checked box36653_13_gram154_checked

def box36653_13_gram146 : Tree 11 := .split 1 0x53a8 0 5 (51702171059239) box36653_13_gram147 box36653_13_gram148
private theorem box36653_13_gram146_checked : box36653_13_gram146.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram145_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram146_run box36653_13_gram146_left_eq box36653_13_gram146_right_eq box36653_13_gram147_checked box36653_13_gram148_checked

private def box36653_13_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram145_right.bind (run row36653Orientation.signs 3 0x508353a8a285))).map Grid.toRows)
private def box36653_13_gram157_run0 : Option (Grid 11) := box36653_13_gram157_run0Rows.map Grid.ofRows
private theorem box36653_13_gram157_run0_eq : (box36653_13_gram145_right.bind (run row36653Orientation.signs 3 0x508353a8a285)) = box36653_13_gram157_run0 := by decide +kernel

private theorem box36653_13_gram157_run : box36653_13_gram145_right.bind (run row36653Orientation.signs 3 0x508353a8a285) = box36653_13_gram157_run0 :=
  box36653_13_gram157_run0_eq

private def box36653_13_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram157_run0 0 0 0 5 (56059448446730) false).map Grid.toRows)
private def box36653_13_gram157_left : Option (Grid 11) := box36653_13_gram157_leftRows.map Grid.ofRows
private theorem box36653_13_gram157_left_eq : splitChild? row36653Orientation.signs box36653_13_gram157_run0 0 0 0 5 (56059448446730) false = box36653_13_gram157_left := by decide +kernel

private def box36653_13_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram157_run0 0 0 0 5 (56059448446730) true).map Grid.toRows)
private def box36653_13_gram157_right : Option (Grid 11) := box36653_13_gram157_rightRows.map Grid.ofRows
private theorem box36653_13_gram157_right_eq : splitChild? row36653Orientation.signs box36653_13_gram157_run0 0 0 0 5 (56059448446730) true = box36653_13_gram157_right := by decide +kernel

private def box36653_13_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram157_left.bind (run row36653Orientation.signs 4 0x1086805353805320))).map Grid.toRows)
private def box36653_13_gram158_run0 : Option (Grid 11) := box36653_13_gram158_run0Rows.map Grid.ofRows
private theorem box36653_13_gram158_run0_eq : (box36653_13_gram157_left.bind (run row36653Orientation.signs 4 0x1086805353805320)) = box36653_13_gram158_run0 := by decide +kernel

private theorem box36653_13_gram158_run : box36653_13_gram157_left.bind (run row36653Orientation.signs 4 0x1086805353805320) = box36653_13_gram158_run0 :=
  box36653_13_gram158_run0_eq

def box36653_13_gram158 : Tree 11 := .close 4 0x1086805353805320
private theorem box36653_13_gram158_checked : box36653_13_gram158.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram157_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram158_run (by decide +kernel)

private def box36653_13_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram157_right.bind (run row36653Orientation.signs 3 0x815282102150))).map Grid.toRows)
private def box36653_13_gram159_run0 : Option (Grid 11) := box36653_13_gram159_run0Rows.map Grid.ofRows
private theorem box36653_13_gram159_run0_eq : (box36653_13_gram157_right.bind (run row36653Orientation.signs 3 0x815282102150)) = box36653_13_gram159_run0 := by decide +kernel

private theorem box36653_13_gram159_run : box36653_13_gram157_right.bind (run row36653Orientation.signs 3 0x815282102150) = box36653_13_gram159_run0 :=
  box36653_13_gram159_run0_eq

private def box36653_13_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram159_run0 0 0 0 8 (175480232555112) false).map Grid.toRows)
private def box36653_13_gram159_left : Option (Grid 11) := box36653_13_gram159_leftRows.map Grid.ofRows
private theorem box36653_13_gram159_left_eq : splitChild? row36653Orientation.signs box36653_13_gram159_run0 0 0 0 8 (175480232555112) false = box36653_13_gram159_left := by decide +kernel

private def box36653_13_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram159_run0 0 0 0 8 (175480232555112) true).map Grid.toRows)
private def box36653_13_gram159_right : Option (Grid 11) := box36653_13_gram159_rightRows.map Grid.ofRows
private theorem box36653_13_gram159_right_eq : splitChild? row36653Orientation.signs box36653_13_gram159_run0 0 0 0 8 (175480232555112) true = box36653_13_gram159_right := by decide +kernel

private def box36653_13_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram159_left.bind (run row36653Orientation.signs 8 0xa45154a0a450a1405410a0544083a043405154a04380a340a084a0834083405154a04380a340a08354a1405154a0a3404083a052405154a04380a2854083405154a08210a185a08340515480438081502150a385508340838152a0524051548053804380821050834083815253808210))).map Grid.toRows)
private def box36653_13_gram160_run0 : Option (Grid 11) := box36653_13_gram160_run0Rows.map Grid.ofRows
private theorem box36653_13_gram160_run0_eq : (box36653_13_gram159_left.bind (run row36653Orientation.signs 8 0xa45154a0a450a1405410a0544083a043405154a04380a340a084a0834083405154a04380a340a08354a1405154a0a3404083a052405154a04380a2854083405154a08210a185a08340515480438081502150a385508340838152a0524051548053804380821050834083815253808210)) = box36653_13_gram160_run0 := by decide +kernel

private def box36653_13_gram160_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram160_run0.bind (run row36653Orientation.signs 8 0xa45154a0a450a1405410a0544083a043405154a04380a340a084a0834083405154a04380a340a08354a1405154a0a3404083a052405154a04380a2854083405154a08210a185a08340515480438081502150a385508340838152a05240515480))).map Grid.toRows)
private def box36653_13_gram160_run8 : Option (Grid 11) := box36653_13_gram160_run8Rows.map Grid.ofRows
private theorem box36653_13_gram160_run8_eq : (box36653_13_gram160_run0.bind (run row36653Orientation.signs 8 0xa45154a0a450a1405410a0544083a043405154a04380a340a084a0834083405154a04380a340a08354a1405154a0a3404083a052405154a04380a2854083405154a08210a185a08340515480438081502150a385508340838152a05240515480)) = box36653_13_gram160_run8 := by decide +kernel

private def box36653_13_gram160_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram160_run8.bind (run row36653Orientation.signs 8 0xa45154a0a450a1405410a0544083a043405154a04380a340a084a0834083405154a04380a340a08354a1405154a0a3404083a052405154a04380a2854083405154a08210a185a0834051548043808150))).map Grid.toRows)
private def box36653_13_gram160_run16 : Option (Grid 11) := box36653_13_gram160_run16Rows.map Grid.ofRows
private theorem box36653_13_gram160_run16_eq : (box36653_13_gram160_run8.bind (run row36653Orientation.signs 8 0xa45154a0a450a1405410a0544083a043405154a04380a340a084a0834083405154a04380a340a08354a1405154a0a3404083a052405154a04380a2854083405154a08210a185a0834051548043808150)) = box36653_13_gram160_run16 := by decide +kernel

private def box36653_13_gram160_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram160_run16.bind (run row36653Orientation.signs 8 0xa45154a0a450a1405410a0544083a043405154a04380a340a084a0834083405154a04380a340a08354a1405154a0a3404083a052405154a04380a28540834051))).map Grid.toRows)
private def box36653_13_gram160_run24 : Option (Grid 11) := box36653_13_gram160_run24Rows.map Grid.ofRows
private theorem box36653_13_gram160_run24_eq : (box36653_13_gram160_run16.bind (run row36653Orientation.signs 8 0xa45154a0a450a1405410a0544083a043405154a04380a340a084a0834083405154a04380a340a08354a1405154a0a3404083a052405154a04380a28540834051)) = box36653_13_gram160_run24 := by decide +kernel

private def box36653_13_gram160_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram160_run24.bind (run row36653Orientation.signs 8 0xa45154a0a450a1405410a0544083a043405154a04380a340a084a0834083405154a04380a340a08354a1405154a0a340))).map Grid.toRows)
private def box36653_13_gram160_run32 : Option (Grid 11) := box36653_13_gram160_run32Rows.map Grid.ofRows
private theorem box36653_13_gram160_run32_eq : (box36653_13_gram160_run24.bind (run row36653Orientation.signs 8 0xa45154a0a450a1405410a0544083a043405154a04380a340a084a0834083405154a04380a340a08354a1405154a0a340)) = box36653_13_gram160_run32 := by decide +kernel

private def box36653_13_gram160_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram160_run32.bind (run row36653Orientation.signs 8 0xa45154a0a450a1405410a0544083a043405154a04380a340a084a08340834051))).map Grid.toRows)
private def box36653_13_gram160_run40 : Option (Grid 11) := box36653_13_gram160_run40Rows.map Grid.ofRows
private theorem box36653_13_gram160_run40_eq : (box36653_13_gram160_run32.bind (run row36653Orientation.signs 8 0xa45154a0a450a1405410a0544083a043405154a04380a340a084a08340834051)) = box36653_13_gram160_run40 := by decide +kernel

private def box36653_13_gram160_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram160_run40.bind (run row36653Orientation.signs 8 0xa45154a0a450a1405410a0544083a043))).map Grid.toRows)
private def box36653_13_gram160_run48 : Option (Grid 11) := box36653_13_gram160_run48Rows.map Grid.ofRows
private theorem box36653_13_gram160_run48_eq : (box36653_13_gram160_run40.bind (run row36653Orientation.signs 8 0xa45154a0a450a1405410a0544083a043)) = box36653_13_gram160_run48 := by decide +kernel

private theorem box36653_13_gram160_run : box36653_13_gram159_left.bind (run row36653Orientation.signs 56 0xa45154a0a450a1405410a0544083a043405154a04380a340a084a0834083405154a04380a340a08354a1405154a0a3404083a052405154a04380a2854083405154a08210a185a08340515480438081502150a385508340838152a0524051548053804380821050834083815253808210) = box36653_13_gram160_run48 :=
  run_from_eq row36653Orientation.signs 8 48 0xa45154a0a450a1405410a0544083a043405154a04380a340a084a0834083405154a04380a340a08354a1405154a0a3404083a052405154a04380a2854083405154a08210a185a08340515480438081502150a385508340838152a0524051548053804380821050834083815253808210 box36653_13_gram160_run0_eq (run_from_eq row36653Orientation.signs 8 40 0xa45154a0a450a1405410a0544083a043405154a04380a340a084a0834083405154a04380a340a08354a1405154a0a3404083a052405154a04380a2854083405154a08210a185a08340515480438081502150a385508340838152a05240515480 box36653_13_gram160_run8_eq (run_from_eq row36653Orientation.signs 8 32 0xa45154a0a450a1405410a0544083a043405154a04380a340a084a0834083405154a04380a340a08354a1405154a0a3404083a052405154a04380a2854083405154a08210a185a0834051548043808150 box36653_13_gram160_run16_eq (run_from_eq row36653Orientation.signs 8 24 0xa45154a0a450a1405410a0544083a043405154a04380a340a084a0834083405154a04380a340a08354a1405154a0a3404083a052405154a04380a28540834051 box36653_13_gram160_run24_eq (run_from_eq row36653Orientation.signs 8 16 0xa45154a0a450a1405410a0544083a043405154a04380a340a084a0834083405154a04380a340a08354a1405154a0a340 box36653_13_gram160_run32_eq (run_from_eq row36653Orientation.signs 8 8 0xa45154a0a450a1405410a0544083a043405154a04380a340a084a08340834051 box36653_13_gram160_run40_eq (box36653_13_gram160_run48_eq))))))

def box36653_13_gram160 : Tree 11 := .close 56 0xa45154a0a450a1405410a0544083a043405154a04380a340a084a0834083405154a04380a340a08354a1405154a0a3404083a052405154a04380a2854083405154a08210a185a08340515480438081502150a385508340838152a0524051548053804380821050834083815253808210
private theorem box36653_13_gram160_checked : box36653_13_gram160.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram159_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram160_run (by decide +kernel)

private def box36653_13_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram159_right.bind (run row36653Orientation.signs 8 0x43804083438040834380a0834083438054a1a385a1858150408381528210815253808210))).map Grid.toRows)
private def box36653_13_gram161_run0 : Option (Grid 11) := box36653_13_gram161_run0Rows.map Grid.ofRows
private theorem box36653_13_gram161_run0_eq : (box36653_13_gram159_right.bind (run row36653Orientation.signs 8 0x43804083438040834380a0834083438054a1a385a1858150408381528210815253808210)) = box36653_13_gram161_run0 := by decide +kernel

private def box36653_13_gram161_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram161_run0.bind (run row36653Orientation.signs 8 0x43804083438040834380a0834083438054a1a385))).map Grid.toRows)
private def box36653_13_gram161_run8 : Option (Grid 11) := box36653_13_gram161_run8Rows.map Grid.ofRows
private theorem box36653_13_gram161_run8_eq : (box36653_13_gram161_run0.bind (run row36653Orientation.signs 8 0x43804083438040834380a0834083438054a1a385)) = box36653_13_gram161_run8 := by decide +kernel

private def box36653_13_gram161_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram161_run8.bind (run row36653Orientation.signs 2 0x43804083))).map Grid.toRows)
private def box36653_13_gram161_run16 : Option (Grid 11) := box36653_13_gram161_run16Rows.map Grid.ofRows
private theorem box36653_13_gram161_run16_eq : (box36653_13_gram161_run8.bind (run row36653Orientation.signs 2 0x43804083)) = box36653_13_gram161_run16 := by decide +kernel

private theorem box36653_13_gram161_run : box36653_13_gram159_right.bind (run row36653Orientation.signs 18 0x43804083438040834380a0834083438054a1a385a1858150408381528210815253808210) = box36653_13_gram161_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x43804083438040834380a0834083438054a1a385a1858150408381528210815253808210 box36653_13_gram161_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x43804083438040834380a0834083438054a1a385 box36653_13_gram161_run8_eq (box36653_13_gram161_run16_eq))

private def box36653_13_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram161_run16 0 0 5 8 (-26946558760065) false).map Grid.toRows)
private def box36653_13_gram161_left : Option (Grid 11) := box36653_13_gram161_leftRows.map Grid.ofRows
private theorem box36653_13_gram161_left_eq : splitChild? row36653Orientation.signs box36653_13_gram161_run16 0 0 5 8 (-26946558760065) false = box36653_13_gram161_left := by decide +kernel

private def box36653_13_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram161_run16 0 0 5 8 (-26946558760065) true).map Grid.toRows)
private def box36653_13_gram161_right : Option (Grid 11) := box36653_13_gram161_rightRows.map Grid.ofRows
private theorem box36653_13_gram161_right_eq : splitChild? row36653Orientation.signs box36653_13_gram161_run16 0 0 5 8 (-26946558760065) true = box36653_13_gram161_right := by decide +kernel

private def box36653_13_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram161_left.bind (run row36653Orientation.signs 2 0x853053a8))).map Grid.toRows)
private def box36653_13_gram162_run0 : Option (Grid 11) := box36653_13_gram162_run0Rows.map Grid.ofRows
private theorem box36653_13_gram162_run0_eq : (box36653_13_gram161_left.bind (run row36653Orientation.signs 2 0x853053a8)) = box36653_13_gram162_run0 := by decide +kernel

private theorem box36653_13_gram162_run : box36653_13_gram161_left.bind (run row36653Orientation.signs 2 0x853053a8) = box36653_13_gram162_run0 :=
  box36653_13_gram162_run0_eq

def box36653_13_gram162 : Tree 11 := .close 2 0x853053a8
private theorem box36653_13_gram162_checked : box36653_13_gram162.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram161_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram162_run (by decide +kernel)

private def box36653_13_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram161_right.bind (run row36653Orientation.signs 8 0x504154a0508340838053a043a052405154a853a8a3854385a285508354805380))).map Grid.toRows)
private def box36653_13_gram163_run0 : Option (Grid 11) := box36653_13_gram163_run0Rows.map Grid.ofRows
private theorem box36653_13_gram163_run0_eq : (box36653_13_gram161_right.bind (run row36653Orientation.signs 8 0x504154a0508340838053a043a052405154a853a8a3854385a285508354805380)) = box36653_13_gram163_run0 := by decide +kernel

private def box36653_13_gram163_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram163_run0.bind (run row36653Orientation.signs 8 0x504154a0508340838053a043a0524051))).map Grid.toRows)
private def box36653_13_gram163_run8 : Option (Grid 11) := box36653_13_gram163_run8Rows.map Grid.ofRows
private theorem box36653_13_gram163_run8_eq : (box36653_13_gram163_run0.bind (run row36653Orientation.signs 8 0x504154a0508340838053a043a0524051)) = box36653_13_gram163_run8 := by decide +kernel

private theorem box36653_13_gram163_run : box36653_13_gram161_right.bind (run row36653Orientation.signs 16 0x504154a0508340838053a043a052405154a853a8a3854385a285508354805380) = box36653_13_gram163_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x504154a0508340838053a043a052405154a853a8a3854385a285508354805380 box36653_13_gram163_run0_eq (box36653_13_gram163_run8_eq)

def box36653_13_gram163 : Tree 11 := .close 16 0x504154a0508340838053a043a052405154a853a8a3854385a285508354805380
private theorem box36653_13_gram163_checked : box36653_13_gram163.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram161_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram163_run (by decide +kernel)

def box36653_13_gram161 : Tree 11 := .split 18 0x43804083438040834380a0834083438054a1a385a1858150408381528210815253808210 5 8 (-26946558760065) box36653_13_gram162 box36653_13_gram163
private theorem box36653_13_gram161_checked : box36653_13_gram161.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram159_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram161_run box36653_13_gram161_left_eq box36653_13_gram161_right_eq box36653_13_gram162_checked box36653_13_gram163_checked

def box36653_13_gram159 : Tree 11 := .split 3 0x815282102150 0 8 (175480232555112) box36653_13_gram160 box36653_13_gram161
private theorem box36653_13_gram159_checked : box36653_13_gram159.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram157_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram159_run box36653_13_gram159_left_eq box36653_13_gram159_right_eq box36653_13_gram160_checked box36653_13_gram161_checked

def box36653_13_gram157 : Tree 11 := .split 3 0x508353a8a285 0 5 (56059448446730) box36653_13_gram158 box36653_13_gram159
private theorem box36653_13_gram157_checked : box36653_13_gram157.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram145_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram157_run box36653_13_gram157_left_eq box36653_13_gram157_right_eq box36653_13_gram158_checked box36653_13_gram159_checked

def box36653_13_gram145 : Tree 11 := .split 3 0x326060838130 5 8 (-51702171059240) box36653_13_gram146 box36653_13_gram157
private theorem box36653_13_gram145_checked : box36653_13_gram145.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram127_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram145_run box36653_13_gram145_left_eq box36653_13_gram145_right_eq box36653_13_gram146_checked box36653_13_gram157_checked

def box36653_13_gram127 : Tree 11 := .split 0 0x0 0 8 (150724620255937) box36653_13_gram128 box36653_13_gram145
theorem box36653_13_gram127_checked : box36653_13_gram127.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram67_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram127_run box36653_13_gram127_left_eq box36653_13_gram127_right_eq box36653_13_gram128_checked box36653_13_gram145_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
