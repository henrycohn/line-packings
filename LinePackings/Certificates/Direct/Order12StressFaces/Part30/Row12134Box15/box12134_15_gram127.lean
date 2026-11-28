module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box15.Bounds

/-! # Gram checks for row 12134 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12134_15_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram126_left.bind (run row12134Orientation.signs 2 0x43a7a173))).map Grid.toRows)
private def box12134_15_gram127_run0 : Option (Grid 12) := box12134_15_gram127_run0Rows.map Grid.ofRows
private theorem box12134_15_gram127_run0_eq : (box12134_15_gram126_left.bind (run row12134Orientation.signs 2 0x43a7a173)) = box12134_15_gram127_run0 := by decide +kernel

private theorem box12134_15_gram127_run : box12134_15_gram126_left.bind (run row12134Orientation.signs 2 0x43a7a173) = box12134_15_gram127_run0 :=
  box12134_15_gram127_run0_eq

private def box12134_15_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram127_run0 0 0 9 10 (119787614801520) false).map Grid.toRows)
private def box12134_15_gram127_left : Option (Grid 12) := box12134_15_gram127_leftRows.map Grid.ofRows
private theorem box12134_15_gram127_left_eq : splitChild? row12134Orientation.signs box12134_15_gram127_run0 0 0 9 10 (119787614801520) false = box12134_15_gram127_left := by decide +kernel

private def box12134_15_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram127_run0 0 0 9 10 (119787614801520) true).map Grid.toRows)
private def box12134_15_gram127_right : Option (Grid 12) := box12134_15_gram127_rightRows.map Grid.ofRows
private theorem box12134_15_gram127_right_eq : splitChild? row12134Orientation.signs box12134_15_gram127_run0 0 0 9 10 (119787614801520) true = box12134_15_gram127_right := by decide +kernel

private theorem box12134_15_gram128_run : box12134_15_gram127_left.bind (run row12134Orientation.signs 0 0x0) = box12134_15_gram127_left :=
  run_from_zero row12134Orientation.signs 0 box12134_15_gram127_left

private def box12134_15_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram127_left 0 0 3 9 (164743236225479) false).map Grid.toRows)
private def box12134_15_gram128_left : Option (Grid 12) := box12134_15_gram128_leftRows.map Grid.ofRows
private theorem box12134_15_gram128_left_eq : splitChild? row12134Orientation.signs box12134_15_gram127_left 0 0 3 9 (164743236225479) false = box12134_15_gram128_left := by decide +kernel

private def box12134_15_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram127_left 0 0 3 9 (164743236225479) true).map Grid.toRows)
private def box12134_15_gram128_right : Option (Grid 12) := box12134_15_gram128_rightRows.map Grid.ofRows
private theorem box12134_15_gram128_right_eq : splitChild? row12134Orientation.signs box12134_15_gram127_left 0 0 3 9 (164743236225479) true = box12134_15_gram128_right := by decide +kernel

private theorem box12134_15_gram129_run : box12134_15_gram128_left.bind (run row12134Orientation.signs 0 0x0) = box12134_15_gram128_left :=
  run_from_zero row12134Orientation.signs 0 box12134_15_gram128_left

private def box12134_15_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram128_left 0 0 3 10 (-164743236225480) false).map Grid.toRows)
private def box12134_15_gram129_left : Option (Grid 12) := box12134_15_gram129_leftRows.map Grid.ofRows
private theorem box12134_15_gram129_left_eq : splitChild? row12134Orientation.signs box12134_15_gram128_left 0 0 3 10 (-164743236225480) false = box12134_15_gram129_left := by decide +kernel

private def box12134_15_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram128_left 0 0 3 10 (-164743236225480) true).map Grid.toRows)
private def box12134_15_gram129_right : Option (Grid 12) := box12134_15_gram129_rightRows.map Grid.ofRows
private theorem box12134_15_gram129_right_eq : splitChild? row12134Orientation.signs box12134_15_gram128_left 0 0 3 10 (-164743236225480) true = box12134_15_gram129_right := by decide +kernel

private def box12134_15_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram129_left.bind (run row12134Orientation.signs 22 0x947197417430408797a471947084917484939783a9439743874343a1403143a787a391a38493a873a17343a1))).map Grid.toRows)
private def box12134_15_gram130_run0 : Option (Grid 12) := box12134_15_gram130_run0Rows.map Grid.ofRows
private theorem box12134_15_gram130_run0_eq : (box12134_15_gram129_left.bind (run row12134Orientation.signs 22 0x947197417430408797a471947084917484939783a9439743874343a1403143a787a391a38493a873a17343a1)) = box12134_15_gram130_run0 := by decide +kernel

private theorem box12134_15_gram130_run : box12134_15_gram129_left.bind (run row12134Orientation.signs 22 0x947197417430408797a471947084917484939783a9439743874343a1403143a787a391a38493a873a17343a1) = box12134_15_gram130_run0 :=
  box12134_15_gram130_run0_eq

def box12134_15_gram130 : Tree 12 := .close 22 0x947197417430408797a471947084917484939783a9439743874343a1403143a787a391a38493a873a17343a1
private theorem box12134_15_gram130_checked : box12134_15_gram130.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram129_left = true :=
  Tree.checkToFrom_close_eq box12134_15_gram130_run (by decide +kernel)

private theorem box12134_15_gram131_run : box12134_15_gram129_right.bind (run row12134Orientation.signs 0 0x0) = box12134_15_gram129_right :=
  run_from_zero row12134Orientation.signs 0 box12134_15_gram129_right

private def box12134_15_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram129_right 0 0 9 10 (74831993377561) false).map Grid.toRows)
private def box12134_15_gram131_left : Option (Grid 12) := box12134_15_gram131_leftRows.map Grid.ofRows
private theorem box12134_15_gram131_left_eq : splitChild? row12134Orientation.signs box12134_15_gram129_right 0 0 9 10 (74831993377561) false = box12134_15_gram131_left := by decide +kernel

private def box12134_15_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram129_right 0 0 9 10 (74831993377561) true).map Grid.toRows)
private def box12134_15_gram131_right : Option (Grid 12) := box12134_15_gram131_rightRows.map Grid.ofRows
private theorem box12134_15_gram131_right_eq : splitChild? row12134Orientation.signs box12134_15_gram129_right 0 0 9 10 (74831993377561) true = box12134_15_gram131_right := by decide +kernel

private def box12134_15_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram131_left.bind (run row12134Orientation.signs 9 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9))).map Grid.toRows)
private def box12134_15_gram132_run0 : Option (Grid 12) := box12134_15_gram132_run0Rows.map Grid.ofRows
private theorem box12134_15_gram132_run0_eq : (box12134_15_gram131_left.bind (run row12134Orientation.signs 9 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9)) = box12134_15_gram132_run0 := by decide +kernel

private theorem box12134_15_gram132_run : box12134_15_gram131_left.bind (run row12134Orientation.signs 9 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9) = box12134_15_gram132_run0 :=
  box12134_15_gram132_run0_eq

def box12134_15_gram132 : Tree 12 := .close 9 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9
private theorem box12134_15_gram132_checked : box12134_15_gram132.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram131_left = true :=
  Tree.checkToFrom_close_eq box12134_15_gram132_run (by decide +kernel)

private theorem box12134_15_gram133_run : box12134_15_gram131_right.bind (run row12134Orientation.signs 0 0x0) = box12134_15_gram131_right :=
  run_from_zero row12134Orientation.signs 0 box12134_15_gram131_right

private def box12134_15_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram131_right 0 0 3 9 (142265425513499) false).map Grid.toRows)
private def box12134_15_gram133_left : Option (Grid 12) := box12134_15_gram133_leftRows.map Grid.ofRows
private theorem box12134_15_gram133_left_eq : splitChild? row12134Orientation.signs box12134_15_gram131_right 0 0 3 9 (142265425513499) false = box12134_15_gram133_left := by decide +kernel

private def box12134_15_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram131_right 0 0 3 9 (142265425513499) true).map Grid.toRows)
private def box12134_15_gram133_right : Option (Grid 12) := box12134_15_gram133_rightRows.map Grid.ofRows
private theorem box12134_15_gram133_right_eq : splitChild? row12134Orientation.signs box12134_15_gram131_right 0 0 3 9 (142265425513499) true = box12134_15_gram133_right := by decide +kernel

private def box12134_15_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram133_left.bind (run row12134Orientation.signs 1 0x8193))).map Grid.toRows)
private def box12134_15_gram134_run0 : Option (Grid 12) := box12134_15_gram134_run0Rows.map Grid.ofRows
private theorem box12134_15_gram134_run0_eq : (box12134_15_gram133_left.bind (run row12134Orientation.signs 1 0x8193)) = box12134_15_gram134_run0 := by decide +kernel

private theorem box12134_15_gram134_run : box12134_15_gram133_left.bind (run row12134Orientation.signs 1 0x8193) = box12134_15_gram134_run0 :=
  box12134_15_gram134_run0_eq

private def box12134_15_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram134_run0 0 0 3 10 (-142265425513501) false).map Grid.toRows)
private def box12134_15_gram134_left : Option (Grid 12) := box12134_15_gram134_leftRows.map Grid.ofRows
private theorem box12134_15_gram134_left_eq : splitChild? row12134Orientation.signs box12134_15_gram134_run0 0 0 3 10 (-142265425513501) false = box12134_15_gram134_left := by decide +kernel

private def box12134_15_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram134_run0 0 0 3 10 (-142265425513501) true).map Grid.toRows)
private def box12134_15_gram134_right : Option (Grid 12) := box12134_15_gram134_rightRows.map Grid.ofRows
private theorem box12134_15_gram134_right_eq : splitChild? row12134Orientation.signs box12134_15_gram134_run0 0 0 3 10 (-142265425513501) true = box12134_15_gram134_right := by decide +kernel

private def box12134_15_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram134_left.bind (run row12134Orientation.signs 9 0x81738741847181748493817343a787a3a893))).map Grid.toRows)
private def box12134_15_gram135_run0 : Option (Grid 12) := box12134_15_gram135_run0Rows.map Grid.ofRows
private theorem box12134_15_gram135_run0_eq : (box12134_15_gram134_left.bind (run row12134Orientation.signs 9 0x81738741847181748493817343a787a3a893)) = box12134_15_gram135_run0 := by decide +kernel

private theorem box12134_15_gram135_run : box12134_15_gram134_left.bind (run row12134Orientation.signs 9 0x81738741847181748493817343a787a3a893) = box12134_15_gram135_run0 :=
  box12134_15_gram135_run0_eq

def box12134_15_gram135 : Tree 12 := .close 9 0x81738741847181748493817343a787a3a893
private theorem box12134_15_gram135_checked : box12134_15_gram135.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram134_left = true :=
  Tree.checkToFrom_close_eq box12134_15_gram135_run (by decide +kernel)

private def box12134_15_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram134_right.bind (run row12134Orientation.signs 5 0x97839183817387a3a893))).map Grid.toRows)
private def box12134_15_gram136_run0 : Option (Grid 12) := box12134_15_gram136_run0Rows.map Grid.ofRows
private theorem box12134_15_gram136_run0_eq : (box12134_15_gram134_right.bind (run row12134Orientation.signs 5 0x97839183817387a3a893)) = box12134_15_gram136_run0 := by decide +kernel

private theorem box12134_15_gram136_run : box12134_15_gram134_right.bind (run row12134Orientation.signs 5 0x97839183817387a3a893) = box12134_15_gram136_run0 :=
  box12134_15_gram136_run0_eq

private def box12134_15_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram136_run0 0 0 9 10 (97309804089540) false).map Grid.toRows)
private def box12134_15_gram136_left : Option (Grid 12) := box12134_15_gram136_leftRows.map Grid.ofRows
private theorem box12134_15_gram136_left_eq : splitChild? row12134Orientation.signs box12134_15_gram136_run0 0 0 9 10 (97309804089540) false = box12134_15_gram136_left := by decide +kernel

private def box12134_15_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram136_run0 0 0 9 10 (97309804089540) true).map Grid.toRows)
private def box12134_15_gram136_right : Option (Grid 12) := box12134_15_gram136_rightRows.map Grid.ofRows
private theorem box12134_15_gram136_right_eq : splitChild? row12134Orientation.signs box12134_15_gram136_run0 0 0 9 10 (97309804089540) true = box12134_15_gram136_right := by decide +kernel

private def box12134_15_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram136_left.bind (run row12134Orientation.signs 8 0x8793978397a18791a1949174974197a4))).map Grid.toRows)
private def box12134_15_gram137_run0 : Option (Grid 12) := box12134_15_gram137_run0Rows.map Grid.ofRows
private theorem box12134_15_gram137_run0_eq : (box12134_15_gram136_left.bind (run row12134Orientation.signs 8 0x8793978397a18791a1949174974197a4)) = box12134_15_gram137_run0 := by decide +kernel

private theorem box12134_15_gram137_run : box12134_15_gram136_left.bind (run row12134Orientation.signs 8 0x8793978397a18791a1949174974197a4) = box12134_15_gram137_run0 :=
  box12134_15_gram137_run0_eq

def box12134_15_gram137 : Tree 12 := .close 8 0x8793978397a18791a1949174974197a4
private theorem box12134_15_gram137_checked : box12134_15_gram137.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram136_left = true :=
  Tree.checkToFrom_close_eq box12134_15_gram137_run (by decide +kernel)

private def box12134_15_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram136_right.bind (run row12134Orientation.signs 14 0x9187917481748793974197bab7948493978397bab4a943a987a3a893))).map Grid.toRows)
private def box12134_15_gram138_run0 : Option (Grid 12) := box12134_15_gram138_run0Rows.map Grid.ofRows
private theorem box12134_15_gram138_run0_eq : (box12134_15_gram136_right.bind (run row12134Orientation.signs 14 0x9187917481748793974197bab7948493978397bab4a943a987a3a893)) = box12134_15_gram138_run0 := by decide +kernel

private theorem box12134_15_gram138_run : box12134_15_gram136_right.bind (run row12134Orientation.signs 14 0x9187917481748793974197bab7948493978397bab4a943a987a3a893) = box12134_15_gram138_run0 :=
  box12134_15_gram138_run0_eq

def box12134_15_gram138 : Tree 12 := .close 14 0x9187917481748793974197bab7948493978397bab4a943a987a3a893
private theorem box12134_15_gram138_checked : box12134_15_gram138.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram136_right = true :=
  Tree.checkToFrom_close_eq box12134_15_gram138_run (by decide +kernel)

def box12134_15_gram136 : Tree 12 := .split 5 0x97839183817387a3a893 9 10 (97309804089540) box12134_15_gram137 box12134_15_gram138
private theorem box12134_15_gram136_checked : box12134_15_gram136.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram134_right = true :=
  Tree.checkToFrom_split_eq box12134_15_gram136_run box12134_15_gram136_left_eq box12134_15_gram136_right_eq box12134_15_gram137_checked box12134_15_gram138_checked

def box12134_15_gram134 : Tree 12 := .split 1 0x8193 3 10 (-142265425513501) box12134_15_gram135 box12134_15_gram136
private theorem box12134_15_gram134_checked : box12134_15_gram134.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram133_left = true :=
  Tree.checkToFrom_split_eq box12134_15_gram134_run box12134_15_gram134_left_eq box12134_15_gram134_right_eq box12134_15_gram135_checked box12134_15_gram136_checked

private def box12134_15_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram133_right.bind (run row12134Orientation.signs 5 0x817387a3a89384938193))).map Grid.toRows)
private def box12134_15_gram139_run0 : Option (Grid 12) := box12134_15_gram139_run0Rows.map Grid.ofRows
private theorem box12134_15_gram139_run0_eq : (box12134_15_gram133_right.bind (run row12134Orientation.signs 5 0x817387a3a89384938193)) = box12134_15_gram139_run0 := by decide +kernel

private theorem box12134_15_gram139_run : box12134_15_gram133_right.bind (run row12134Orientation.signs 5 0x817387a3a89384938193) = box12134_15_gram139_run0 :=
  box12134_15_gram139_run0_eq

private def box12134_15_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram139_run0 0 0 3 10 (-142265425513501) false).map Grid.toRows)
private def box12134_15_gram139_left : Option (Grid 12) := box12134_15_gram139_leftRows.map Grid.ofRows
private theorem box12134_15_gram139_left_eq : splitChild? row12134Orientation.signs box12134_15_gram139_run0 0 0 3 10 (-142265425513501) false = box12134_15_gram139_left := by decide +kernel

private def box12134_15_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram139_run0 0 0 3 10 (-142265425513501) true).map Grid.toRows)
private def box12134_15_gram139_right : Option (Grid 12) := box12134_15_gram139_rightRows.map Grid.ofRows
private theorem box12134_15_gram139_right_eq : splitChild? row12134Orientation.signs box12134_15_gram139_run0 0 0 3 10 (-142265425513501) true = box12134_15_gram139_right := by decide +kernel

private def box12134_15_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram139_left.bind (run row12134Orientation.signs 9 0x81748493718381738743847143a787a3a893))).map Grid.toRows)
private def box12134_15_gram140_run0 : Option (Grid 12) := box12134_15_gram140_run0Rows.map Grid.ofRows
private theorem box12134_15_gram140_run0_eq : (box12134_15_gram139_left.bind (run row12134Orientation.signs 9 0x81748493718381738743847143a787a3a893)) = box12134_15_gram140_run0 := by decide +kernel

private theorem box12134_15_gram140_run : box12134_15_gram139_left.bind (run row12134Orientation.signs 9 0x81748493718381738743847143a787a3a893) = box12134_15_gram140_run0 :=
  box12134_15_gram140_run0_eq

def box12134_15_gram140 : Tree 12 := .close 9 0x81748493718381738743847143a787a3a893
private theorem box12134_15_gram140_checked : box12134_15_gram140.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram139_left = true :=
  Tree.checkToFrom_close_eq box12134_15_gram140_run (by decide +kernel)

private def box12134_15_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram139_right.bind (run row12134Orientation.signs 9 0x319881949184847187419183817387a3a893))).map Grid.toRows)
private def box12134_15_gram141_run0 : Option (Grid 12) := box12134_15_gram141_run0Rows.map Grid.ofRows
private theorem box12134_15_gram141_run0_eq : (box12134_15_gram139_right.bind (run row12134Orientation.signs 9 0x319881949184847187419183817387a3a893)) = box12134_15_gram141_run0 := by decide +kernel

private theorem box12134_15_gram141_run : box12134_15_gram139_right.bind (run row12134Orientation.signs 9 0x319881949184847187419183817387a3a893) = box12134_15_gram141_run0 :=
  box12134_15_gram141_run0_eq

def box12134_15_gram141 : Tree 12 := .close 9 0x319881949184847187419183817387a3a893
private theorem box12134_15_gram141_checked : box12134_15_gram141.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram139_right = true :=
  Tree.checkToFrom_close_eq box12134_15_gram141_run (by decide +kernel)

def box12134_15_gram139 : Tree 12 := .split 5 0x817387a3a89384938193 3 10 (-142265425513501) box12134_15_gram140 box12134_15_gram141
private theorem box12134_15_gram139_checked : box12134_15_gram139.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram133_right = true :=
  Tree.checkToFrom_split_eq box12134_15_gram139_run box12134_15_gram139_left_eq box12134_15_gram139_right_eq box12134_15_gram140_checked box12134_15_gram141_checked

def box12134_15_gram133 : Tree 12 := .split 0 0x0 3 9 (142265425513499) box12134_15_gram134 box12134_15_gram139
private theorem box12134_15_gram133_checked : box12134_15_gram133.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram131_right = true :=
  Tree.checkToFrom_split_eq box12134_15_gram133_run box12134_15_gram133_left_eq box12134_15_gram133_right_eq box12134_15_gram134_checked box12134_15_gram139_checked

def box12134_15_gram131 : Tree 12 := .split 0 0x0 9 10 (74831993377561) box12134_15_gram132 box12134_15_gram133
private theorem box12134_15_gram131_checked : box12134_15_gram131.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram129_right = true :=
  Tree.checkToFrom_split_eq box12134_15_gram131_run box12134_15_gram131_left_eq box12134_15_gram131_right_eq box12134_15_gram132_checked box12134_15_gram133_checked

def box12134_15_gram129 : Tree 12 := .split 0 0x0 3 10 (-164743236225480) box12134_15_gram130 box12134_15_gram131
private theorem box12134_15_gram129_checked : box12134_15_gram129.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram128_left = true :=
  Tree.checkToFrom_split_eq box12134_15_gram129_run box12134_15_gram129_left_eq box12134_15_gram129_right_eq box12134_15_gram130_checked box12134_15_gram131_checked

private theorem box12134_15_gram142_run : box12134_15_gram128_right.bind (run row12134Orientation.signs 0 0x0) = box12134_15_gram128_right :=
  run_from_zero row12134Orientation.signs 0 box12134_15_gram128_right

private def box12134_15_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram128_right 0 0 3 10 (-164743236225480) false).map Grid.toRows)
private def box12134_15_gram142_left : Option (Grid 12) := box12134_15_gram142_leftRows.map Grid.ofRows
private theorem box12134_15_gram142_left_eq : splitChild? row12134Orientation.signs box12134_15_gram128_right 0 0 3 10 (-164743236225480) false = box12134_15_gram142_left := by decide +kernel

private def box12134_15_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram128_right 0 0 3 10 (-164743236225480) true).map Grid.toRows)
private def box12134_15_gram142_right : Option (Grid 12) := box12134_15_gram142_rightRows.map Grid.ofRows
private theorem box12134_15_gram142_right_eq : splitChild? row12134Orientation.signs box12134_15_gram128_right 0 0 3 10 (-164743236225480) true = box12134_15_gram142_right := by decide +kernel

private def box12134_15_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram142_left.bind (run row12134Orientation.signs 1 0x91a3))).map Grid.toRows)
private def box12134_15_gram143_run0 : Option (Grid 12) := box12134_15_gram143_run0Rows.map Grid.ofRows
private theorem box12134_15_gram143_run0_eq : (box12134_15_gram142_left.bind (run row12134Orientation.signs 1 0x91a3)) = box12134_15_gram143_run0 := by decide +kernel

private theorem box12134_15_gram143_run : box12134_15_gram142_left.bind (run row12134Orientation.signs 1 0x91a3) = box12134_15_gram143_run0 :=
  box12134_15_gram143_run0_eq

def box12134_15_gram143 : Tree 12 := .close 1 0x91a3
private theorem box12134_15_gram143_checked : box12134_15_gram143.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram142_left = true :=
  Tree.checkToFrom_close_eq box12134_15_gram143_run (by decide +kernel)

private def box12134_15_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram142_right.bind (run row12134Orientation.signs 2 0x817387a3))).map Grid.toRows)
private def box12134_15_gram144_run0 : Option (Grid 12) := box12134_15_gram144_run0Rows.map Grid.ofRows
private theorem box12134_15_gram144_run0_eq : (box12134_15_gram142_right.bind (run row12134Orientation.signs 2 0x817387a3)) = box12134_15_gram144_run0 := by decide +kernel

private theorem box12134_15_gram144_run : box12134_15_gram142_right.bind (run row12134Orientation.signs 2 0x817387a3) = box12134_15_gram144_run0 :=
  box12134_15_gram144_run0_eq

private def box12134_15_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram144_run0 0 0 9 10 (74831993377561) false).map Grid.toRows)
private def box12134_15_gram144_left : Option (Grid 12) := box12134_15_gram144_leftRows.map Grid.ofRows
private theorem box12134_15_gram144_left_eq : splitChild? row12134Orientation.signs box12134_15_gram144_run0 0 0 9 10 (74831993377561) false = box12134_15_gram144_left := by decide +kernel

private def box12134_15_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram144_run0 0 0 9 10 (74831993377561) true).map Grid.toRows)
private def box12134_15_gram144_right : Option (Grid 12) := box12134_15_gram144_rightRows.map Grid.ofRows
private theorem box12134_15_gram144_right_eq : splitChild? row12134Orientation.signs box12134_15_gram144_run0 0 0 9 10 (74831993377561) true = box12134_15_gram144_right := by decide +kernel

private def box12134_15_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram144_left.bind (run row12134Orientation.signs 9 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9))).map Grid.toRows)
private def box12134_15_gram145_run0 : Option (Grid 12) := box12134_15_gram145_run0Rows.map Grid.ofRows
private theorem box12134_15_gram145_run0_eq : (box12134_15_gram144_left.bind (run row12134Orientation.signs 9 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9)) = box12134_15_gram145_run0 := by decide +kernel

private theorem box12134_15_gram145_run : box12134_15_gram144_left.bind (run row12134Orientation.signs 9 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9) = box12134_15_gram145_run0 :=
  box12134_15_gram145_run0_eq

def box12134_15_gram145 : Tree 12 := .close 9 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9
private theorem box12134_15_gram145_checked : box12134_15_gram145.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram144_left = true :=
  Tree.checkToFrom_close_eq box12134_15_gram145_run (by decide +kernel)

private def box12134_15_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram144_right.bind (run row12134Orientation.signs 1 0x91a3))).map Grid.toRows)
private def box12134_15_gram146_run0 : Option (Grid 12) := box12134_15_gram146_run0Rows.map Grid.ofRows
private theorem box12134_15_gram146_run0_eq : (box12134_15_gram144_right.bind (run row12134Orientation.signs 1 0x91a3)) = box12134_15_gram146_run0 := by decide +kernel

private theorem box12134_15_gram146_run : box12134_15_gram144_right.bind (run row12134Orientation.signs 1 0x91a3) = box12134_15_gram146_run0 :=
  box12134_15_gram146_run0_eq

private def box12134_15_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram146_run0 0 0 3 9 (187221046937459) false).map Grid.toRows)
private def box12134_15_gram146_left : Option (Grid 12) := box12134_15_gram146_leftRows.map Grid.ofRows
private theorem box12134_15_gram146_left_eq : splitChild? row12134Orientation.signs box12134_15_gram146_run0 0 0 3 9 (187221046937459) false = box12134_15_gram146_left := by decide +kernel

private def box12134_15_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram146_run0 0 0 3 9 (187221046937459) true).map Grid.toRows)
private def box12134_15_gram146_right : Option (Grid 12) := box12134_15_gram146_rightRows.map Grid.ofRows
private theorem box12134_15_gram146_right_eq : splitChild? row12134Orientation.signs box12134_15_gram146_run0 0 0 3 9 (187221046937459) true = box12134_15_gram146_right := by decide +kernel

private def box12134_15_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram146_left.bind (run row12134Orientation.signs 7 0xa04343988471817387a3a8938193))).map Grid.toRows)
private def box12134_15_gram147_run0 : Option (Grid 12) := box12134_15_gram147_run0Rows.map Grid.ofRows
private theorem box12134_15_gram147_run0_eq : (box12134_15_gram146_left.bind (run row12134Orientation.signs 7 0xa04343988471817387a3a8938193)) = box12134_15_gram147_run0 := by decide +kernel

private theorem box12134_15_gram147_run : box12134_15_gram146_left.bind (run row12134Orientation.signs 7 0xa04343988471817387a3a8938193) = box12134_15_gram147_run0 :=
  box12134_15_gram147_run0_eq

def box12134_15_gram147 : Tree 12 := .close 7 0xa04343988471817387a3a8938193
private theorem box12134_15_gram147_checked : box12134_15_gram147.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram146_left = true :=
  Tree.checkToFrom_close_eq box12134_15_gram147_run (by decide +kernel)

private def box12134_15_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram146_right.bind (run row12134Orientation.signs 16 0x819781947194917487a39783a871847197418731a19487a391a3a89381939783))).map Grid.toRows)
private def box12134_15_gram148_run0 : Option (Grid 12) := box12134_15_gram148_run0Rows.map Grid.ofRows
private theorem box12134_15_gram148_run0_eq : (box12134_15_gram146_right.bind (run row12134Orientation.signs 16 0x819781947194917487a39783a871847197418731a19487a391a3a89381939783)) = box12134_15_gram148_run0 := by decide +kernel

private theorem box12134_15_gram148_run : box12134_15_gram146_right.bind (run row12134Orientation.signs 16 0x819781947194917487a39783a871847197418731a19487a391a3a89381939783) = box12134_15_gram148_run0 :=
  box12134_15_gram148_run0_eq

def box12134_15_gram148 : Tree 12 := .close 16 0x819781947194917487a39783a871847197418731a19487a391a3a89381939783
private theorem box12134_15_gram148_checked : box12134_15_gram148.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram146_right = true :=
  Tree.checkToFrom_close_eq box12134_15_gram148_run (by decide +kernel)

def box12134_15_gram146 : Tree 12 := .split 1 0x91a3 3 9 (187221046937459) box12134_15_gram147 box12134_15_gram148
private theorem box12134_15_gram146_checked : box12134_15_gram146.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram144_right = true :=
  Tree.checkToFrom_split_eq box12134_15_gram146_run box12134_15_gram146_left_eq box12134_15_gram146_right_eq box12134_15_gram147_checked box12134_15_gram148_checked

def box12134_15_gram144 : Tree 12 := .split 2 0x817387a3 9 10 (74831993377561) box12134_15_gram145 box12134_15_gram146
private theorem box12134_15_gram144_checked : box12134_15_gram144.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram142_right = true :=
  Tree.checkToFrom_split_eq box12134_15_gram144_run box12134_15_gram144_left_eq box12134_15_gram144_right_eq box12134_15_gram145_checked box12134_15_gram146_checked

def box12134_15_gram142 : Tree 12 := .split 0 0x0 3 10 (-164743236225480) box12134_15_gram143 box12134_15_gram144
private theorem box12134_15_gram142_checked : box12134_15_gram142.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram128_right = true :=
  Tree.checkToFrom_split_eq box12134_15_gram142_run box12134_15_gram142_left_eq box12134_15_gram142_right_eq box12134_15_gram143_checked box12134_15_gram144_checked

def box12134_15_gram128 : Tree 12 := .split 0 0x0 3 9 (164743236225479) box12134_15_gram129 box12134_15_gram142
private theorem box12134_15_gram128_checked : box12134_15_gram128.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram127_left = true :=
  Tree.checkToFrom_split_eq box12134_15_gram128_run box12134_15_gram128_left_eq box12134_15_gram128_right_eq box12134_15_gram129_checked box12134_15_gram142_checked

private def box12134_15_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram127_right.bind (run row12134Orientation.signs 2 0x91a491a3))).map Grid.toRows)
private def box12134_15_gram149_run0 : Option (Grid 12) := box12134_15_gram149_run0Rows.map Grid.ofRows
private theorem box12134_15_gram149_run0_eq : (box12134_15_gram127_right.bind (run row12134Orientation.signs 2 0x91a491a3)) = box12134_15_gram149_run0 := by decide +kernel

private theorem box12134_15_gram149_run : box12134_15_gram127_right.bind (run row12134Orientation.signs 2 0x91a491a3) = box12134_15_gram149_run0 :=
  box12134_15_gram149_run0_eq

private def box12134_15_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram149_run0 0 0 3 9 (164743236225479) false).map Grid.toRows)
private def box12134_15_gram149_left : Option (Grid 12) := box12134_15_gram149_leftRows.map Grid.ofRows
private theorem box12134_15_gram149_left_eq : splitChild? row12134Orientation.signs box12134_15_gram149_run0 0 0 3 9 (164743236225479) false = box12134_15_gram149_left := by decide +kernel

private def box12134_15_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram149_run0 0 0 3 9 (164743236225479) true).map Grid.toRows)
private def box12134_15_gram149_right : Option (Grid 12) := box12134_15_gram149_rightRows.map Grid.ofRows
private theorem box12134_15_gram149_right_eq : splitChild? row12134Orientation.signs box12134_15_gram149_run0 0 0 3 9 (164743236225479) true = box12134_15_gram149_right := by decide +kernel

private def box12134_15_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram149_left.bind (run row12134Orientation.signs 3 0x8193a0939031))).map Grid.toRows)
private def box12134_15_gram150_run0 : Option (Grid 12) := box12134_15_gram150_run0Rows.map Grid.ofRows
private theorem box12134_15_gram150_run0_eq : (box12134_15_gram149_left.bind (run row12134Orientation.signs 3 0x8193a0939031)) = box12134_15_gram150_run0 := by decide +kernel

private theorem box12134_15_gram150_run : box12134_15_gram149_left.bind (run row12134Orientation.signs 3 0x8193a0939031) = box12134_15_gram150_run0 :=
  box12134_15_gram150_run0_eq

private def box12134_15_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram150_run0 0 0 9 10 (164743236225479) false).map Grid.toRows)
private def box12134_15_gram150_left : Option (Grid 12) := box12134_15_gram150_leftRows.map Grid.ofRows
private theorem box12134_15_gram150_left_eq : splitChild? row12134Orientation.signs box12134_15_gram150_run0 0 0 9 10 (164743236225479) false = box12134_15_gram150_left := by decide +kernel

private def box12134_15_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram150_run0 0 0 9 10 (164743236225479) true).map Grid.toRows)
private def box12134_15_gram150_right : Option (Grid 12) := box12134_15_gram150_rightRows.map Grid.ofRows
private theorem box12134_15_gram150_right_eq : splitChild? row12134Orientation.signs box12134_15_gram150_run0 0 0 9 10 (164743236225479) true = box12134_15_gram150_right := by decide +kernel

private def box12134_15_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram150_left.bind (run row12134Orientation.signs 1 0x97ba))).map Grid.toRows)
private def box12134_15_gram151_run0 : Option (Grid 12) := box12134_15_gram151_run0Rows.map Grid.ofRows
private theorem box12134_15_gram151_run0_eq : (box12134_15_gram150_left.bind (run row12134Orientation.signs 1 0x97ba)) = box12134_15_gram151_run0 := by decide +kernel

private theorem box12134_15_gram151_run : box12134_15_gram150_left.bind (run row12134Orientation.signs 1 0x97ba) = box12134_15_gram151_run0 :=
  box12134_15_gram151_run0_eq

private def box12134_15_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram151_run0 0 0 3 10 (-155031789914284) false).map Grid.toRows)
private def box12134_15_gram151_left : Option (Grid 12) := box12134_15_gram151_leftRows.map Grid.ofRows
private theorem box12134_15_gram151_left_eq : splitChild? row12134Orientation.signs box12134_15_gram151_run0 0 0 3 10 (-155031789914284) false = box12134_15_gram151_left := by decide +kernel

private def box12134_15_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram151_run0 0 0 3 10 (-155031789914284) true).map Grid.toRows)
private def box12134_15_gram151_right : Option (Grid 12) := box12134_15_gram151_rightRows.map Grid.ofRows
private theorem box12134_15_gram151_right_eq : splitChild? row12134Orientation.signs box12134_15_gram151_run0 0 0 3 10 (-155031789914284) true = box12134_15_gram151_right := by decide +kernel

private def box12134_15_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram151_left.bind (run row12134Orientation.signs 1 0x91a3))).map Grid.toRows)
private def box12134_15_gram152_run0 : Option (Grid 12) := box12134_15_gram152_run0Rows.map Grid.ofRows
private theorem box12134_15_gram152_run0_eq : (box12134_15_gram151_left.bind (run row12134Orientation.signs 1 0x91a3)) = box12134_15_gram152_run0 := by decide +kernel

private theorem box12134_15_gram152_run : box12134_15_gram151_left.bind (run row12134Orientation.signs 1 0x91a3) = box12134_15_gram152_run0 :=
  box12134_15_gram152_run0_eq

def box12134_15_gram152 : Tree 12 := .close 1 0x91a3
private theorem box12134_15_gram152_checked : box12134_15_gram152.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram151_left = true :=
  Tree.checkToFrom_close_eq box12134_15_gram152_run (by decide +kernel)

private def box12134_15_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram151_right.bind (run row12134Orientation.signs 32 0x947197417194917497839183817387a1a890a1949183817387a1a8719031a19487a391838173a871a89087a390a3a073a890a19490a3918370838173a073708187a3a893))).map Grid.toRows)
private def box12134_15_gram153_run0 : Option (Grid 12) := box12134_15_gram153_run0Rows.map Grid.ofRows
private theorem box12134_15_gram153_run0_eq : (box12134_15_gram151_right.bind (run row12134Orientation.signs 32 0x947197417194917497839183817387a1a890a1949183817387a1a8719031a19487a391838173a871a89087a390a3a073a890a19490a3918370838173a073708187a3a893)) = box12134_15_gram153_run0 := by decide +kernel

private def box12134_15_gram153_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram153_run0.bind (run row12134Orientation.signs 2 0x94719741))).map Grid.toRows)
private def box12134_15_gram153_run32 : Option (Grid 12) := box12134_15_gram153_run32Rows.map Grid.ofRows
private theorem box12134_15_gram153_run32_eq : (box12134_15_gram153_run0.bind (run row12134Orientation.signs 2 0x94719741)) = box12134_15_gram153_run32 := by decide +kernel

private theorem box12134_15_gram153_run : box12134_15_gram151_right.bind (run row12134Orientation.signs 34 0x947197417194917497839183817387a1a890a1949183817387a1a8719031a19487a391838173a871a89087a390a3a073a890a19490a3918370838173a073708187a3a893) = box12134_15_gram153_run32 :=
  run_from_eq row12134Orientation.signs 32 2 0x947197417194917497839183817387a1a890a1949183817387a1a8719031a19487a391838173a871a89087a390a3a073a890a19490a3918370838173a073708187a3a893 box12134_15_gram153_run0_eq (box12134_15_gram153_run32_eq)

def box12134_15_gram153 : Tree 12 := .close 34 0x947197417194917497839183817387a1a890a1949183817387a1a8719031a19487a391838173a871a89087a390a3a073a890a19490a3918370838173a073708187a3a893
private theorem box12134_15_gram153_checked : box12134_15_gram153.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram151_right = true :=
  Tree.checkToFrom_close_eq box12134_15_gram153_run (by decide +kernel)

def box12134_15_gram151 : Tree 12 := .split 1 0x97ba 3 10 (-155031789914284) box12134_15_gram152 box12134_15_gram153
private theorem box12134_15_gram151_checked : box12134_15_gram151.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram150_left = true :=
  Tree.checkToFrom_split_eq box12134_15_gram151_run box12134_15_gram151_left_eq box12134_15_gram151_right_eq box12134_15_gram152_checked box12134_15_gram153_checked

private def box12134_15_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram150_right.bind (run row12134Orientation.signs 2 0x91a491a3))).map Grid.toRows)
private def box12134_15_gram154_run0 : Option (Grid 12) := box12134_15_gram154_run0Rows.map Grid.ofRows
private theorem box12134_15_gram154_run0_eq : (box12134_15_gram150_right.bind (run row12134Orientation.signs 2 0x91a491a3)) = box12134_15_gram154_run0 := by decide +kernel

private theorem box12134_15_gram154_run : box12134_15_gram150_right.bind (run row12134Orientation.signs 2 0x91a491a3) = box12134_15_gram154_run0 :=
  box12134_15_gram154_run0_eq

def box12134_15_gram154 : Tree 12 := .close 2 0x91a491a3
private theorem box12134_15_gram154_checked : box12134_15_gram154.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram150_right = true :=
  Tree.checkToFrom_close_eq box12134_15_gram154_run (by decide +kernel)

def box12134_15_gram150 : Tree 12 := .split 3 0x8193a0939031 9 10 (164743236225479) box12134_15_gram151 box12134_15_gram154
private theorem box12134_15_gram150_checked : box12134_15_gram150.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram149_left = true :=
  Tree.checkToFrom_split_eq box12134_15_gram150_run box12134_15_gram150_left_eq box12134_15_gram150_right_eq box12134_15_gram151_checked box12134_15_gram154_checked

private def box12134_15_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram149_right.bind (run row12134Orientation.signs 2 0x53a95398))).map Grid.toRows)
private def box12134_15_gram155_run0 : Option (Grid 12) := box12134_15_gram155_run0Rows.map Grid.ofRows
private theorem box12134_15_gram155_run0_eq : (box12134_15_gram149_right.bind (run row12134Orientation.signs 2 0x53a95398)) = box12134_15_gram155_run0 := by decide +kernel

private theorem box12134_15_gram155_run : box12134_15_gram149_right.bind (run row12134Orientation.signs 2 0x53a95398) = box12134_15_gram155_run0 :=
  box12134_15_gram155_run0_eq

def box12134_15_gram155 : Tree 12 := .close 2 0x53a95398
private theorem box12134_15_gram155_checked : box12134_15_gram155.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram149_right = true :=
  Tree.checkToFrom_close_eq box12134_15_gram155_run (by decide +kernel)

def box12134_15_gram149 : Tree 12 := .split 2 0x91a491a3 3 9 (164743236225479) box12134_15_gram150 box12134_15_gram155
private theorem box12134_15_gram149_checked : box12134_15_gram149.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram127_right = true :=
  Tree.checkToFrom_split_eq box12134_15_gram149_run box12134_15_gram149_left_eq box12134_15_gram149_right_eq box12134_15_gram150_checked box12134_15_gram155_checked

def box12134_15_gram127 : Tree 12 := .split 2 0x43a7a173 9 10 (119787614801520) box12134_15_gram128 box12134_15_gram149
theorem box12134_15_gram127_checked : box12134_15_gram127.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram126_left = true :=
  Tree.checkToFrom_split_eq box12134_15_gram127_run box12134_15_gram127_left_eq box12134_15_gram127_right_eq box12134_15_gram128_checked box12134_15_gram149_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
