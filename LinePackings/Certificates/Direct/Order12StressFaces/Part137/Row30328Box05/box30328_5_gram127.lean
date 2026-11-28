module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box05.Bounds

/-! # Gram checks for row 30328 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_5_gram127_run : box30328_5_gram126_left.bind (run row30328Orientation.signs 0 0x0) = box30328_5_gram126_left :=
  run_from_zero row30328Orientation.signs 0 box30328_5_gram126_left

private def box30328_5_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram126_left 0 0 5 7 (-159401667357086) false).map Grid.toRows)
private def box30328_5_gram127_left : Option (Grid 12) := box30328_5_gram127_leftRows.map Grid.ofRows
private theorem box30328_5_gram127_left_eq : splitChild? row30328Orientation.signs box30328_5_gram126_left 0 0 5 7 (-159401667357086) false = box30328_5_gram127_left := by decide +kernel

private def box30328_5_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram126_left 0 0 5 7 (-159401667357086) true).map Grid.toRows)
private def box30328_5_gram127_right : Option (Grid 12) := box30328_5_gram127_rightRows.map Grid.ofRows
private theorem box30328_5_gram127_right_eq : splitChild? row30328Orientation.signs box30328_5_gram126_left 0 0 5 7 (-159401667357086) true = box30328_5_gram127_right := by decide +kernel

private def box30328_5_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram127_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_5_gram128_run0 : Option (Grid 12) := box30328_5_gram128_run0Rows.map Grid.ofRows
private theorem box30328_5_gram128_run0_eq : (box30328_5_gram127_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75)) = box30328_5_gram128_run0 := by decide +kernel

private theorem box30328_5_gram128_run : box30328_5_gram127_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75) = box30328_5_gram128_run0 :=
  box30328_5_gram128_run0_eq

private def box30328_5_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram128_run0 0 0 0 5 (181320498889141) false).map Grid.toRows)
private def box30328_5_gram128_left : Option (Grid 12) := box30328_5_gram128_leftRows.map Grid.ofRows
private theorem box30328_5_gram128_left_eq : splitChild? row30328Orientation.signs box30328_5_gram128_run0 0 0 0 5 (181320498889141) false = box30328_5_gram128_left := by decide +kernel

private def box30328_5_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram128_run0 0 0 0 5 (181320498889141) true).map Grid.toRows)
private def box30328_5_gram128_right : Option (Grid 12) := box30328_5_gram128_rightRows.map Grid.ofRows
private theorem box30328_5_gram128_right_eq : splitChild? row30328Orientation.signs box30328_5_gram128_run0 0 0 0 5 (181320498889141) true = box30328_5_gram128_right := by decide +kernel

private def box30328_5_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram128_left.bind (run row30328Orientation.signs 6 0x72a06120a0b5b052a0512150))).map Grid.toRows)
private def box30328_5_gram129_run0 : Option (Grid 12) := box30328_5_gram129_run0Rows.map Grid.ofRows
private theorem box30328_5_gram129_run0_eq : (box30328_5_gram128_left.bind (run row30328Orientation.signs 6 0x72a06120a0b5b052a0512150)) = box30328_5_gram129_run0 := by decide +kernel

private theorem box30328_5_gram129_run : box30328_5_gram128_left.bind (run row30328Orientation.signs 6 0x72a06120a0b5b052a0512150) = box30328_5_gram129_run0 :=
  box30328_5_gram129_run0_eq

private def box30328_5_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram129_run0 0 0 0 7 (39866347068118) false).map Grid.toRows)
private def box30328_5_gram129_left : Option (Grid 12) := box30328_5_gram129_leftRows.map Grid.ofRows
private theorem box30328_5_gram129_left_eq : splitChild? row30328Orientation.signs box30328_5_gram129_run0 0 0 0 7 (39866347068118) false = box30328_5_gram129_left := by decide +kernel

private def box30328_5_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram129_run0 0 0 0 7 (39866347068118) true).map Grid.toRows)
private def box30328_5_gram129_right : Option (Grid 12) := box30328_5_gram129_rightRows.map Grid.ofRows
private theorem box30328_5_gram129_right_eq : splitChild? row30328Orientation.signs box30328_5_gram129_run0 0 0 0 7 (39866347068118) true = box30328_5_gram129_right := by decide +kernel

private def box30328_5_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram129_left.bind (run row30328Orientation.signs 22 0xba70ba10a0b7b052b271b071a051ba21a1b071b072a0ba702170712072b571a5a172a072b052b27172a07120))).map Grid.toRows)
private def box30328_5_gram130_run0 : Option (Grid 12) := box30328_5_gram130_run0Rows.map Grid.ofRows
private theorem box30328_5_gram130_run0_eq : (box30328_5_gram129_left.bind (run row30328Orientation.signs 22 0xba70ba10a0b7b052b271b071a051ba21a1b071b072a0ba702170712072b571a5a172a072b052b27172a07120)) = box30328_5_gram130_run0 := by decide +kernel

private theorem box30328_5_gram130_run : box30328_5_gram129_left.bind (run row30328Orientation.signs 22 0xba70ba10a0b7b052b271b071a051ba21a1b071b072a0ba702170712072b571a5a172a072b052b27172a07120) = box30328_5_gram130_run0 :=
  box30328_5_gram130_run0_eq

def box30328_5_gram130 : Tree 12 := .close 22 0xba70ba10a0b7b052b271b071a051ba21a1b071b072a0ba702170712072b571a5a172a072b052b27172a07120
private theorem box30328_5_gram130_checked : box30328_5_gram130.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram129_left = true :=
  Tree.checkToFrom_close_eq box30328_5_gram130_run (by decide +kernel)

private theorem box30328_5_gram131_run : box30328_5_gram129_right.bind (run row30328Orientation.signs 0 0x0) = box30328_5_gram129_right :=
  run_from_zero row30328Orientation.signs 0 box30328_5_gram129_right

private def box30328_5_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram129_right 0 0 5 7 (-182148929108199) false).map Grid.toRows)
private def box30328_5_gram131_left : Option (Grid 12) := box30328_5_gram131_leftRows.map Grid.ofRows
private theorem box30328_5_gram131_left_eq : splitChild? row30328Orientation.signs box30328_5_gram129_right 0 0 5 7 (-182148929108199) false = box30328_5_gram131_left := by decide +kernel

private def box30328_5_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram129_right 0 0 5 7 (-182148929108199) true).map Grid.toRows)
private def box30328_5_gram131_right : Option (Grid 12) := box30328_5_gram131_rightRows.map Grid.ofRows
private theorem box30328_5_gram131_right_eq : splitChild? row30328Orientation.signs box30328_5_gram129_right 0 0 5 7 (-182148929108199) true = box30328_5_gram131_right := by decide +kernel

private def box30328_5_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram131_left.bind (run row30328Orientation.signs 32 0x726176b072a061a9b0a2a67291726172a0726072b071a051a6b076b0a1b071b097a0b2a072a0ba70a27092a672b571a590a2a0726072b052b271b071a051ba21a1b071b072a0a67092a671a5b0a5b0a2a672a172a0726072a051712021ba72b5a1b5b2a571a5ba75))).map Grid.toRows)
private def box30328_5_gram132_run0 : Option (Grid 12) := box30328_5_gram132_run0Rows.map Grid.ofRows
private theorem box30328_5_gram132_run0_eq : (box30328_5_gram131_left.bind (run row30328Orientation.signs 32 0x726176b072a061a9b0a2a67291726172a0726072b071a051a6b076b0a1b071b097a0b2a072a0ba70a27092a672b571a590a2a0726072b052b271b071a051ba21a1b071b072a0a67092a671a5b0a5b0a2a672a172a0726072a051712021ba72b5a1b5b2a571a5ba75)) = box30328_5_gram132_run0 := by decide +kernel

private def box30328_5_gram132_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram132_run0.bind (run row30328Orientation.signs 20 0x726176b072a061a9b0a2a67291726172a0726072b071a051a6b076b0a1b071b097a0b2a072a0ba70))).map Grid.toRows)
private def box30328_5_gram132_run32 : Option (Grid 12) := box30328_5_gram132_run32Rows.map Grid.ofRows
private theorem box30328_5_gram132_run32_eq : (box30328_5_gram132_run0.bind (run row30328Orientation.signs 20 0x726176b072a061a9b0a2a67291726172a0726072b071a051a6b076b0a1b071b097a0b2a072a0ba70)) = box30328_5_gram132_run32 := by decide +kernel

private theorem box30328_5_gram132_run : box30328_5_gram131_left.bind (run row30328Orientation.signs 52 0x726176b072a061a9b0a2a67291726172a0726072b071a051a6b076b0a1b071b097a0b2a072a0ba70a27092a672b571a590a2a0726072b052b271b071a051ba21a1b071b072a0a67092a671a5b0a5b0a2a672a172a0726072a051712021ba72b5a1b5b2a571a5ba75) = box30328_5_gram132_run32 :=
  run_from_eq row30328Orientation.signs 32 20 0x726176b072a061a9b0a2a67291726172a0726072b071a051a6b076b0a1b071b097a0b2a072a0ba70a27092a672b571a590a2a0726072b052b271b071a051ba21a1b071b072a0a67092a671a5b0a5b0a2a672a172a0726072a051712021ba72b5a1b5b2a571a5ba75 box30328_5_gram132_run0_eq (box30328_5_gram132_run32_eq)

def box30328_5_gram132 : Tree 12 := .close 52 0x726176b072a061a9b0a2a67291726172a0726072b071a051a6b076b0a1b071b097a0b2a072a0ba70a27092a672b571a590a2a0726072b052b271b071a051ba21a1b071b072a0a67092a671a5b0a5b0a2a672a172a0726072a051712021ba72b5a1b5b2a571a5ba75
private theorem box30328_5_gram132_checked : box30328_5_gram132.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram131_left = true :=
  Tree.checkToFrom_close_eq box30328_5_gram132_run (by decide +kernel)

private def box30328_5_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram131_right.bind (run row30328Orientation.signs 32 0x72b172a1a1b071b021b0b2a0ba70b170217071a270a2a172a072b052a2b172b1b271b071a051a1b071b072a0b170217072b571a5a172a072b052b271b071a051712072b5a1b5b2a571a5b0a5ba75))).map Grid.toRows)
private def box30328_5_gram133_run0 : Option (Grid 12) := box30328_5_gram133_run0Rows.map Grid.ofRows
private theorem box30328_5_gram133_run0_eq : (box30328_5_gram131_right.bind (run row30328Orientation.signs 32 0x72b172a1a1b071b021b0b2a0ba70b170217071a270a2a172a072b052a2b172b1b271b071a051a1b071b072a0b170217072b571a5a172a072b052b271b071a051712072b5a1b5b2a571a5b0a5ba75)) = box30328_5_gram133_run0 := by decide +kernel

private def box30328_5_gram133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram133_run0.bind (run row30328Orientation.signs 7 0x72b172a1a1b071b021b0b2a0ba70))).map Grid.toRows)
private def box30328_5_gram133_run32 : Option (Grid 12) := box30328_5_gram133_run32Rows.map Grid.ofRows
private theorem box30328_5_gram133_run32_eq : (box30328_5_gram133_run0.bind (run row30328Orientation.signs 7 0x72b172a1a1b071b021b0b2a0ba70)) = box30328_5_gram133_run32 := by decide +kernel

private theorem box30328_5_gram133_run : box30328_5_gram131_right.bind (run row30328Orientation.signs 39 0x72b172a1a1b071b021b0b2a0ba70b170217071a270a2a172a072b052a2b172b1b271b071a051a1b071b072a0b170217072b571a5a172a072b052b271b071a051712072b5a1b5b2a571a5b0a5ba75) = box30328_5_gram133_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x72b172a1a1b071b021b0b2a0ba70b170217071a270a2a172a072b052a2b172b1b271b071a051a1b071b072a0b170217072b571a5a172a072b052b271b071a051712072b5a1b5b2a571a5b0a5ba75 box30328_5_gram133_run0_eq (box30328_5_gram133_run32_eq)

def box30328_5_gram133 : Tree 12 := .close 39 0x72b172a1a1b071b021b0b2a0ba70b170217071a270a2a172a072b052a2b172b1b271b071a051a1b071b072a0b170217072b571a5a172a072b052b271b071a051712072b5a1b5b2a571a5b0a5ba75
private theorem box30328_5_gram133_checked : box30328_5_gram133.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram131_right = true :=
  Tree.checkToFrom_close_eq box30328_5_gram133_run (by decide +kernel)

def box30328_5_gram131 : Tree 12 := .split 0 0x0 5 7 (-182148929108199) box30328_5_gram132 box30328_5_gram133
private theorem box30328_5_gram131_checked : box30328_5_gram131.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram129_right = true :=
  Tree.checkToFrom_split_eq box30328_5_gram131_run box30328_5_gram131_left_eq box30328_5_gram131_right_eq box30328_5_gram132_checked box30328_5_gram133_checked

def box30328_5_gram129 : Tree 12 := .split 6 0x72a06120a0b5b052a0512150 0 7 (39866347068118) box30328_5_gram130 box30328_5_gram131
private theorem box30328_5_gram129_checked : box30328_5_gram129.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram128_left = true :=
  Tree.checkToFrom_split_eq box30328_5_gram129_run box30328_5_gram129_left_eq box30328_5_gram129_right_eq box30328_5_gram130_checked box30328_5_gram131_checked

private def box30328_5_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram128_right.bind (run row30328Orientation.signs 11 0xba2172b5a0b571a5b0a5b052b2a1a0516120a1b22150))).map Grid.toRows)
private def box30328_5_gram134_run0 : Option (Grid 12) := box30328_5_gram134_run0Rows.map Grid.ofRows
private theorem box30328_5_gram134_run0_eq : (box30328_5_gram128_right.bind (run row30328Orientation.signs 11 0xba2172b5a0b571a5b0a5b052b2a1a0516120a1b22150)) = box30328_5_gram134_run0 := by decide +kernel

private theorem box30328_5_gram134_run : box30328_5_gram128_right.bind (run row30328Orientation.signs 11 0xba2172b5a0b571a5b0a5b052b2a1a0516120a1b22150) = box30328_5_gram134_run0 :=
  box30328_5_gram134_run0_eq

private def box30328_5_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram134_run0 0 0 0 7 (39866347068118) false).map Grid.toRows)
private def box30328_5_gram134_left : Option (Grid 12) := box30328_5_gram134_leftRows.map Grid.ofRows
private theorem box30328_5_gram134_left_eq : splitChild? row30328Orientation.signs box30328_5_gram134_run0 0 0 0 7 (39866347068118) false = box30328_5_gram134_left := by decide +kernel

private def box30328_5_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram134_run0 0 0 0 7 (39866347068118) true).map Grid.toRows)
private def box30328_5_gram134_right : Option (Grid 12) := box30328_5_gram134_rightRows.map Grid.ofRows
private theorem box30328_5_gram134_right_eq : splitChild? row30328Orientation.signs box30328_5_gram134_run0 0 0 0 7 (39866347068118) true = box30328_5_gram134_right := by decide +kernel

private def box30328_5_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram134_left.bind (run row30328Orientation.signs 4 0xb062a072607272a0))).map Grid.toRows)
private def box30328_5_gram135_run0 : Option (Grid 12) := box30328_5_gram135_run0Rows.map Grid.ofRows
private theorem box30328_5_gram135_run0_eq : (box30328_5_gram134_left.bind (run row30328Orientation.signs 4 0xb062a072607272a0)) = box30328_5_gram135_run0 := by decide +kernel

private theorem box30328_5_gram135_run : box30328_5_gram134_left.bind (run row30328Orientation.signs 4 0xb062a072607272a0) = box30328_5_gram135_run0 :=
  box30328_5_gram135_run0_eq

private def box30328_5_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram135_run0 0 0 5 7 (-182148929108199) false).map Grid.toRows)
private def box30328_5_gram135_left : Option (Grid 12) := box30328_5_gram135_leftRows.map Grid.ofRows
private theorem box30328_5_gram135_left_eq : splitChild? row30328Orientation.signs box30328_5_gram135_run0 0 0 5 7 (-182148929108199) false = box30328_5_gram135_left := by decide +kernel

private def box30328_5_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram135_run0 0 0 5 7 (-182148929108199) true).map Grid.toRows)
private def box30328_5_gram135_right : Option (Grid 12) := box30328_5_gram135_rightRows.map Grid.ofRows
private theorem box30328_5_gram135_right_eq : splitChild? row30328Orientation.signs box30328_5_gram135_run0 0 0 5 7 (-182148929108199) true = box30328_5_gram135_right := by decide +kernel

private def box30328_5_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram135_left.bind (run row30328Orientation.signs 28 0xb7a5ba21a1b0217021ba72b571a5a172a072b052a2b1b271b071a051ba21a1b07120721021ba72b5a1b5b2a571a5ba75a1727152b0717150))).map Grid.toRows)
private def box30328_5_gram136_run0 : Option (Grid 12) := box30328_5_gram136_run0Rows.map Grid.ofRows
private theorem box30328_5_gram136_run0_eq : (box30328_5_gram135_left.bind (run row30328Orientation.signs 28 0xb7a5ba21a1b0217021ba72b571a5a172a072b052a2b1b271b071a051ba21a1b07120721021ba72b5a1b5b2a571a5ba75a1727152b0717150)) = box30328_5_gram136_run0 := by decide +kernel

private theorem box30328_5_gram136_run : box30328_5_gram135_left.bind (run row30328Orientation.signs 28 0xb7a5ba21a1b0217021ba72b571a5a172a072b052a2b1b271b071a051ba21a1b07120721021ba72b5a1b5b2a571a5ba75a1727152b0717150) = box30328_5_gram136_run0 :=
  box30328_5_gram136_run0_eq

def box30328_5_gram136 : Tree 12 := .close 28 0xb7a5ba21a1b0217021ba72b571a5a172a072b052a2b1b271b071a051ba21a1b07120721021ba72b5a1b5b2a571a5ba75a1727152b0717150
private theorem box30328_5_gram136_checked : box30328_5_gram136.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram135_left = true :=
  Tree.checkToFrom_close_eq box30328_5_gram136_run (by decide +kernel)

private def box30328_5_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram135_right.bind (run row30328Orientation.signs 18 0xb052b271b071725171b0b170217072b571a5a172b052b2717120721021ba72b571a5ba75))).map Grid.toRows)
private def box30328_5_gram137_run0 : Option (Grid 12) := box30328_5_gram137_run0Rows.map Grid.ofRows
private theorem box30328_5_gram137_run0_eq : (box30328_5_gram135_right.bind (run row30328Orientation.signs 18 0xb052b271b071725171b0b170217072b571a5a172b052b2717120721021ba72b571a5ba75)) = box30328_5_gram137_run0 := by decide +kernel

private theorem box30328_5_gram137_run : box30328_5_gram135_right.bind (run row30328Orientation.signs 18 0xb052b271b071725171b0b170217072b571a5a172b052b2717120721021ba72b571a5ba75) = box30328_5_gram137_run0 :=
  box30328_5_gram137_run0_eq

def box30328_5_gram137 : Tree 12 := .close 18 0xb052b271b071725171b0b170217072b571a5a172b052b2717120721021ba72b571a5ba75
private theorem box30328_5_gram137_checked : box30328_5_gram137.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram135_right = true :=
  Tree.checkToFrom_close_eq box30328_5_gram137_run (by decide +kernel)

def box30328_5_gram135 : Tree 12 := .split 4 0xb062a072607272a0 5 7 (-182148929108199) box30328_5_gram136 box30328_5_gram137
private theorem box30328_5_gram135_checked : box30328_5_gram135.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram134_left = true :=
  Tree.checkToFrom_split_eq box30328_5_gram135_run box30328_5_gram135_left_eq box30328_5_gram135_right_eq box30328_5_gram136_checked box30328_5_gram137_checked

private theorem box30328_5_gram138_run : box30328_5_gram134_right.bind (run row30328Orientation.signs 0 0x0) = box30328_5_gram134_right :=
  run_from_zero row30328Orientation.signs 0 box30328_5_gram134_right

private def box30328_5_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram134_right 0 0 5 7 (-182148929108199) false).map Grid.toRows)
private def box30328_5_gram138_left : Option (Grid 12) := box30328_5_gram138_leftRows.map Grid.ofRows
private theorem box30328_5_gram138_left_eq : splitChild? row30328Orientation.signs box30328_5_gram134_right 0 0 5 7 (-182148929108199) false = box30328_5_gram138_left := by decide +kernel

private def box30328_5_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram134_right 0 0 5 7 (-182148929108199) true).map Grid.toRows)
private def box30328_5_gram138_right : Option (Grid 12) := box30328_5_gram138_rightRows.map Grid.ofRows
private theorem box30328_5_gram138_right_eq : splitChild? row30328Orientation.signs box30328_5_gram134_right 0 0 5 7 (-182148929108199) true = box30328_5_gram138_right := by decide +kernel

private def box30328_5_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram138_left.bind (run row30328Orientation.signs 32 0x762176b072a0716021ba61a9a2b5a0b5b0a571a2b0a2a672917261726072a2b1a0b1a6b0a1b071b0b2a072a092a672b5a0b5b0a597a2b1a2b0a2a672a2b1a0b1a6b0a1b0b0a2a0726072a2b1a0b1b271b0717251ba21a1b0712021ba92a672b5a0b571a5b0a5ba75a172b052b27172507150))).map Grid.toRows)
private def box30328_5_gram139_run0 : Option (Grid 12) := box30328_5_gram139_run0Rows.map Grid.ofRows
private theorem box30328_5_gram139_run0_eq : (box30328_5_gram138_left.bind (run row30328Orientation.signs 32 0x762176b072a0716021ba61a9a2b5a0b5b0a571a2b0a2a672917261726072a2b1a0b1a6b0a1b071b0b2a072a092a672b5a0b5b0a597a2b1a2b0a2a672a2b1a0b1a6b0a1b0b0a2a0726072a2b1a0b1b271b0717251ba21a1b0712021ba92a672b5a0b571a5b0a5ba75a172b052b27172507150)) = box30328_5_gram139_run0 := by decide +kernel

private def box30328_5_gram139_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram139_run0.bind (run row30328Orientation.signs 25 0x762176b072a0716021ba61a9a2b5a0b5b0a571a2b0a2a672917261726072a2b1a0b1a6b0a1b071b0b2a072a092a672b5a0b5))).map Grid.toRows)
private def box30328_5_gram139_run32 : Option (Grid 12) := box30328_5_gram139_run32Rows.map Grid.ofRows
private theorem box30328_5_gram139_run32_eq : (box30328_5_gram139_run0.bind (run row30328Orientation.signs 25 0x762176b072a0716021ba61a9a2b5a0b5b0a571a2b0a2a672917261726072a2b1a0b1a6b0a1b071b0b2a072a092a672b5a0b5)) = box30328_5_gram139_run32 := by decide +kernel

private theorem box30328_5_gram139_run : box30328_5_gram138_left.bind (run row30328Orientation.signs 57 0x762176b072a0716021ba61a9a2b5a0b5b0a571a2b0a2a672917261726072a2b1a0b1a6b0a1b071b0b2a072a092a672b5a0b5b0a597a2b1a2b0a2a672a2b1a0b1a6b0a1b0b0a2a0726072a2b1a0b1b271b0717251ba21a1b0712021ba92a672b5a0b571a5b0a5ba75a172b052b27172507150) = box30328_5_gram139_run32 :=
  run_from_eq row30328Orientation.signs 32 25 0x762176b072a0716021ba61a9a2b5a0b5b0a571a2b0a2a672917261726072a2b1a0b1a6b0a1b071b0b2a072a092a672b5a0b5b0a597a2b1a2b0a2a672a2b1a0b1a6b0a1b0b0a2a0726072a2b1a0b1b271b0717251ba21a1b0712021ba92a672b5a0b571a5b0a5ba75a172b052b27172507150 box30328_5_gram139_run0_eq (box30328_5_gram139_run32_eq)

def box30328_5_gram139 : Tree 12 := .close 57 0x762176b072a0716021ba61a9a2b5a0b5b0a571a2b0a2a672917261726072a2b1a0b1a6b0a1b071b0b2a072a092a672b5a0b5b0a597a2b1a2b0a2a672a2b1a0b1a6b0a1b0b0a2a0726072a2b1a0b1b271b0717251ba21a1b0712021ba92a672b5a0b571a5b0a5ba75a172b052b27172507150
private theorem box30328_5_gram139_checked : box30328_5_gram139.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram138_left = true :=
  Tree.checkToFrom_close_eq box30328_5_gram139_run (by decide +kernel)

private def box30328_5_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram138_right.bind (run row30328Orientation.signs 32 0x762172a0716021ba61a9a6729172a051a6b0a1b071b097a2b0a2a0726072a2b1b271b0717251a051ba21a1b071b0217092a672b571a5a172a072b052b271b071a051a1b021707120721021ba72b571a5a172a072b052b271b0717120721021ba72b5a1b5b2a571a5ba75))).map Grid.toRows)
private def box30328_5_gram140_run0 : Option (Grid 12) := box30328_5_gram140_run0Rows.map Grid.ofRows
private theorem box30328_5_gram140_run0_eq : (box30328_5_gram138_right.bind (run row30328Orientation.signs 32 0x762172a0716021ba61a9a6729172a051a6b0a1b071b097a2b0a2a0726072a2b1b271b0717251a051ba21a1b071b0217092a672b571a5a172a072b052b271b071a051a1b021707120721021ba72b571a5a172a072b052b271b0717120721021ba72b5a1b5b2a571a5ba75)) = box30328_5_gram140_run0 := by decide +kernel

private def box30328_5_gram140_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram140_run0.bind (run row30328Orientation.signs 21 0x762172a0716021ba61a9a6729172a051a6b0a1b071b097a2b0a2a0726072a2b1b271b0717251a051ba21))).map Grid.toRows)
private def box30328_5_gram140_run32 : Option (Grid 12) := box30328_5_gram140_run32Rows.map Grid.ofRows
private theorem box30328_5_gram140_run32_eq : (box30328_5_gram140_run0.bind (run row30328Orientation.signs 21 0x762172a0716021ba61a9a6729172a051a6b0a1b071b097a2b0a2a0726072a2b1b271b0717251a051ba21)) = box30328_5_gram140_run32 := by decide +kernel

private theorem box30328_5_gram140_run : box30328_5_gram138_right.bind (run row30328Orientation.signs 53 0x762172a0716021ba61a9a6729172a051a6b0a1b071b097a2b0a2a0726072a2b1b271b0717251a051ba21a1b071b0217092a672b571a5a172a072b052b271b071a051a1b021707120721021ba72b571a5a172a072b052b271b0717120721021ba72b5a1b5b2a571a5ba75) = box30328_5_gram140_run32 :=
  run_from_eq row30328Orientation.signs 32 21 0x762172a0716021ba61a9a6729172a051a6b0a1b071b097a2b0a2a0726072a2b1b271b0717251a051ba21a1b071b0217092a672b571a5a172a072b052b271b071a051a1b021707120721021ba72b571a5a172a072b052b271b0717120721021ba72b5a1b5b2a571a5ba75 box30328_5_gram140_run0_eq (box30328_5_gram140_run32_eq)

def box30328_5_gram140 : Tree 12 := .close 53 0x762172a0716021ba61a9a6729172a051a6b0a1b071b097a2b0a2a0726072a2b1b271b0717251a051ba21a1b071b0217092a672b571a5a172a072b052b271b071a051a1b021707120721021ba72b571a5a172a072b052b271b0717120721021ba72b5a1b5b2a571a5ba75
private theorem box30328_5_gram140_checked : box30328_5_gram140.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram138_right = true :=
  Tree.checkToFrom_close_eq box30328_5_gram140_run (by decide +kernel)

def box30328_5_gram138 : Tree 12 := .split 0 0x0 5 7 (-182148929108199) box30328_5_gram139 box30328_5_gram140
private theorem box30328_5_gram138_checked : box30328_5_gram138.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram134_right = true :=
  Tree.checkToFrom_split_eq box30328_5_gram138_run box30328_5_gram138_left_eq box30328_5_gram138_right_eq box30328_5_gram139_checked box30328_5_gram140_checked

def box30328_5_gram134 : Tree 12 := .split 11 0xba2172b5a0b571a5b0a5b052b2a1a0516120a1b22150 0 7 (39866347068118) box30328_5_gram135 box30328_5_gram138
private theorem box30328_5_gram134_checked : box30328_5_gram134.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram128_right = true :=
  Tree.checkToFrom_split_eq box30328_5_gram134_run box30328_5_gram134_left_eq box30328_5_gram134_right_eq box30328_5_gram135_checked box30328_5_gram138_checked

def box30328_5_gram128 : Tree 12 := .split 5 0x71a572b5a1b5b2a5ba75 0 5 (181320498889141) box30328_5_gram129 box30328_5_gram134
private theorem box30328_5_gram128_checked : box30328_5_gram128.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram127_left = true :=
  Tree.checkToFrom_split_eq box30328_5_gram128_run box30328_5_gram128_left_eq box30328_5_gram128_right_eq box30328_5_gram129_checked box30328_5_gram134_checked

private def box30328_5_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram127_right.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_5_gram141_run0 : Option (Grid 12) := box30328_5_gram141_run0Rows.map Grid.ofRows
private theorem box30328_5_gram141_run0_eq : (box30328_5_gram127_right.bind (run row30328Orientation.signs 1 0xba75)) = box30328_5_gram141_run0 := by decide +kernel

private theorem box30328_5_gram141_run : box30328_5_gram127_right.bind (run row30328Orientation.signs 1 0xba75) = box30328_5_gram141_run0 :=
  box30328_5_gram141_run0_eq

private def box30328_5_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram141_run0 0 0 0 5 (181320498889141) false).map Grid.toRows)
private def box30328_5_gram141_left : Option (Grid 12) := box30328_5_gram141_leftRows.map Grid.ofRows
private theorem box30328_5_gram141_left_eq : splitChild? row30328Orientation.signs box30328_5_gram141_run0 0 0 0 5 (181320498889141) false = box30328_5_gram141_left := by decide +kernel

private def box30328_5_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram141_run0 0 0 0 5 (181320498889141) true).map Grid.toRows)
private def box30328_5_gram141_right : Option (Grid 12) := box30328_5_gram141_rightRows.map Grid.ofRows
private theorem box30328_5_gram141_right_eq : splitChild? row30328Orientation.signs box30328_5_gram141_run0 0 0 0 5 (181320498889141) true = box30328_5_gram141_right := by decide +kernel

private def box30328_5_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram141_left.bind (run row30328Orientation.signs 32 0x715075105071705171b0b1707120b0a772b571a5a172b052b271a0517120721072b571a5a172b2717120721072b5b27172a0a051712072b571a5a152b2512150))).map Grid.toRows)
private def box30328_5_gram142_run0 : Option (Grid 12) := box30328_5_gram142_run0Rows.map Grid.ofRows
private theorem box30328_5_gram142_run0_eq : (box30328_5_gram141_left.bind (run row30328Orientation.signs 32 0x715075105071705171b0b1707120b0a772b571a5a172b052b271a0517120721072b571a5a172b2717120721072b5b27172a0a051712072b571a5a152b2512150)) = box30328_5_gram142_run0 := by decide +kernel

private theorem box30328_5_gram142_run : box30328_5_gram141_left.bind (run row30328Orientation.signs 32 0x715075105071705171b0b1707120b0a772b571a5a172b052b271a0517120721072b571a5a172b2717120721072b5b27172a0a051712072b571a5a152b2512150) = box30328_5_gram142_run0 :=
  box30328_5_gram142_run0_eq

def box30328_5_gram142 : Tree 12 := .close 32 0x715075105071705171b0b1707120b0a772b571a5a172b052b271a0517120721072b571a5a172b2717120721072b5b27172a0a051712072b571a5a152b2512150
private theorem box30328_5_gram142_checked : box30328_5_gram142.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram141_left = true :=
  Tree.checkToFrom_close_eq box30328_5_gram142_run (by decide +kernel)

private def box30328_5_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram141_right.bind (run row30328Orientation.signs 9 0x72a0a051612072b571a5a152a052b2512150))).map Grid.toRows)
private def box30328_5_gram143_run0 : Option (Grid 12) := box30328_5_gram143_run0Rows.map Grid.ofRows
private theorem box30328_5_gram143_run0_eq : (box30328_5_gram141_right.bind (run row30328Orientation.signs 9 0x72a0a051612072b571a5a152a052b2512150)) = box30328_5_gram143_run0 := by decide +kernel

private theorem box30328_5_gram143_run : box30328_5_gram141_right.bind (run row30328Orientation.signs 9 0x72a0a051612072b571a5a152a052b2512150) = box30328_5_gram143_run0 :=
  box30328_5_gram143_run0_eq

private def box30328_5_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram143_run0 0 0 0 7 (39866347068118) false).map Grid.toRows)
private def box30328_5_gram143_left : Option (Grid 12) := box30328_5_gram143_leftRows.map Grid.ofRows
private theorem box30328_5_gram143_left_eq : splitChild? row30328Orientation.signs box30328_5_gram143_run0 0 0 0 7 (39866347068118) false = box30328_5_gram143_left := by decide +kernel

private def box30328_5_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram143_run0 0 0 0 7 (39866347068118) true).map Grid.toRows)
private def box30328_5_gram143_right : Option (Grid 12) := box30328_5_gram143_rightRows.map Grid.ofRows
private theorem box30328_5_gram143_right_eq : splitChild? row30328Orientation.signs box30328_5_gram143_run0 0 0 0 7 (39866347068118) true = box30328_5_gram143_right := by decide +kernel

private def box30328_5_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram143_left.bind (run row30328Orientation.signs 28 0x10a5a07272b1b271502171b072a0b170217072b571a5a172a072b052b271b071a0512170712072b571a5b0a5a172a072b27172a021707120))).map Grid.toRows)
private def box30328_5_gram144_run0 : Option (Grid 12) := box30328_5_gram144_run0Rows.map Grid.ofRows
private theorem box30328_5_gram144_run0_eq : (box30328_5_gram143_left.bind (run row30328Orientation.signs 28 0x10a5a07272b1b271502171b072a0b170217072b571a5a172a072b052b271b071a0512170712072b571a5b0a5a172a072b27172a021707120)) = box30328_5_gram144_run0 := by decide +kernel

private theorem box30328_5_gram144_run : box30328_5_gram143_left.bind (run row30328Orientation.signs 28 0x10a5a07272b1b271502171b072a0b170217072b571a5a172a072b052b271b071a0512170712072b571a5b0a5a172a072b27172a021707120) = box30328_5_gram144_run0 :=
  box30328_5_gram144_run0_eq

def box30328_5_gram144 : Tree 12 := .close 28 0x10a5a07272b1b271502171b072a0b170217072b571a5a172a072b052b271b071a0512170712072b571a5b0a5a172a072b27172a021707120
private theorem box30328_5_gram144_checked : box30328_5_gram144.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram143_left = true :=
  Tree.checkToFrom_close_eq box30328_5_gram144_run (by decide +kernel)

private theorem box30328_5_gram145_run : box30328_5_gram143_right.bind (run row30328Orientation.signs 0 0x0) = box30328_5_gram143_right :=
  run_from_zero row30328Orientation.signs 0 box30328_5_gram143_right

private def box30328_5_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram143_right 0 0 5 7 (-136654405605973) false).map Grid.toRows)
private def box30328_5_gram145_left : Option (Grid 12) := box30328_5_gram145_leftRows.map Grid.ofRows
private theorem box30328_5_gram145_left_eq : splitChild? row30328Orientation.signs box30328_5_gram143_right 0 0 5 7 (-136654405605973) false = box30328_5_gram145_left := by decide +kernel

private def box30328_5_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram143_right 0 0 5 7 (-136654405605973) true).map Grid.toRows)
private def box30328_5_gram145_right : Option (Grid 12) := box30328_5_gram145_rightRows.map Grid.ofRows
private theorem box30328_5_gram145_right_eq : splitChild? row30328Orientation.signs box30328_5_gram143_right 0 0 5 7 (-136654405605973) true = box30328_5_gram145_right := by decide +kernel

private def box30328_5_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram145_left.bind (run row30328Orientation.signs 32 0x762172a061a9a1729172a051a1b071b072a0a670217072b571a597a2a0726072b052b271b071a051a1b072a02170712092a672b571a5a672a072b052a051a1b0b2a072a0a072b052b2a1b071a05172a02170712072b571a5a1b2a072b2a1a051217072b571a5b0a5a1b2b2a1ba75))).map Grid.toRows)
private def box30328_5_gram146_run0 : Option (Grid 12) := box30328_5_gram146_run0Rows.map Grid.ofRows
private theorem box30328_5_gram146_run0_eq : (box30328_5_gram145_left.bind (run row30328Orientation.signs 32 0x762172a061a9a1729172a051a1b071b072a0a670217072b571a597a2a0726072b052b271b071a051a1b072a02170712092a672b571a5a672a072b052a051a1b0b2a072a0a072b052b2a1b071a05172a02170712072b571a5a1b2a072b2a1a051217072b571a5b0a5a1b2b2a1ba75)) = box30328_5_gram146_run0 := by decide +kernel

private def box30328_5_gram146_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram146_run0.bind (run row30328Orientation.signs 23 0x762172a061a9a1729172a051a1b071b072a0a670217072b571a597a2a0726072b052b271b071a051a1b072a02170))).map Grid.toRows)
private def box30328_5_gram146_run32 : Option (Grid 12) := box30328_5_gram146_run32Rows.map Grid.ofRows
private theorem box30328_5_gram146_run32_eq : (box30328_5_gram146_run0.bind (run row30328Orientation.signs 23 0x762172a061a9a1729172a051a1b071b072a0a670217072b571a597a2a0726072b052b271b071a051a1b072a02170)) = box30328_5_gram146_run32 := by decide +kernel

private theorem box30328_5_gram146_run : box30328_5_gram145_left.bind (run row30328Orientation.signs 55 0x762172a061a9a1729172a051a1b071b072a0a670217072b571a597a2a0726072b052b271b071a051a1b072a02170712092a672b571a5a672a072b052a051a1b0b2a072a0a072b052b2a1b071a05172a02170712072b571a5a1b2a072b2a1a051217072b571a5b0a5a1b2b2a1ba75) = box30328_5_gram146_run32 :=
  run_from_eq row30328Orientation.signs 32 23 0x762172a061a9a1729172a051a1b071b072a0a670217072b571a597a2a0726072b052b271b071a051a1b072a02170712092a672b571a5a672a072b052a051a1b0b2a072a0a072b052b2a1b071a05172a02170712072b571a5a1b2a072b2a1a051217072b571a5b0a5a1b2b2a1ba75 box30328_5_gram146_run0_eq (box30328_5_gram146_run32_eq)

def box30328_5_gram146 : Tree 12 := .close 55 0x762172a061a9a1729172a051a1b071b072a0a670217072b571a597a2a0726072b052b271b071a051a1b072a02170712092a672b571a5a672a072b052a051a1b0b2a072a0a072b052b2a1b071a05172a02170712072b571a5a1b2a072b2a1a051217072b571a5b0a5a1b2b2a1ba75
private theorem box30328_5_gram146_checked : box30328_5_gram146.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram145_left = true :=
  Tree.checkToFrom_close_eq box30328_5_gram146_run (by decide +kernel)

private def box30328_5_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram145_right.bind (run row30328Orientation.signs 32 0x61a9a17291726172a6b071b072a0a670217072b571a597a26072b052b271a051a1b071b072a0b052b071b251a051a1b0217092a672b571a5a672a072a152b052b071b251a05172a02170712072b571a5a072a152b251a051217072b571a5a152b251217072b571a5b0a5ba75))).map Grid.toRows)
private def box30328_5_gram147_run0 : Option (Grid 12) := box30328_5_gram147_run0Rows.map Grid.ofRows
private theorem box30328_5_gram147_run0_eq : (box30328_5_gram145_right.bind (run row30328Orientation.signs 32 0x61a9a17291726172a6b071b072a0a670217072b571a597a26072b052b271a051a1b071b072a0b052b071b251a051a1b0217092a672b571a5a672a072a152b052b071b251a05172a02170712072b571a5a072a152b251a051217072b571a5a152b251217072b571a5b0a5ba75)) = box30328_5_gram147_run0 := by decide +kernel

private def box30328_5_gram147_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram147_run0.bind (run row30328Orientation.signs 22 0x61a9a17291726172a6b071b072a0a670217072b571a597a26072b052b271a051a1b071b072a0b052b071b251))).map Grid.toRows)
private def box30328_5_gram147_run32 : Option (Grid 12) := box30328_5_gram147_run32Rows.map Grid.ofRows
private theorem box30328_5_gram147_run32_eq : (box30328_5_gram147_run0.bind (run row30328Orientation.signs 22 0x61a9a17291726172a6b071b072a0a670217072b571a597a26072b052b271a051a1b071b072a0b052b071b251)) = box30328_5_gram147_run32 := by decide +kernel

private theorem box30328_5_gram147_run : box30328_5_gram145_right.bind (run row30328Orientation.signs 54 0x61a9a17291726172a6b071b072a0a670217072b571a597a26072b052b271a051a1b071b072a0b052b071b251a051a1b0217092a672b571a5a672a072a152b052b071b251a05172a02170712072b571a5a072a152b251a051217072b571a5a152b251217072b571a5b0a5ba75) = box30328_5_gram147_run32 :=
  run_from_eq row30328Orientation.signs 32 22 0x61a9a17291726172a6b071b072a0a670217072b571a597a26072b052b271a051a1b071b072a0b052b071b251a051a1b0217092a672b571a5a672a072a152b052b071b251a05172a02170712072b571a5a072a152b251a051217072b571a5a152b251217072b571a5b0a5ba75 box30328_5_gram147_run0_eq (box30328_5_gram147_run32_eq)

def box30328_5_gram147 : Tree 12 := .close 54 0x61a9a17291726172a6b071b072a0a670217072b571a597a26072b052b271a051a1b071b072a0b052b071b251a051a1b0217092a672b571a5a672a072a152b052b071b251a05172a02170712072b571a5a072a152b251a051217072b571a5a152b251217072b571a5b0a5ba75
private theorem box30328_5_gram147_checked : box30328_5_gram147.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram145_right = true :=
  Tree.checkToFrom_close_eq box30328_5_gram147_run (by decide +kernel)

def box30328_5_gram145 : Tree 12 := .split 0 0x0 5 7 (-136654405605973) box30328_5_gram146 box30328_5_gram147
private theorem box30328_5_gram145_checked : box30328_5_gram145.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram143_right = true :=
  Tree.checkToFrom_split_eq box30328_5_gram145_run box30328_5_gram145_left_eq box30328_5_gram145_right_eq box30328_5_gram146_checked box30328_5_gram147_checked

def box30328_5_gram143 : Tree 12 := .split 9 0x72a0a051612072b571a5a152a052b2512150 0 7 (39866347068118) box30328_5_gram144 box30328_5_gram145
private theorem box30328_5_gram143_checked : box30328_5_gram143.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram141_right = true :=
  Tree.checkToFrom_split_eq box30328_5_gram143_run box30328_5_gram143_left_eq box30328_5_gram143_right_eq box30328_5_gram144_checked box30328_5_gram145_checked

def box30328_5_gram141 : Tree 12 := .split 1 0xba75 0 5 (181320498889141) box30328_5_gram142 box30328_5_gram143
private theorem box30328_5_gram141_checked : box30328_5_gram141.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram127_right = true :=
  Tree.checkToFrom_split_eq box30328_5_gram141_run box30328_5_gram141_left_eq box30328_5_gram141_right_eq box30328_5_gram142_checked box30328_5_gram143_checked

def box30328_5_gram127 : Tree 12 := .split 0 0x0 5 7 (-159401667357086) box30328_5_gram128 box30328_5_gram141
theorem box30328_5_gram127_checked : box30328_5_gram127.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram126_left = true :=
  Tree.checkToFrom_split_eq box30328_5_gram127_run box30328_5_gram127_left_eq box30328_5_gram127_right_eq box30328_5_gram128_checked box30328_5_gram141_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
