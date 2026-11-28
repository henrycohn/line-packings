module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box02.Bounds

/-! # Gram checks for row 30328 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_2_gram129_run : box30328_2_gram128_left.bind (run row30328Orientation.signs 0 0x0) = box30328_2_gram128_left :=
  run_from_zero row30328Orientation.signs 0 box30328_2_gram128_left

private def box30328_2_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram128_left 0 0 5 7 (-158296614247601) false).map Grid.toRows)
private def box30328_2_gram129_left : Option (Grid 12) := box30328_2_gram129_leftRows.map Grid.ofRows
private theorem box30328_2_gram129_left_eq : splitChild? row30328Orientation.signs box30328_2_gram128_left 0 0 5 7 (-158296614247601) false = box30328_2_gram129_left := by decide +kernel

private def box30328_2_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram128_left 0 0 5 7 (-158296614247601) true).map Grid.toRows)
private def box30328_2_gram129_right : Option (Grid 12) := box30328_2_gram129_rightRows.map Grid.ofRows
private theorem box30328_2_gram129_right_eq : splitChild? row30328Orientation.signs box30328_2_gram128_left 0 0 5 7 (-158296614247601) true = box30328_2_gram129_right := by decide +kernel

private def box30328_2_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram129_left.bind (run row30328Orientation.signs 5 0x6120607272b5b2a5ba75))).map Grid.toRows)
private def box30328_2_gram130_run0 : Option (Grid 12) := box30328_2_gram130_run0Rows.map Grid.ofRows
private theorem box30328_2_gram130_run0_eq : (box30328_2_gram129_left.bind (run row30328Orientation.signs 5 0x6120607272b5b2a5ba75)) = box30328_2_gram130_run0 := by decide +kernel

private theorem box30328_2_gram130_run : box30328_2_gram129_left.bind (run row30328Orientation.signs 5 0x6120607272b5b2a5ba75) = box30328_2_gram130_run0 :=
  box30328_2_gram130_run0_eq

private def box30328_2_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram130_run0 0 0 0 5 (180634374152753) false).map Grid.toRows)
private def box30328_2_gram130_left : Option (Grid 12) := box30328_2_gram130_leftRows.map Grid.ofRows
private theorem box30328_2_gram130_left_eq : splitChild? row30328Orientation.signs box30328_2_gram130_run0 0 0 0 5 (180634374152753) false = box30328_2_gram130_left := by decide +kernel

private def box30328_2_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram130_run0 0 0 0 5 (180634374152753) true).map Grid.toRows)
private def box30328_2_gram130_right : Option (Grid 12) := box30328_2_gram130_rightRows.map Grid.ofRows
private theorem box30328_2_gram130_right_eq : splitChild? row30328Orientation.signs box30328_2_gram130_run0 0 0 0 5 (180634374152753) true = box30328_2_gram130_right := by decide +kernel

private def box30328_2_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram130_left.bind (run row30328Orientation.signs 7 0x72a0a051a0b571a5a1b2b0522150))).map Grid.toRows)
private def box30328_2_gram131_run0 : Option (Grid 12) := box30328_2_gram131_run0Rows.map Grid.ofRows
private theorem box30328_2_gram131_run0_eq : (box30328_2_gram130_left.bind (run row30328Orientation.signs 7 0x72a0a051a0b571a5a1b2b0522150)) = box30328_2_gram131_run0 := by decide +kernel

private theorem box30328_2_gram131_run : box30328_2_gram130_left.bind (run row30328Orientation.signs 7 0x72a0a051a0b571a5a1b2b0522150) = box30328_2_gram131_run0 :=
  box30328_2_gram131_run0_eq

private def box30328_2_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram131_run0 0 0 0 7 (38388397075799) false).map Grid.toRows)
private def box30328_2_gram131_left : Option (Grid 12) := box30328_2_gram131_leftRows.map Grid.ofRows
private theorem box30328_2_gram131_left_eq : splitChild? row30328Orientation.signs box30328_2_gram131_run0 0 0 0 7 (38388397075799) false = box30328_2_gram131_left := by decide +kernel

private def box30328_2_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram131_run0 0 0 0 7 (38388397075799) true).map Grid.toRows)
private def box30328_2_gram131_right : Option (Grid 12) := box30328_2_gram131_rightRows.map Grid.ofRows
private theorem box30328_2_gram131_right_eq : splitChild? row30328Orientation.signs box30328_2_gram131_run0 0 0 0 7 (38388397075799) true = box30328_2_gram131_right := by decide +kernel

private def box30328_2_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram131_left.bind (run row30328Orientation.signs 20 0xa072a2b172b1a0b1b07171b072a0ba70b170a1702170712072b571a5a172a072b052b27172a07120))).map Grid.toRows)
private def box30328_2_gram132_run0 : Option (Grid 12) := box30328_2_gram132_run0Rows.map Grid.ofRows
private theorem box30328_2_gram132_run0_eq : (box30328_2_gram131_left.bind (run row30328Orientation.signs 20 0xa072a2b172b1a0b1b07171b072a0ba70b170a1702170712072b571a5a172a072b052b27172a07120)) = box30328_2_gram132_run0 := by decide +kernel

private theorem box30328_2_gram132_run : box30328_2_gram131_left.bind (run row30328Orientation.signs 20 0xa072a2b172b1a0b1b07171b072a0ba70b170a1702170712072b571a5a172a072b052b27172a07120) = box30328_2_gram132_run0 :=
  box30328_2_gram132_run0_eq

def box30328_2_gram132 : Tree 12 := .close 20 0xa072a2b172b1a0b1b07171b072a0ba70b170a1702170712072b571a5a172a072b052b27172a07120
private theorem box30328_2_gram132_checked : box30328_2_gram132.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram131_left = true :=
  Tree.checkToFrom_close_eq box30328_2_gram132_run (by decide +kernel)

private theorem box30328_2_gram133_run : box30328_2_gram131_right.bind (run row30328Orientation.signs 0 0x0) = box30328_2_gram131_right :=
  run_from_zero row30328Orientation.signs 0 box30328_2_gram131_right

private def box30328_2_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram131_right 0 0 5 7 (-181319325623257) false).map Grid.toRows)
private def box30328_2_gram133_left : Option (Grid 12) := box30328_2_gram133_leftRows.map Grid.ofRows
private theorem box30328_2_gram133_left_eq : splitChild? row30328Orientation.signs box30328_2_gram131_right 0 0 5 7 (-181319325623257) false = box30328_2_gram133_left := by decide +kernel

private def box30328_2_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram131_right 0 0 5 7 (-181319325623257) true).map Grid.toRows)
private def box30328_2_gram133_right : Option (Grid 12) := box30328_2_gram133_rightRows.map Grid.ofRows
private theorem box30328_2_gram133_right_eq : splitChild? row30328Orientation.signs box30328_2_gram131_right 0 0 5 7 (-181319325623257) true = box30328_2_gram133_right := by decide +kernel

private def box30328_2_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram133_left.bind (run row30328Orientation.signs 32 0x7196917697a291726172a2b176b0a1b071b0b2a072a0ba70a270b170217021ba92a672b597a2a672a172a0726072b052b271b071a051ba21a1b071b072a0a670b170217092a672b571a5a672a172a0726072b052b271b071a051712021ba72b5a1b5b2a571a5b0a5ba75))).map Grid.toRows)
private def box30328_2_gram134_run0 : Option (Grid 12) := box30328_2_gram134_run0Rows.map Grid.ofRows
private theorem box30328_2_gram134_run0_eq : (box30328_2_gram133_left.bind (run row30328Orientation.signs 32 0x7196917697a291726172a2b176b0a1b071b0b2a072a0ba70a270b170217021ba92a672b597a2a672a172a0726072b052b271b071a051ba21a1b071b072a0a670b170217092a672b571a5a672a172a0726072b052b271b071a051712021ba72b5a1b5b2a571a5b0a5ba75)) = box30328_2_gram134_run0 := by decide +kernel

private def box30328_2_gram134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram134_run0.bind (run row30328Orientation.signs 21 0x7196917697a291726172a2b176b0a1b071b0b2a072a0ba70a270b170217021ba92a672b597a2a672a172))).map Grid.toRows)
private def box30328_2_gram134_run32 : Option (Grid 12) := box30328_2_gram134_run32Rows.map Grid.ofRows
private theorem box30328_2_gram134_run32_eq : (box30328_2_gram134_run0.bind (run row30328Orientation.signs 21 0x7196917697a291726172a2b176b0a1b071b0b2a072a0ba70a270b170217021ba92a672b597a2a672a172)) = box30328_2_gram134_run32 := by decide +kernel

private theorem box30328_2_gram134_run : box30328_2_gram133_left.bind (run row30328Orientation.signs 53 0x7196917697a291726172a2b176b0a1b071b0b2a072a0ba70a270b170217021ba92a672b597a2a672a172a0726072b052b271b071a051ba21a1b071b072a0a670b170217092a672b571a5a672a172a0726072b052b271b071a051712021ba72b5a1b5b2a571a5b0a5ba75) = box30328_2_gram134_run32 :=
  run_from_eq row30328Orientation.signs 32 21 0x7196917697a291726172a2b176b0a1b071b0b2a072a0ba70a270b170217021ba92a672b597a2a672a172a0726072b052b271b071a051ba21a1b071b072a0a670b170217092a672b571a5a672a172a0726072b052b271b071a051712021ba72b5a1b5b2a571a5b0a5ba75 box30328_2_gram134_run0_eq (box30328_2_gram134_run32_eq)

def box30328_2_gram134 : Tree 12 := .close 53 0x7196917697a291726172a2b176b0a1b071b0b2a072a0ba70a270b170217021ba92a672b597a2a672a172a0726072b052b271b071a051ba21a1b071b072a0a670b170217092a672b571a5a672a172a0726072b052b271b071a051712021ba72b5a1b5b2a571a5b0a5ba75
private theorem box30328_2_gram134_checked : box30328_2_gram134.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram133_left = true :=
  Tree.checkToFrom_close_eq box30328_2_gram134_run (by decide +kernel)

private def box30328_2_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram133_right.bind (run row30328Orientation.signs 27 0x20a7a2b572b172a1b271a051ba21a1b071b0b1702170721072b571a5a172a072b052b271b071a051712072b5a1b5b2a571a5b0a5ba75))).map Grid.toRows)
private def box30328_2_gram135_run0 : Option (Grid 12) := box30328_2_gram135_run0Rows.map Grid.ofRows
private theorem box30328_2_gram135_run0_eq : (box30328_2_gram133_right.bind (run row30328Orientation.signs 27 0x20a7a2b572b172a1b271a051ba21a1b071b0b1702170721072b571a5a172a072b052b271b071a051712072b5a1b5b2a571a5b0a5ba75)) = box30328_2_gram135_run0 := by decide +kernel

private theorem box30328_2_gram135_run : box30328_2_gram133_right.bind (run row30328Orientation.signs 27 0x20a7a2b572b172a1b271a051ba21a1b071b0b1702170721072b571a5a172a072b052b271b071a051712072b5a1b5b2a571a5b0a5ba75) = box30328_2_gram135_run0 :=
  box30328_2_gram135_run0_eq

def box30328_2_gram135 : Tree 12 := .close 27 0x20a7a2b572b172a1b271a051ba21a1b071b0b1702170721072b571a5a172a072b052b271b071a051712072b5a1b5b2a571a5b0a5ba75
private theorem box30328_2_gram135_checked : box30328_2_gram135.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram133_right = true :=
  Tree.checkToFrom_close_eq box30328_2_gram135_run (by decide +kernel)

def box30328_2_gram133 : Tree 12 := .split 0 0x0 5 7 (-181319325623257) box30328_2_gram134 box30328_2_gram135
private theorem box30328_2_gram133_checked : box30328_2_gram133.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram131_right = true :=
  Tree.checkToFrom_split_eq box30328_2_gram133_run box30328_2_gram133_left_eq box30328_2_gram133_right_eq box30328_2_gram134_checked box30328_2_gram135_checked

def box30328_2_gram131 : Tree 12 := .split 7 0x72a0a051a0b571a5a1b2b0522150 0 7 (38388397075799) box30328_2_gram132 box30328_2_gram133
private theorem box30328_2_gram131_checked : box30328_2_gram131.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram130_left = true :=
  Tree.checkToFrom_split_eq box30328_2_gram131_run box30328_2_gram131_left_eq box30328_2_gram131_right_eq box30328_2_gram132_checked box30328_2_gram133_checked

private def box30328_2_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram130_right.bind (run row30328Orientation.signs 12 0xa05172b5a0b571a5b0a5a1b2b052b2a1a051ba21a1b22150))).map Grid.toRows)
private def box30328_2_gram136_run0 : Option (Grid 12) := box30328_2_gram136_run0Rows.map Grid.ofRows
private theorem box30328_2_gram136_run0_eq : (box30328_2_gram130_right.bind (run row30328Orientation.signs 12 0xa05172b5a0b571a5b0a5a1b2b052b2a1a051ba21a1b22150)) = box30328_2_gram136_run0 := by decide +kernel

private theorem box30328_2_gram136_run : box30328_2_gram130_right.bind (run row30328Orientation.signs 12 0xa05172b5a0b571a5b0a5a1b2b052b2a1a051ba21a1b22150) = box30328_2_gram136_run0 :=
  box30328_2_gram136_run0_eq

private def box30328_2_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram136_run0 0 0 0 7 (38388397075799) false).map Grid.toRows)
private def box30328_2_gram136_left : Option (Grid 12) := box30328_2_gram136_leftRows.map Grid.ofRows
private theorem box30328_2_gram136_left_eq : splitChild? row30328Orientation.signs box30328_2_gram136_run0 0 0 0 7 (38388397075799) false = box30328_2_gram136_left := by decide +kernel

private def box30328_2_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram136_run0 0 0 0 7 (38388397075799) true).map Grid.toRows)
private def box30328_2_gram136_right : Option (Grid 12) := box30328_2_gram136_rightRows.map Grid.ofRows
private theorem box30328_2_gram136_right_eq : splitChild? row30328Orientation.signs box30328_2_gram136_run0 0 0 0 7 (38388397075799) true = box30328_2_gram136_right := by decide +kernel

private def box30328_2_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram136_left.bind (run row30328Orientation.signs 32 0x61a9a672a17291726172a2b172b1b271a1b071b072a0ba70a670b170217092a672b597a271a26072b052b271b071a051a1b072a0a67021707120b0a792a672b571a5a072b052b271a051ba21a1b072a0a670712072b571a5b0a5a072b052b271a051a1b072a0712072b571a5b0a5b062b2a1a051a1b0a072607272a0))).map Grid.toRows)
private def box30328_2_gram137_run0 : Option (Grid 12) := box30328_2_gram137_run0Rows.map Grid.ofRows
private theorem box30328_2_gram137_run0_eq : (box30328_2_gram136_left.bind (run row30328Orientation.signs 32 0x61a9a672a17291726172a2b172b1b271a1b071b072a0ba70a670b170217092a672b597a271a26072b052b271b071a051a1b072a0a67021707120b0a792a672b571a5a072b052b271a051ba21a1b072a0a670712072b571a5b0a5a072b052b271a051a1b072a0712072b571a5b0a5b062b2a1a051a1b0a072607272a0)) = box30328_2_gram137_run0 := by decide +kernel

private def box30328_2_gram137_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram137_run0.bind (run row30328Orientation.signs 30 0x61a9a672a17291726172a2b172b1b271a1b071b072a0ba70a670b170217092a672b597a271a26072b052b271b071a051a1b072a0a67021707120b0a7))).map Grid.toRows)
private def box30328_2_gram137_run32 : Option (Grid 12) := box30328_2_gram137_run32Rows.map Grid.ofRows
private theorem box30328_2_gram137_run32_eq : (box30328_2_gram137_run0.bind (run row30328Orientation.signs 30 0x61a9a672a17291726172a2b172b1b271a1b071b072a0ba70a670b170217092a672b597a271a26072b052b271b071a051a1b072a0a67021707120b0a7)) = box30328_2_gram137_run32 := by decide +kernel

private theorem box30328_2_gram137_run : box30328_2_gram136_left.bind (run row30328Orientation.signs 62 0x61a9a672a17291726172a2b172b1b271a1b071b072a0ba70a670b170217092a672b597a271a26072b052b271b071a051a1b072a0a67021707120b0a792a672b571a5a072b052b271a051ba21a1b072a0a670712072b571a5b0a5a072b052b271a051a1b072a0712072b571a5b0a5b062b2a1a051a1b0a072607272a0) = box30328_2_gram137_run32 :=
  run_from_eq row30328Orientation.signs 32 30 0x61a9a672a17291726172a2b172b1b271a1b071b072a0ba70a670b170217092a672b597a271a26072b052b271b071a051a1b072a0a67021707120b0a792a672b571a5a072b052b271a051ba21a1b072a0a670712072b571a5b0a5a072b052b271a051a1b072a0712072b571a5b0a5b062b2a1a051a1b0a072607272a0 box30328_2_gram137_run0_eq (box30328_2_gram137_run32_eq)

def box30328_2_gram137 : Tree 12 := .close 62 0x61a9a672a17291726172a2b172b1b271a1b071b072a0ba70a670b170217092a672b597a271a26072b052b271b071a051a1b072a0a67021707120b0a792a672b571a5a072b052b271a051ba21a1b072a0a670712072b571a5b0a5a072b052b271a051a1b072a0712072b571a5b0a5b062b2a1a051a1b0a072607272a0
private theorem box30328_2_gram137_checked : box30328_2_gram137.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram136_left = true :=
  Tree.checkToFrom_close_eq box30328_2_gram137_run (by decide +kernel)

private theorem box30328_2_gram138_run : box30328_2_gram136_right.bind (run row30328Orientation.signs 0 0x0) = box30328_2_gram136_right :=
  run_from_zero row30328Orientation.signs 0 box30328_2_gram136_right

private def box30328_2_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram136_right 0 0 5 7 (-181319325623257) false).map Grid.toRows)
private def box30328_2_gram138_left : Option (Grid 12) := box30328_2_gram138_leftRows.map Grid.ofRows
private theorem box30328_2_gram138_left_eq : splitChild? row30328Orientation.signs box30328_2_gram136_right 0 0 5 7 (-181319325623257) false = box30328_2_gram138_left := by decide +kernel

private def box30328_2_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram136_right 0 0 5 7 (-181319325623257) true).map Grid.toRows)
private def box30328_2_gram138_right : Option (Grid 12) := box30328_2_gram138_rightRows.map Grid.ofRows
private theorem box30328_2_gram138_right_eq : splitChild? row30328Orientation.signs box30328_2_gram136_right 0 0 5 7 (-181319325623257) true = box30328_2_gram138_right := by decide +kernel

private def box30328_2_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram138_left.bind (run row30328Orientation.signs 32 0x107570a2a2b1a0b17261762176b0a1b072a0ba70b17061a9a0b571a2b0a2a672917261726072a2b172b1a0b1b071a6b0a1b071b0b2a071a597a2b1a2b0a2a172a0726072a2b1a0b1b271b071ba21a1b07120721021ba92a672b5a0b571a5b0a5ba75a672a172b05272b1b27172507150))).map Grid.toRows)
private def box30328_2_gram139_run0 : Option (Grid 12) := box30328_2_gram139_run0Rows.map Grid.ofRows
private theorem box30328_2_gram139_run0_eq : (box30328_2_gram138_left.bind (run row30328Orientation.signs 32 0x107570a2a2b1a0b17261762176b0a1b072a0ba70b17061a9a0b571a2b0a2a672917261726072a2b172b1a0b1b071a6b0a1b071b0b2a071a597a2b1a2b0a2a172a0726072a2b1a0b1b271b071ba21a1b07120721021ba92a672b5a0b571a5b0a5ba75a672a172b05272b1b27172507150)) = box30328_2_gram139_run0 := by decide +kernel

private def box30328_2_gram139_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram139_run0.bind (run row30328Orientation.signs 24 0x107570a2a2b1a0b17261762176b0a1b072a0ba70b17061a9a0b571a2b0a2a672917261726072a2b172b1a0b1b071a6b0))).map Grid.toRows)
private def box30328_2_gram139_run32 : Option (Grid 12) := box30328_2_gram139_run32Rows.map Grid.ofRows
private theorem box30328_2_gram139_run32_eq : (box30328_2_gram139_run0.bind (run row30328Orientation.signs 24 0x107570a2a2b1a0b17261762176b0a1b072a0ba70b17061a9a0b571a2b0a2a672917261726072a2b172b1a0b1b071a6b0)) = box30328_2_gram139_run32 := by decide +kernel

private theorem box30328_2_gram139_run : box30328_2_gram138_left.bind (run row30328Orientation.signs 56 0x107570a2a2b1a0b17261762176b0a1b072a0ba70b17061a9a0b571a2b0a2a672917261726072a2b172b1a0b1b071a6b0a1b071b0b2a071a597a2b1a2b0a2a172a0726072a2b1a0b1b271b071ba21a1b07120721021ba92a672b5a0b571a5b0a5ba75a672a172b05272b1b27172507150) = box30328_2_gram139_run32 :=
  run_from_eq row30328Orientation.signs 32 24 0x107570a2a2b1a0b17261762176b0a1b072a0ba70b17061a9a0b571a2b0a2a672917261726072a2b172b1a0b1b071a6b0a1b071b0b2a071a597a2b1a2b0a2a172a0726072a2b1a0b1b271b071ba21a1b07120721021ba92a672b5a0b571a5b0a5ba75a672a172b05272b1b27172507150 box30328_2_gram139_run0_eq (box30328_2_gram139_run32_eq)

def box30328_2_gram139 : Tree 12 := .close 56 0x107570a2a2b1a0b17261762176b0a1b072a0ba70b17061a9a0b571a2b0a2a672917261726072a2b172b1a0b1b071a6b0a1b071b0b2a071a597a2b1a2b0a2a172a0726072a2b1a0b1b271b071ba21a1b07120721021ba92a672b5a0b571a5b0a5ba75a672a172b05272b1b27172507150
private theorem box30328_2_gram139_checked : box30328_2_gram139.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram138_left = true :=
  Tree.checkToFrom_close_eq box30328_2_gram139_run (by decide +kernel)

private def box30328_2_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram138_right.bind (run row30328Orientation.signs 32 0x61a9a6729172a6b0a1b071b0617097a26172a0726072b052b271b071a051a1b07120721021ba92a672b571a5a672a172a072b052b271b0717120721021ba72b5b2a571a5ba75))).map Grid.toRows)
private def box30328_2_gram140_run0 : Option (Grid 12) := box30328_2_gram140_run0Rows.map Grid.ofRows
private theorem box30328_2_gram140_run0_eq : (box30328_2_gram138_right.bind (run row30328Orientation.signs 32 0x61a9a6729172a6b0a1b071b0617097a26172a0726072b052b271b071a051a1b07120721021ba92a672b571a5a672a172a072b052b271b0717120721021ba72b5b2a571a5ba75)) = box30328_2_gram140_run0 := by decide +kernel

private def box30328_2_gram140_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram140_run0.bind (run row30328Orientation.signs 3 0x61a9a6729172))).map Grid.toRows)
private def box30328_2_gram140_run32 : Option (Grid 12) := box30328_2_gram140_run32Rows.map Grid.ofRows
private theorem box30328_2_gram140_run32_eq : (box30328_2_gram140_run0.bind (run row30328Orientation.signs 3 0x61a9a6729172)) = box30328_2_gram140_run32 := by decide +kernel

private theorem box30328_2_gram140_run : box30328_2_gram138_right.bind (run row30328Orientation.signs 35 0x61a9a6729172a6b0a1b071b0617097a26172a0726072b052b271b071a051a1b07120721021ba92a672b571a5a672a172a072b052b271b0717120721021ba72b5b2a571a5ba75) = box30328_2_gram140_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0x61a9a6729172a6b0a1b071b0617097a26172a0726072b052b271b071a051a1b07120721021ba92a672b571a5a672a172a072b052b271b0717120721021ba72b5b2a571a5ba75 box30328_2_gram140_run0_eq (box30328_2_gram140_run32_eq)

def box30328_2_gram140 : Tree 12 := .close 35 0x61a9a6729172a6b0a1b071b0617097a26172a0726072b052b271b071a051a1b07120721021ba92a672b571a5a672a172a072b052b271b0717120721021ba72b5b2a571a5ba75
private theorem box30328_2_gram140_checked : box30328_2_gram140.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram138_right = true :=
  Tree.checkToFrom_close_eq box30328_2_gram140_run (by decide +kernel)

def box30328_2_gram138 : Tree 12 := .split 0 0x0 5 7 (-181319325623257) box30328_2_gram139 box30328_2_gram140
private theorem box30328_2_gram138_checked : box30328_2_gram138.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram136_right = true :=
  Tree.checkToFrom_split_eq box30328_2_gram138_run box30328_2_gram138_left_eq box30328_2_gram138_right_eq box30328_2_gram139_checked box30328_2_gram140_checked

def box30328_2_gram136 : Tree 12 := .split 12 0xa05172b5a0b571a5b0a5a1b2b052b2a1a051ba21a1b22150 0 7 (38388397075799) box30328_2_gram137 box30328_2_gram138
private theorem box30328_2_gram136_checked : box30328_2_gram136.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram130_right = true :=
  Tree.checkToFrom_split_eq box30328_2_gram136_run box30328_2_gram136_left_eq box30328_2_gram136_right_eq box30328_2_gram137_checked box30328_2_gram138_checked

def box30328_2_gram130 : Tree 12 := .split 5 0x6120607272b5b2a5ba75 0 5 (180634374152753) box30328_2_gram131 box30328_2_gram136
private theorem box30328_2_gram130_checked : box30328_2_gram130.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram129_left = true :=
  Tree.checkToFrom_split_eq box30328_2_gram130_run box30328_2_gram130_left_eq box30328_2_gram130_right_eq box30328_2_gram131_checked box30328_2_gram136_checked

private def box30328_2_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram129_right.bind (run row30328Orientation.signs 2 0x72a5ba75))).map Grid.toRows)
private def box30328_2_gram141_run0 : Option (Grid 12) := box30328_2_gram141_run0Rows.map Grid.ofRows
private theorem box30328_2_gram141_run0_eq : (box30328_2_gram129_right.bind (run row30328Orientation.signs 2 0x72a5ba75)) = box30328_2_gram141_run0 := by decide +kernel

private theorem box30328_2_gram141_run : box30328_2_gram129_right.bind (run row30328Orientation.signs 2 0x72a5ba75) = box30328_2_gram141_run0 :=
  box30328_2_gram141_run0_eq

private def box30328_2_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram141_run0 0 0 0 5 (180634374152753) false).map Grid.toRows)
private def box30328_2_gram141_left : Option (Grid 12) := box30328_2_gram141_leftRows.map Grid.ofRows
private theorem box30328_2_gram141_left_eq : splitChild? row30328Orientation.signs box30328_2_gram141_run0 0 0 0 5 (180634374152753) false = box30328_2_gram141_left := by decide +kernel

private def box30328_2_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram141_run0 0 0 0 5 (180634374152753) true).map Grid.toRows)
private def box30328_2_gram141_right : Option (Grid 12) := box30328_2_gram141_rightRows.map Grid.ofRows
private theorem box30328_2_gram141_right_eq : splitChild? row30328Orientation.signs box30328_2_gram141_run0 0 0 0 5 (180634374152753) true = box30328_2_gram141_right := by decide +kernel

private def box30328_2_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram141_left.bind (run row30328Orientation.signs 23 0x705171b0b170b0a771a5a172b052b271a0517120721072b571a5a172b27172a0a051712072b571a5a152b2512150))).map Grid.toRows)
private def box30328_2_gram142_run0 : Option (Grid 12) := box30328_2_gram142_run0Rows.map Grid.ofRows
private theorem box30328_2_gram142_run0_eq : (box30328_2_gram141_left.bind (run row30328Orientation.signs 23 0x705171b0b170b0a771a5a172b052b271a0517120721072b571a5a172b27172a0a051712072b571a5a152b2512150)) = box30328_2_gram142_run0 := by decide +kernel

private theorem box30328_2_gram142_run : box30328_2_gram141_left.bind (run row30328Orientation.signs 23 0x705171b0b170b0a771a5a172b052b271a0517120721072b571a5a172b27172a0a051712072b571a5a152b2512150) = box30328_2_gram142_run0 :=
  box30328_2_gram142_run0_eq

def box30328_2_gram142 : Tree 12 := .close 23 0x705171b0b170b0a771a5a172b052b271a0517120721072b571a5a172b27172a0a051712072b571a5a152b2512150
private theorem box30328_2_gram142_checked : box30328_2_gram142.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram141_left = true :=
  Tree.checkToFrom_close_eq box30328_2_gram142_run (by decide +kernel)

private def box30328_2_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram141_right.bind (run row30328Orientation.signs 9 0xa07272a0a051612072b571a5a152b2512150))).map Grid.toRows)
private def box30328_2_gram143_run0 : Option (Grid 12) := box30328_2_gram143_run0Rows.map Grid.ofRows
private theorem box30328_2_gram143_run0_eq : (box30328_2_gram141_right.bind (run row30328Orientation.signs 9 0xa07272a0a051612072b571a5a152b2512150)) = box30328_2_gram143_run0 := by decide +kernel

private theorem box30328_2_gram143_run : box30328_2_gram141_right.bind (run row30328Orientation.signs 9 0xa07272a0a051612072b571a5a152b2512150) = box30328_2_gram143_run0 :=
  box30328_2_gram143_run0_eq

private def box30328_2_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram143_run0 0 0 0 7 (38388397075799) false).map Grid.toRows)
private def box30328_2_gram143_left : Option (Grid 12) := box30328_2_gram143_leftRows.map Grid.ofRows
private theorem box30328_2_gram143_left_eq : splitChild? row30328Orientation.signs box30328_2_gram143_run0 0 0 0 7 (38388397075799) false = box30328_2_gram143_left := by decide +kernel

private def box30328_2_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram143_run0 0 0 0 7 (38388397075799) true).map Grid.toRows)
private def box30328_2_gram143_right : Option (Grid 12) := box30328_2_gram143_rightRows.map Grid.ofRows
private theorem box30328_2_gram143_right_eq : splitChild? row30328Orientation.signs box30328_2_gram143_run0 0 0 0 7 (38388397075799) true = box30328_2_gram143_right := by decide +kernel

private def box30328_2_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram143_left.bind (run row30328Orientation.signs 19 0x10a5a172a07272b1502171b021707120721072b571a5b0a5a172a072b052b27172a021707120))).map Grid.toRows)
private def box30328_2_gram144_run0 : Option (Grid 12) := box30328_2_gram144_run0Rows.map Grid.ofRows
private theorem box30328_2_gram144_run0_eq : (box30328_2_gram143_left.bind (run row30328Orientation.signs 19 0x10a5a172a07272b1502171b021707120721072b571a5b0a5a172a072b052b27172a021707120)) = box30328_2_gram144_run0 := by decide +kernel

private theorem box30328_2_gram144_run : box30328_2_gram143_left.bind (run row30328Orientation.signs 19 0x10a5a172a07272b1502171b021707120721072b571a5b0a5a172a072b052b27172a021707120) = box30328_2_gram144_run0 :=
  box30328_2_gram144_run0_eq

def box30328_2_gram144 : Tree 12 := .close 19 0x10a5a172a07272b1502171b021707120721072b571a5b0a5a172a072b052b27172a021707120
private theorem box30328_2_gram144_checked : box30328_2_gram144.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram143_left = true :=
  Tree.checkToFrom_close_eq box30328_2_gram144_run (by decide +kernel)

private theorem box30328_2_gram145_run : box30328_2_gram143_right.bind (run row30328Orientation.signs 0 0x0) = box30328_2_gram143_right :=
  run_from_zero row30328Orientation.signs 0 box30328_2_gram143_right

private def box30328_2_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram143_right 0 0 5 7 (-135273902871945) false).map Grid.toRows)
private def box30328_2_gram145_left : Option (Grid 12) := box30328_2_gram145_leftRows.map Grid.ofRows
private theorem box30328_2_gram145_left_eq : splitChild? row30328Orientation.signs box30328_2_gram143_right 0 0 5 7 (-135273902871945) false = box30328_2_gram145_left := by decide +kernel

private def box30328_2_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram143_right 0 0 5 7 (-135273902871945) true).map Grid.toRows)
private def box30328_2_gram145_right : Option (Grid 12) := box30328_2_gram145_rightRows.map Grid.ofRows
private theorem box30328_2_gram145_right_eq : splitChild? row30328Orientation.signs box30328_2_gram143_right 0 0 5 7 (-135273902871945) true = box30328_2_gram145_right := by decide +kernel

private def box30328_2_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram145_left.bind (run row30328Orientation.signs 32 0x61a9a1729172617271b072a0a670217072b571a597a2a6726072b052b071a051a1b0b2a092a672b571a5a672a172a072b052b271b071a05172a0217071a5a1b2a0512170712072b571a5a1b2b2a1b0a5ba75))).map Grid.toRows)
private def box30328_2_gram146_run0 : Option (Grid 12) := box30328_2_gram146_run0Rows.map Grid.ofRows
private theorem box30328_2_gram146_run0_eq : (box30328_2_gram145_left.bind (run row30328Orientation.signs 32 0x61a9a1729172617271b072a0a670217072b571a597a2a6726072b052b071a051a1b0b2a092a672b571a5a672a172a072b052b271b071a05172a0217071a5a1b2a0512170712072b571a5a1b2b2a1b0a5ba75)) = box30328_2_gram146_run0 := by decide +kernel

private def box30328_2_gram146_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram146_run0.bind (run row30328Orientation.signs 9 0x61a9a1729172617271b072a0a670217072b5))).map Grid.toRows)
private def box30328_2_gram146_run32 : Option (Grid 12) := box30328_2_gram146_run32Rows.map Grid.ofRows
private theorem box30328_2_gram146_run32_eq : (box30328_2_gram146_run0.bind (run row30328Orientation.signs 9 0x61a9a1729172617271b072a0a670217072b5)) = box30328_2_gram146_run32 := by decide +kernel

private theorem box30328_2_gram146_run : box30328_2_gram145_left.bind (run row30328Orientation.signs 41 0x61a9a1729172617271b072a0a670217072b571a597a2a6726072b052b071a051a1b0b2a092a672b571a5a672a172a072b052b271b071a05172a0217071a5a1b2a0512170712072b571a5a1b2b2a1b0a5ba75) = box30328_2_gram146_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x61a9a1729172617271b072a0a670217072b571a597a2a6726072b052b071a051a1b0b2a092a672b571a5a672a172a072b052b271b071a05172a0217071a5a1b2a0512170712072b571a5a1b2b2a1b0a5ba75 box30328_2_gram146_run0_eq (box30328_2_gram146_run32_eq)

def box30328_2_gram146 : Tree 12 := .close 41 0x61a9a1729172617271b072a0a670217072b571a597a2a6726072b052b071a051a1b0b2a092a672b571a5a672a172a072b052b271b071a05172a0217071a5a1b2a0512170712072b571a5a1b2b2a1b0a5ba75
private theorem box30328_2_gram146_checked : box30328_2_gram146.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram145_left = true :=
  Tree.checkToFrom_close_eq box30328_2_gram146_run (by decide +kernel)

private def box30328_2_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram145_right.bind (run row30328Orientation.signs 17 0x502121707250715072b571a5a152b251217072b571a5a152b2512170712072b571a5))).map Grid.toRows)
private def box30328_2_gram147_run0 : Option (Grid 12) := box30328_2_gram147_run0Rows.map Grid.ofRows
private theorem box30328_2_gram147_run0_eq : (box30328_2_gram145_right.bind (run row30328Orientation.signs 17 0x502121707250715072b571a5a152b251217072b571a5a152b2512170712072b571a5)) = box30328_2_gram147_run0 := by decide +kernel

private theorem box30328_2_gram147_run : box30328_2_gram145_right.bind (run row30328Orientation.signs 17 0x502121707250715072b571a5a152b251217072b571a5a152b2512170712072b571a5) = box30328_2_gram147_run0 :=
  box30328_2_gram147_run0_eq

def box30328_2_gram147 : Tree 12 := .close 17 0x502121707250715072b571a5a152b251217072b571a5a152b2512170712072b571a5
private theorem box30328_2_gram147_checked : box30328_2_gram147.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram145_right = true :=
  Tree.checkToFrom_close_eq box30328_2_gram147_run (by decide +kernel)

def box30328_2_gram145 : Tree 12 := .split 0 0x0 5 7 (-135273902871945) box30328_2_gram146 box30328_2_gram147
private theorem box30328_2_gram145_checked : box30328_2_gram145.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram143_right = true :=
  Tree.checkToFrom_split_eq box30328_2_gram145_run box30328_2_gram145_left_eq box30328_2_gram145_right_eq box30328_2_gram146_checked box30328_2_gram147_checked

def box30328_2_gram143 : Tree 12 := .split 9 0xa07272a0a051612072b571a5a152b2512150 0 7 (38388397075799) box30328_2_gram144 box30328_2_gram145
private theorem box30328_2_gram143_checked : box30328_2_gram143.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram141_right = true :=
  Tree.checkToFrom_split_eq box30328_2_gram143_run box30328_2_gram143_left_eq box30328_2_gram143_right_eq box30328_2_gram144_checked box30328_2_gram145_checked

def box30328_2_gram141 : Tree 12 := .split 2 0x72a5ba75 0 5 (180634374152753) box30328_2_gram142 box30328_2_gram143
private theorem box30328_2_gram141_checked : box30328_2_gram141.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram129_right = true :=
  Tree.checkToFrom_split_eq box30328_2_gram141_run box30328_2_gram141_left_eq box30328_2_gram141_right_eq box30328_2_gram142_checked box30328_2_gram143_checked

def box30328_2_gram129 : Tree 12 := .split 0 0x0 5 7 (-158296614247601) box30328_2_gram130 box30328_2_gram141
theorem box30328_2_gram129_checked : box30328_2_gram129.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram128_left = true :=
  Tree.checkToFrom_split_eq box30328_2_gram129_run box30328_2_gram129_left_eq box30328_2_gram129_right_eq box30328_2_gram130_checked box30328_2_gram141_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
