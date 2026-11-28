module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box10.Bounds

/-! # Gram checks for row 30328 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_10_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram95_right.bind (run row30328Orientation.signs 2 0xa1b5ba75))).map Grid.toRows)
private def box30328_10_gram129_run0 : Option (Grid 12) := box30328_10_gram129_run0Rows.map Grid.ofRows
private theorem box30328_10_gram129_run0_eq : (box30328_10_gram95_right.bind (run row30328Orientation.signs 2 0xa1b5ba75)) = box30328_10_gram129_run0 := by decide +kernel

private theorem box30328_10_gram129_run : box30328_10_gram95_right.bind (run row30328Orientation.signs 2 0xa1b5ba75) = box30328_10_gram129_run0 :=
  box30328_10_gram129_run0_eq

private def box30328_10_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram129_run0 0 0 0 5 (135756195730783) false).map Grid.toRows)
private def box30328_10_gram129_left : Option (Grid 12) := box30328_10_gram129_leftRows.map Grid.ofRows
private theorem box30328_10_gram129_left_eq : splitChild? row30328Orientation.signs box30328_10_gram129_run0 0 0 0 5 (135756195730783) false = box30328_10_gram129_left := by decide +kernel

private def box30328_10_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram129_run0 0 0 0 5 (135756195730783) true).map Grid.toRows)
private def box30328_10_gram129_right : Option (Grid 12) := box30328_10_gram129_rightRows.map Grid.ofRows
private theorem box30328_10_gram129_right_eq : splitChild? row30328Orientation.signs box30328_10_gram129_run0 0 0 0 5 (135756195730783) true = box30328_10_gram129_right := by decide +kernel

private def box30328_10_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram129_left.bind (run row30328Orientation.signs 3 0xb052a0512150))).map Grid.toRows)
private def box30328_10_gram130_run0 : Option (Grid 12) := box30328_10_gram130_run0Rows.map Grid.ofRows
private theorem box30328_10_gram130_run0_eq : (box30328_10_gram129_left.bind (run row30328Orientation.signs 3 0xb052a0512150)) = box30328_10_gram130_run0 := by decide +kernel

private theorem box30328_10_gram130_run : box30328_10_gram129_left.bind (run row30328Orientation.signs 3 0xb052a0512150) = box30328_10_gram130_run0 :=
  box30328_10_gram130_run0_eq

private def box30328_10_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram130_run0 0 0 0 7 (89047139133544) false).map Grid.toRows)
private def box30328_10_gram130_left : Option (Grid 12) := box30328_10_gram130_leftRows.map Grid.ofRows
private theorem box30328_10_gram130_left_eq : splitChild? row30328Orientation.signs box30328_10_gram130_run0 0 0 0 7 (89047139133544) false = box30328_10_gram130_left := by decide +kernel

private def box30328_10_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram130_run0 0 0 0 7 (89047139133544) true).map Grid.toRows)
private def box30328_10_gram130_right : Option (Grid 12) := box30328_10_gram130_rightRows.map Grid.ofRows
private theorem box30328_10_gram130_right_eq : splitChild? row30328Orientation.signs box30328_10_gram130_run0 0 0 0 7 (89047139133544) true = box30328_10_gram130_right := by decide +kernel

private theorem box30328_10_gram131_run : box30328_10_gram130_left.bind (run row30328Orientation.signs 0 0x0) = box30328_10_gram130_left :=
  run_from_zero row30328Orientation.signs 0 box30328_10_gram130_left

private def box30328_10_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram130_left 0 0 5 7 (-139057128377980) false).map Grid.toRows)
private def box30328_10_gram131_left : Option (Grid 12) := box30328_10_gram131_leftRows.map Grid.ofRows
private theorem box30328_10_gram131_left_eq : splitChild? row30328Orientation.signs box30328_10_gram130_left 0 0 5 7 (-139057128377980) false = box30328_10_gram131_left := by decide +kernel

private def box30328_10_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram130_left 0 0 5 7 (-139057128377980) true).map Grid.toRows)
private def box30328_10_gram131_right : Option (Grid 12) := box30328_10_gram131_rightRows.map Grid.ofRows
private theorem box30328_10_gram131_right_eq : splitChild? row30328Orientation.signs box30328_10_gram130_left 0 0 5 7 (-139057128377980) true = box30328_10_gram131_right := by decide +kernel

private def box30328_10_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram131_left.bind (run row30328Orientation.signs 14 0x70a5a075a0727251a05172a07150712072b5a1b5a0b5b2a571a5ba75))).map Grid.toRows)
private def box30328_10_gram132_run0 : Option (Grid 12) := box30328_10_gram132_run0Rows.map Grid.ofRows
private theorem box30328_10_gram132_run0_eq : (box30328_10_gram131_left.bind (run row30328Orientation.signs 14 0x70a5a075a0727251a05172a07150712072b5a1b5a0b5b2a571a5ba75)) = box30328_10_gram132_run0 := by decide +kernel

private theorem box30328_10_gram132_run : box30328_10_gram131_left.bind (run row30328Orientation.signs 14 0x70a5a075a0727251a05172a07150712072b5a1b5a0b5b2a571a5ba75) = box30328_10_gram132_run0 :=
  box30328_10_gram132_run0_eq

def box30328_10_gram132 : Tree 12 := .close 14 0x70a5a075a0727251a05172a07150712072b5a1b5a0b5b2a571a5ba75
private theorem box30328_10_gram132_checked : box30328_10_gram132.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram131_left = true :=
  Tree.checkToFrom_close_eq box30328_10_gram132_run (by decide +kernel)

private def box30328_10_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram131_right.bind (run row30328Orientation.signs 12 0xa075a0727251a05170517150712072b5a1b5b2a571a5ba75))).map Grid.toRows)
private def box30328_10_gram133_run0 : Option (Grid 12) := box30328_10_gram133_run0Rows.map Grid.ofRows
private theorem box30328_10_gram133_run0_eq : (box30328_10_gram131_right.bind (run row30328Orientation.signs 12 0xa075a0727251a05170517150712072b5a1b5b2a571a5ba75)) = box30328_10_gram133_run0 := by decide +kernel

private theorem box30328_10_gram133_run : box30328_10_gram131_right.bind (run row30328Orientation.signs 12 0xa075a0727251a05170517150712072b5a1b5b2a571a5ba75) = box30328_10_gram133_run0 :=
  box30328_10_gram133_run0_eq

def box30328_10_gram133 : Tree 12 := .close 12 0xa075a0727251a05170517150712072b5a1b5b2a571a5ba75
private theorem box30328_10_gram133_checked : box30328_10_gram133.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram131_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram133_run (by decide +kernel)

def box30328_10_gram131 : Tree 12 := .split 0 0x0 5 7 (-139057128377980) box30328_10_gram132 box30328_10_gram133
private theorem box30328_10_gram131_checked : box30328_10_gram131.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram130_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram131_run box30328_10_gram131_left_eq box30328_10_gram131_right_eq box30328_10_gram132_checked box30328_10_gram133_checked

private def box30328_10_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram130_right.bind (run row30328Orientation.signs 3 0x7120a0737230))).map Grid.toRows)
private def box30328_10_gram134_run0 : Option (Grid 12) := box30328_10_gram134_run0Rows.map Grid.ofRows
private theorem box30328_10_gram134_run0_eq : (box30328_10_gram130_right.bind (run row30328Orientation.signs 3 0x7120a0737230)) = box30328_10_gram134_run0 := by decide +kernel

private theorem box30328_10_gram134_run : box30328_10_gram130_right.bind (run row30328Orientation.signs 3 0x7120a0737230) = box30328_10_gram134_run0 :=
  box30328_10_gram134_run0_eq

private def box30328_10_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram134_run0 0 0 5 7 (-139057128377980) false).map Grid.toRows)
private def box30328_10_gram134_left : Option (Grid 12) := box30328_10_gram134_leftRows.map Grid.ofRows
private theorem box30328_10_gram134_left_eq : splitChild? row30328Orientation.signs box30328_10_gram134_run0 0 0 5 7 (-139057128377980) false = box30328_10_gram134_left := by decide +kernel

private def box30328_10_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram134_run0 0 0 5 7 (-139057128377980) true).map Grid.toRows)
private def box30328_10_gram134_right : Option (Grid 12) := box30328_10_gram134_rightRows.map Grid.ofRows
private theorem box30328_10_gram134_right_eq : splitChild? row30328Orientation.signs box30328_10_gram134_run0 0 0 5 7 (-139057128377980) true = box30328_10_gram134_right := by decide +kernel

private def box30328_10_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram134_left.bind (run row30328Orientation.signs 32 0x763232a07680867087508730853063b860b880b68675876587a380a3a853a2536572a37260726052b07165b071b072a032a053203210a8b753b7a2b5b1a5b275a175a3723172a0726072b07171b0b3a072a032a0ba70a0b772b571a5a372b052a051a1b0b2a072a032a0a370a0b7b0a772b5b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_10_gram135_run0 : Option (Grid 12) := box30328_10_gram135_run0Rows.map Grid.ofRows
private theorem box30328_10_gram135_run0_eq : (box30328_10_gram134_left.bind (run row30328Orientation.signs 32 0x763232a07680867087508730853063b860b880b68675876587a380a3a853a2536572a37260726052b07165b071b072a032a053203210a8b753b7a2b5b1a5b275a175a3723172a0726072b07171b0b3a072a032a0ba70a0b772b571a5a372b052a051a1b0b2a072a032a0a370a0b7b0a772b5b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75)) = box30328_10_gram135_run0 := by decide +kernel

private def box30328_10_gram135_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram135_run0.bind (run row30328Orientation.signs 32 0x763232a07680867087508730853063b860b880b68675876587a380a3a853a2536572a37260726052b07165b071b072a032a053203210a8b753b7a2b5b1a5b275a175a3723172a072))).map Grid.toRows)
private def box30328_10_gram135_run32 : Option (Grid 12) := box30328_10_gram135_run32Rows.map Grid.ofRows
private theorem box30328_10_gram135_run32_eq : (box30328_10_gram135_run0.bind (run row30328Orientation.signs 32 0x763232a07680867087508730853063b860b880b68675876587a380a3a853a2536572a37260726052b07165b071b072a032a053203210a8b753b7a2b5b1a5b275a175a3723172a072)) = box30328_10_gram135_run32 := by decide +kernel

private def box30328_10_gram135_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram135_run32.bind (run row30328Orientation.signs 4 0x763232a076808670))).map Grid.toRows)
private def box30328_10_gram135_run64 : Option (Grid 12) := box30328_10_gram135_run64Rows.map Grid.ofRows
private theorem box30328_10_gram135_run64_eq : (box30328_10_gram135_run32.bind (run row30328Orientation.signs 4 0x763232a076808670)) = box30328_10_gram135_run64 := by decide +kernel

private theorem box30328_10_gram135_run : box30328_10_gram134_left.bind (run row30328Orientation.signs 68 0x763232a07680867087508730853063b860b880b68675876587a380a3a853a2536572a37260726052b07165b071b072a032a053203210a8b753b7a2b5b1a5b275a175a3723172a0726072b07171b0b3a072a032a0ba70a0b772b571a5a372b052a051a1b0b2a072a032a0a370a0b7b0a772b5b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75) = box30328_10_gram135_run64 :=
  run_from_eq row30328Orientation.signs 32 36 0x763232a07680867087508730853063b860b880b68675876587a380a3a853a2536572a37260726052b07165b071b072a032a053203210a8b753b7a2b5b1a5b275a175a3723172a0726072b07171b0b3a072a032a0ba70a0b772b571a5a372b052a051a1b0b2a072a032a0a370a0b7b0a772b5b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75 box30328_10_gram135_run0_eq (run_from_eq row30328Orientation.signs 32 4 0x763232a07680867087508730853063b860b880b68675876587a380a3a853a2536572a37260726052b07165b071b072a032a053203210a8b753b7a2b5b1a5b275a175a3723172a072 box30328_10_gram135_run32_eq (box30328_10_gram135_run64_eq))

def box30328_10_gram135 : Tree 12 := .close 68 0x763232a07680867087508730853063b860b880b68675876587a380a3a853a2536572a37260726052b07165b071b072a032a053203210a8b753b7a2b5b1a5b275a175a3723172a0726072b07171b0b3a072a032a0ba70a0b772b571a5a372b052a051a1b0b2a072a032a0a370a0b7b0a772b5b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75
private theorem box30328_10_gram135_checked : box30328_10_gram135.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram134_left = true :=
  Tree.checkToFrom_close_eq box30328_10_gram135_run (by decide +kernel)

private def box30328_10_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram134_right.bind (run row30328Orientation.signs 10 0x70527250721072b571a5b210a1b7b0a771a5ba75))).map Grid.toRows)
private def box30328_10_gram136_run0 : Option (Grid 12) := box30328_10_gram136_run0Rows.map Grid.ofRows
private theorem box30328_10_gram136_run0_eq : (box30328_10_gram134_right.bind (run row30328Orientation.signs 10 0x70527250721072b571a5b210a1b7b0a771a5ba75)) = box30328_10_gram136_run0 := by decide +kernel

private theorem box30328_10_gram136_run : box30328_10_gram134_right.bind (run row30328Orientation.signs 10 0x70527250721072b571a5b210a1b7b0a771a5ba75) = box30328_10_gram136_run0 :=
  box30328_10_gram136_run0_eq

def box30328_10_gram136 : Tree 12 := .close 10 0x70527250721072b571a5b210a1b7b0a771a5ba75
private theorem box30328_10_gram136_checked : box30328_10_gram136.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram134_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram136_run (by decide +kernel)

def box30328_10_gram134 : Tree 12 := .split 3 0x7120a0737230 5 7 (-139057128377980) box30328_10_gram135 box30328_10_gram136
private theorem box30328_10_gram134_checked : box30328_10_gram134.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram130_right = true :=
  Tree.checkToFrom_split_eq box30328_10_gram134_run box30328_10_gram134_left_eq box30328_10_gram134_right_eq box30328_10_gram135_checked box30328_10_gram136_checked

def box30328_10_gram130 : Tree 12 := .split 3 0xb052a0512150 0 7 (89047139133544) box30328_10_gram131 box30328_10_gram134
private theorem box30328_10_gram130_checked : box30328_10_gram130.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram129_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram130_run box30328_10_gram130_left_eq box30328_10_gram130_right_eq box30328_10_gram131_checked box30328_10_gram134_checked

private def box30328_10_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram129_right.bind (run row30328Orientation.signs 1 0x6120))).map Grid.toRows)
private def box30328_10_gram137_run0 : Option (Grid 12) := box30328_10_gram137_run0Rows.map Grid.ofRows
private theorem box30328_10_gram137_run0_eq : (box30328_10_gram129_right.bind (run row30328Orientation.signs 1 0x6120)) = box30328_10_gram137_run0 := by decide +kernel

private theorem box30328_10_gram137_run : box30328_10_gram129_right.bind (run row30328Orientation.signs 1 0x6120) = box30328_10_gram137_run0 :=
  box30328_10_gram137_run0_eq

private def box30328_10_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram137_run0 0 0 0 7 (89047139133544) false).map Grid.toRows)
private def box30328_10_gram137_left : Option (Grid 12) := box30328_10_gram137_leftRows.map Grid.ofRows
private theorem box30328_10_gram137_left_eq : splitChild? row30328Orientation.signs box30328_10_gram137_run0 0 0 0 7 (89047139133544) false = box30328_10_gram137_left := by decide +kernel

private def box30328_10_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram137_run0 0 0 0 7 (89047139133544) true).map Grid.toRows)
private def box30328_10_gram137_right : Option (Grid 12) := box30328_10_gram137_rightRows.map Grid.ofRows
private theorem box30328_10_gram137_right_eq : splitChild? row30328Orientation.signs box30328_10_gram137_run0 0 0 0 7 (89047139133544) true = box30328_10_gram137_right := by decide +kernel

private theorem box30328_10_gram138_run : box30328_10_gram137_left.bind (run row30328Orientation.signs 0 0x0) = box30328_10_gram137_left :=
  run_from_zero row30328Orientation.signs 0 box30328_10_gram137_left

private def box30328_10_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram137_left 0 0 5 7 (-139057128377980) false).map Grid.toRows)
private def box30328_10_gram138_left : Option (Grid 12) := box30328_10_gram138_leftRows.map Grid.ofRows
private theorem box30328_10_gram138_left_eq : splitChild? row30328Orientation.signs box30328_10_gram137_left 0 0 5 7 (-139057128377980) false = box30328_10_gram138_left := by decide +kernel

private def box30328_10_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram137_left 0 0 5 7 (-139057128377980) true).map Grid.toRows)
private def box30328_10_gram138_right : Option (Grid 12) := box30328_10_gram138_rightRows.map Grid.ofRows
private theorem box30328_10_gram138_right_eq : splitChild? row30328Orientation.signs box30328_10_gram137_left 0 0 5 7 (-139057128377980) true = box30328_10_gram138_right := by decide +kernel

private def box30328_10_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram138_left.bind (run row30328Orientation.signs 20 0xa075a0727052a051a1b075a072a0a0b772b5b052a051a1b0b2a0a0b7b0a7b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_10_gram139_run0 : Option (Grid 12) := box30328_10_gram139_run0Rows.map Grid.ofRows
private theorem box30328_10_gram139_run0_eq : (box30328_10_gram138_left.bind (run row30328Orientation.signs 20 0xa075a0727052a051a1b075a072a0a0b772b5b052a051a1b0b2a0a0b7b0a7b052a051a1b5b2a5ba75)) = box30328_10_gram139_run0 := by decide +kernel

private theorem box30328_10_gram139_run : box30328_10_gram138_left.bind (run row30328Orientation.signs 20 0xa075a0727052a051a1b075a072a0a0b772b5b052a051a1b0b2a0a0b7b0a7b052a051a1b5b2a5ba75) = box30328_10_gram139_run0 :=
  box30328_10_gram139_run0_eq

def box30328_10_gram139 : Tree 12 := .close 20 0xa075a0727052a051a1b075a072a0a0b772b5b052a051a1b0b2a0a0b7b0a7b052a051a1b5b2a5ba75
private theorem box30328_10_gram139_checked : box30328_10_gram139.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram138_left = true :=
  Tree.checkToFrom_close_eq box30328_10_gram139_run (by decide +kernel)

private def box30328_10_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram138_right.bind (run row30328Orientation.signs 13 0xb0a7b075b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_10_gram140_run0 : Option (Grid 12) := box30328_10_gram140_run0Rows.map Grid.ofRows
private theorem box30328_10_gram140_run0_eq : (box30328_10_gram138_right.bind (run row30328Orientation.signs 13 0xb0a7b075b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75)) = box30328_10_gram140_run0 := by decide +kernel

private theorem box30328_10_gram140_run : box30328_10_gram138_right.bind (run row30328Orientation.signs 13 0xb0a7b075b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75) = box30328_10_gram140_run0 :=
  box30328_10_gram140_run0_eq

def box30328_10_gram140 : Tree 12 := .close 13 0xb0a7b075b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75
private theorem box30328_10_gram140_checked : box30328_10_gram140.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram138_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram140_run (by decide +kernel)

def box30328_10_gram138 : Tree 12 := .split 0 0x0 5 7 (-139057128377980) box30328_10_gram139 box30328_10_gram140
private theorem box30328_10_gram138_checked : box30328_10_gram138.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram137_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram138_run box30328_10_gram138_left_eq box30328_10_gram138_right_eq box30328_10_gram139_checked box30328_10_gram140_checked

private theorem box30328_10_gram141_run : box30328_10_gram137_right.bind (run row30328Orientation.signs 0 0x0) = box30328_10_gram137_right :=
  run_from_zero row30328Orientation.signs 0 box30328_10_gram137_right

private def box30328_10_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram137_right 0 0 5 7 (-139057128377980) false).map Grid.toRows)
private def box30328_10_gram141_left : Option (Grid 12) := box30328_10_gram141_leftRows.map Grid.ofRows
private theorem box30328_10_gram141_left_eq : splitChild? row30328Orientation.signs box30328_10_gram137_right 0 0 5 7 (-139057128377980) false = box30328_10_gram141_left := by decide +kernel

private def box30328_10_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram137_right 0 0 5 7 (-139057128377980) true).map Grid.toRows)
private def box30328_10_gram141_right : Option (Grid 12) := box30328_10_gram141_rightRows.map Grid.ofRows
private theorem box30328_10_gram141_right_eq : splitChild? row30328Orientation.signs box30328_10_gram137_right 0 0 5 7 (-139057128377980) true = box30328_10_gram141_right := by decide +kernel

private def box30328_10_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram141_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_10_gram142_run0 : Option (Grid 12) := box30328_10_gram142_run0Rows.map Grid.ofRows
private theorem box30328_10_gram142_run0_eq : (box30328_10_gram141_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75)) = box30328_10_gram142_run0 := by decide +kernel

private theorem box30328_10_gram142_run : box30328_10_gram141_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75) = box30328_10_gram142_run0 :=
  box30328_10_gram142_run0_eq

private def box30328_10_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram142_run0 0 0 0 5 (147433459880093) false).map Grid.toRows)
private def box30328_10_gram142_left : Option (Grid 12) := box30328_10_gram142_leftRows.map Grid.ofRows
private theorem box30328_10_gram142_left_eq : splitChild? row30328Orientation.signs box30328_10_gram142_run0 0 0 0 5 (147433459880093) false = box30328_10_gram142_left := by decide +kernel

private def box30328_10_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram142_run0 0 0 0 5 (147433459880093) true).map Grid.toRows)
private def box30328_10_gram142_right : Option (Grid 12) := box30328_10_gram142_rightRows.map Grid.ofRows
private theorem box30328_10_gram142_right_eq : splitChild? row30328Orientation.signs box30328_10_gram142_run0 0 0 0 5 (147433459880093) true = box30328_10_gram142_right := by decide +kernel

private def box30328_10_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram142_left.bind (run row30328Orientation.signs 32 0x72b5b265658386536572637272a032a0531063b853b7a2b586756572a3723172a0726571b27171b0b3a072a032a0a0b7b0a772b571a5a372a1726172b052b271a051a1b071b072a03270a0b7b0a772b571a5a172b052b271a051a1b072a071203120a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_10_gram143_run0 : Option (Grid 12) := box30328_10_gram143_run0Rows.map Grid.ofRows
private theorem box30328_10_gram143_run0_eq : (box30328_10_gram142_left.bind (run row30328Orientation.signs 32 0x72b5b265658386536572637272a032a0531063b853b7a2b586756572a3723172a0726571b27171b0b3a072a032a0a0b7b0a772b571a5a372a1726172b052b271a051a1b071b072a03270a0b7b0a772b571a5a172b052b271a051a1b072a071203120a0b5b0a5b052a0512150)) = box30328_10_gram143_run0 := by decide +kernel

private def box30328_10_gram143_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram143_run0.bind (run row30328Orientation.signs 22 0x72b5b265658386536572637272a032a0531063b853b7a2b586756572a3723172a0726571b27171b0b3a072a0))).map Grid.toRows)
private def box30328_10_gram143_run32 : Option (Grid 12) := box30328_10_gram143_run32Rows.map Grid.ofRows
private theorem box30328_10_gram143_run32_eq : (box30328_10_gram143_run0.bind (run row30328Orientation.signs 22 0x72b5b265658386536572637272a032a0531063b853b7a2b586756572a3723172a0726571b27171b0b3a072a0)) = box30328_10_gram143_run32 := by decide +kernel

private theorem box30328_10_gram143_run : box30328_10_gram142_left.bind (run row30328Orientation.signs 54 0x72b5b265658386536572637272a032a0531063b853b7a2b586756572a3723172a0726571b27171b0b3a072a032a0a0b7b0a772b571a5a372a1726172b052b271a051a1b071b072a03270a0b7b0a772b571a5a172b052b271a051a1b072a071203120a0b5b0a5b052a0512150) = box30328_10_gram143_run32 :=
  run_from_eq row30328Orientation.signs 32 22 0x72b5b265658386536572637272a032a0531063b853b7a2b586756572a3723172a0726571b27171b0b3a072a032a0a0b7b0a772b571a5a372a1726172b052b271a051a1b071b072a03270a0b7b0a772b571a5a172b052b271a051a1b072a071203120a0b5b0a5b052a0512150 box30328_10_gram143_run0_eq (box30328_10_gram143_run32_eq)

def box30328_10_gram143 : Tree 12 := .close 54 0x72b5b265658386536572637272a032a0531063b853b7a2b586756572a3723172a0726571b27171b0b3a072a032a0a0b7b0a772b571a5a372a1726172b052b271a051a1b071b072a03270a0b7b0a772b571a5a172b052b271a051a1b072a071203120a0b5b0a5b052a0512150
private theorem box30328_10_gram143_checked : box30328_10_gram143.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram142_left = true :=
  Tree.checkToFrom_close_eq box30328_10_gram143_run (by decide +kernel)

private def box30328_10_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram142_right.bind (run row30328Orientation.signs 32 0x605260b880b665838673807363726072b052b271b07172a032a0531063b8a2b5b1a5867587656572a372a172a072b271a05165b071b072a032a031706510b310a2b5b1a5a372a17261723172a0726072b052b271b071a051a1b071b072a0327072b5a0b571a5b0a5b052b271a051a1b071b072a0712072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_10_gram144_run0 : Option (Grid 12) := box30328_10_gram144_run0Rows.map Grid.ofRows
private theorem box30328_10_gram144_run0_eq : (box30328_10_gram142_right.bind (run row30328Orientation.signs 32 0x605260b880b665838673807363726072b052b271b07172a032a0531063b8a2b5b1a5867587656572a372a172a072b271a05165b071b072a032a031706510b310a2b5b1a5a372a17261723172a0726072b052b271b071a051a1b071b072a0327072b5a0b571a5b0a5b052b271a051a1b071b072a0712072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150)) = box30328_10_gram144_run0 := by decide +kernel

private def box30328_10_gram144_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram144_run0.bind (run row30328Orientation.signs 32 0x605260b880b665838673807363726072b052b271b07172a032a0531063b8a2b5b1a5867587656572a372a172a072b271a05165b071b072a032a031706510b310a2b5b1a5a372a17261723172a0726072))).map Grid.toRows)
private def box30328_10_gram144_run32 : Option (Grid 12) := box30328_10_gram144_run32Rows.map Grid.ofRows
private theorem box30328_10_gram144_run32_eq : (box30328_10_gram144_run0.bind (run row30328Orientation.signs 32 0x605260b880b665838673807363726072b052b271b07172a032a0531063b8a2b5b1a5867587656572a372a172a072b271a05165b071b072a032a031706510b310a2b5b1a5a372a17261723172a0726072)) = box30328_10_gram144_run32 := by decide +kernel

private def box30328_10_gram144_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram144_run32.bind (run row30328Orientation.signs 8 0x605260b880b665838673807363726072))).map Grid.toRows)
private def box30328_10_gram144_run64 : Option (Grid 12) := box30328_10_gram144_run64Rows.map Grid.ofRows
private theorem box30328_10_gram144_run64_eq : (box30328_10_gram144_run32.bind (run row30328Orientation.signs 8 0x605260b880b665838673807363726072)) = box30328_10_gram144_run64 := by decide +kernel

private theorem box30328_10_gram144_run : box30328_10_gram142_right.bind (run row30328Orientation.signs 72 0x605260b880b665838673807363726072b052b271b07172a032a0531063b8a2b5b1a5867587656572a372a172a072b271a05165b071b072a032a031706510b310a2b5b1a5a372a17261723172a0726072b052b271b071a051a1b071b072a0327072b5a0b571a5b0a5b052b271a051a1b071b072a0712072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150) = box30328_10_gram144_run64 :=
  run_from_eq row30328Orientation.signs 32 40 0x605260b880b665838673807363726072b052b271b07172a032a0531063b8a2b5b1a5867587656572a372a172a072b271a05165b071b072a032a031706510b310a2b5b1a5a372a17261723172a0726072b052b271b071a051a1b071b072a0327072b5a0b571a5b0a5b052b271a051a1b071b072a0712072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150 box30328_10_gram144_run0_eq (run_from_eq row30328Orientation.signs 32 8 0x605260b880b665838673807363726072b052b271b07172a032a0531063b8a2b5b1a5867587656572a372a172a072b271a05165b071b072a032a031706510b310a2b5b1a5a372a17261723172a0726072 box30328_10_gram144_run32_eq (box30328_10_gram144_run64_eq))

def box30328_10_gram144 : Tree 12 := .close 72 0x605260b880b665838673807363726072b052b271b07172a032a0531063b8a2b5b1a5867587656572a372a172a072b271a05165b071b072a032a031706510b310a2b5b1a5a372a17261723172a0726072b052b271b071a051a1b071b072a0327072b5a0b571a5b0a5b052b271a051a1b071b072a0712072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150
private theorem box30328_10_gram144_checked : box30328_10_gram144.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram142_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram144_run (by decide +kernel)

def box30328_10_gram142 : Tree 12 := .split 5 0x71a572b5a1b5b2a5ba75 0 5 (147433459880093) box30328_10_gram143 box30328_10_gram144
private theorem box30328_10_gram142_checked : box30328_10_gram142.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram141_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram142_run box30328_10_gram142_left_eq box30328_10_gram142_right_eq box30328_10_gram143_checked box30328_10_gram144_checked

private def box30328_10_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram141_right.bind (run row30328Orientation.signs 4 0x65a7b3a7a1b5ba75))).map Grid.toRows)
private def box30328_10_gram145_run0 : Option (Grid 12) := box30328_10_gram145_run0Rows.map Grid.ofRows
private theorem box30328_10_gram145_run0_eq : (box30328_10_gram141_right.bind (run row30328Orientation.signs 4 0x65a7b3a7a1b5ba75)) = box30328_10_gram145_run0 := by decide +kernel

private theorem box30328_10_gram145_run : box30328_10_gram141_right.bind (run row30328Orientation.signs 4 0x65a7b3a7a1b5ba75) = box30328_10_gram145_run0 :=
  box30328_10_gram145_run0_eq

private def box30328_10_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram145_run0 0 0 0 5 (147433459880093) false).map Grid.toRows)
private def box30328_10_gram145_left : Option (Grid 12) := box30328_10_gram145_leftRows.map Grid.ofRows
private theorem box30328_10_gram145_left_eq : splitChild? row30328Orientation.signs box30328_10_gram145_run0 0 0 0 5 (147433459880093) false = box30328_10_gram145_left := by decide +kernel

private def box30328_10_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram145_run0 0 0 0 5 (147433459880093) true).map Grid.toRows)
private def box30328_10_gram145_right : Option (Grid 12) := box30328_10_gram145_rightRows.map Grid.ofRows
private theorem box30328_10_gram145_right_eq : splitChild? row30328Orientation.signs box30328_10_gram145_run0 0 0 0 5 (147433459880093) true = box30328_10_gram145_right := by decide +kernel

private def box30328_10_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram145_left.bind (run row30328Orientation.signs 12 0x50a770a5a075a051a120a0b7b052b210b0a7b052a0512150))).map Grid.toRows)
private def box30328_10_gram146_run0 : Option (Grid 12) := box30328_10_gram146_run0Rows.map Grid.ofRows
private theorem box30328_10_gram146_run0_eq : (box30328_10_gram145_left.bind (run row30328Orientation.signs 12 0x50a770a5a075a051a120a0b7b052b210b0a7b052a0512150)) = box30328_10_gram146_run0 := by decide +kernel

private theorem box30328_10_gram146_run : box30328_10_gram145_left.bind (run row30328Orientation.signs 12 0x50a770a5a075a051a120a0b7b052b210b0a7b052a0512150) = box30328_10_gram146_run0 :=
  box30328_10_gram146_run0_eq

def box30328_10_gram146 : Tree 12 := .close 12 0x50a770a5a075a051a120a0b7b052b210b0a7b052a0512150
private theorem box30328_10_gram146_checked : box30328_10_gram146.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram145_left = true :=
  Tree.checkToFrom_close_eq box30328_10_gram146_run (by decide +kernel)

private def box30328_10_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram145_right.bind (run row30328Orientation.signs 7 0x712072b571a5a152b052b2512150))).map Grid.toRows)
private def box30328_10_gram147_run0 : Option (Grid 12) := box30328_10_gram147_run0Rows.map Grid.ofRows
private theorem box30328_10_gram147_run0_eq : (box30328_10_gram145_right.bind (run row30328Orientation.signs 7 0x712072b571a5a152b052b2512150)) = box30328_10_gram147_run0 := by decide +kernel

private theorem box30328_10_gram147_run : box30328_10_gram145_right.bind (run row30328Orientation.signs 7 0x712072b571a5a152b052b2512150) = box30328_10_gram147_run0 :=
  box30328_10_gram147_run0_eq

private def box30328_10_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram147_run0 0 0 0 7 (100724403282854) false).map Grid.toRows)
private def box30328_10_gram147_left : Option (Grid 12) := box30328_10_gram147_leftRows.map Grid.ofRows
private theorem box30328_10_gram147_left_eq : splitChild? row30328Orientation.signs box30328_10_gram147_run0 0 0 0 7 (100724403282854) false = box30328_10_gram147_left := by decide +kernel

private def box30328_10_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram147_run0 0 0 0 7 (100724403282854) true).map Grid.toRows)
private def box30328_10_gram147_right : Option (Grid 12) := box30328_10_gram147_rightRows.map Grid.ofRows
private theorem box30328_10_gram147_right_eq : splitChild? row30328Orientation.signs box30328_10_gram147_run0 0 0 0 7 (100724403282854) true = box30328_10_gram147_right := by decide +kernel

private def box30328_10_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram147_left.bind (run row30328Orientation.signs 11 0x2170725071507120721072b571a5a172b27171207210))).map Grid.toRows)
private def box30328_10_gram148_run0 : Option (Grid 12) := box30328_10_gram148_run0Rows.map Grid.ofRows
private theorem box30328_10_gram148_run0_eq : (box30328_10_gram147_left.bind (run row30328Orientation.signs 11 0x2170725071507120721072b571a5a172b27171207210)) = box30328_10_gram148_run0 := by decide +kernel

private theorem box30328_10_gram148_run : box30328_10_gram147_left.bind (run row30328Orientation.signs 11 0x2170725071507120721072b571a5a172b27171207210) = box30328_10_gram148_run0 :=
  box30328_10_gram148_run0_eq

def box30328_10_gram148 : Tree 12 := .close 11 0x2170725071507120721072b571a5a172b27171207210
private theorem box30328_10_gram148_checked : box30328_10_gram148.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram147_left = true :=
  Tree.checkToFrom_close_eq box30328_10_gram148_run (by decide +kernel)

private def box30328_10_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram147_right.bind (run row30328Orientation.signs 32 0x7653538285726572637253728732763282a072a032a0531063b8a8b731b782b6a2b58675b27587656572a372a05171b0b3a0a3703270a1207210a0b7a2b572b571a5a172b05272a07120b210b0a7a0b5a07380737230))).map Grid.toRows)
private def box30328_10_gram149_run0 : Option (Grid 12) := box30328_10_gram149_run0Rows.map Grid.ofRows
private theorem box30328_10_gram149_run0_eq : (box30328_10_gram147_right.bind (run row30328Orientation.signs 32 0x7653538285726572637253728732763282a072a032a0531063b8a8b731b782b6a2b58675b27587656572a372a05171b0b3a0a3703270a1207210a0b7a2b572b571a5a172b05272a07120b210b0a7a0b5a07380737230)) = box30328_10_gram149_run0 := by decide +kernel

private def box30328_10_gram149_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram149_run0.bind (run row30328Orientation.signs 11 0x7653538285726572637253728732763282a072a032a0))).map Grid.toRows)
private def box30328_10_gram149_run32 : Option (Grid 12) := box30328_10_gram149_run32Rows.map Grid.ofRows
private theorem box30328_10_gram149_run32_eq : (box30328_10_gram149_run0.bind (run row30328Orientation.signs 11 0x7653538285726572637253728732763282a072a032a0)) = box30328_10_gram149_run32 := by decide +kernel

private theorem box30328_10_gram149_run : box30328_10_gram147_right.bind (run row30328Orientation.signs 43 0x7653538285726572637253728732763282a072a032a0531063b8a8b731b782b6a2b58675b27587656572a372a05171b0b3a0a3703270a1207210a0b7a2b572b571a5a172b05272a07120b210b0a7a0b5a07380737230) = box30328_10_gram149_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x7653538285726572637253728732763282a072a032a0531063b8a8b731b782b6a2b58675b27587656572a372a05171b0b3a0a3703270a1207210a0b7a2b572b571a5a172b05272a07120b210b0a7a0b5a07380737230 box30328_10_gram149_run0_eq (box30328_10_gram149_run32_eq)

def box30328_10_gram149 : Tree 12 := .close 43 0x7653538285726572637253728732763282a072a032a0531063b8a8b731b782b6a2b58675b27587656572a372a05171b0b3a0a3703270a1207210a0b7a2b572b571a5a172b05272a07120b210b0a7a0b5a07380737230
private theorem box30328_10_gram149_checked : box30328_10_gram149.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram147_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram149_run (by decide +kernel)

def box30328_10_gram147 : Tree 12 := .split 7 0x712072b571a5a152b052b2512150 0 7 (100724403282854) box30328_10_gram148 box30328_10_gram149
private theorem box30328_10_gram147_checked : box30328_10_gram147.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram145_right = true :=
  Tree.checkToFrom_split_eq box30328_10_gram147_run box30328_10_gram147_left_eq box30328_10_gram147_right_eq box30328_10_gram148_checked box30328_10_gram149_checked

def box30328_10_gram145 : Tree 12 := .split 4 0x65a7b3a7a1b5ba75 0 5 (147433459880093) box30328_10_gram146 box30328_10_gram147
private theorem box30328_10_gram145_checked : box30328_10_gram145.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram141_right = true :=
  Tree.checkToFrom_split_eq box30328_10_gram145_run box30328_10_gram145_left_eq box30328_10_gram145_right_eq box30328_10_gram146_checked box30328_10_gram147_checked

def box30328_10_gram141 : Tree 12 := .split 0 0x0 5 7 (-139057128377980) box30328_10_gram142 box30328_10_gram145
private theorem box30328_10_gram141_checked : box30328_10_gram141.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram137_right = true :=
  Tree.checkToFrom_split_eq box30328_10_gram141_run box30328_10_gram141_left_eq box30328_10_gram141_right_eq box30328_10_gram142_checked box30328_10_gram145_checked

def box30328_10_gram137 : Tree 12 := .split 1 0x6120 0 7 (89047139133544) box30328_10_gram138 box30328_10_gram141
private theorem box30328_10_gram137_checked : box30328_10_gram137.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram129_right = true :=
  Tree.checkToFrom_split_eq box30328_10_gram137_run box30328_10_gram137_left_eq box30328_10_gram137_right_eq box30328_10_gram138_checked box30328_10_gram141_checked

def box30328_10_gram129 : Tree 12 := .split 2 0xa1b5ba75 0 5 (135756195730783) box30328_10_gram130 box30328_10_gram137
theorem box30328_10_gram129_checked : box30328_10_gram129.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram95_right = true :=
  Tree.checkToFrom_split_eq box30328_10_gram129_run box30328_10_gram129_left_eq box30328_10_gram129_right_eq box30328_10_gram130_checked box30328_10_gram137_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
