module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box00.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box00.Bounds

/-! # Gram checks for row 36647 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_0_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram210_left.bind (run row36647Orientation.signs 1 0x9154))).map Grid.toRows)
private def box36647_0_gram211_run0 : Option (Grid 11) := box36647_0_gram211_run0Rows.map Grid.ofRows
private theorem box36647_0_gram211_run0_eq : (box36647_0_gram210_left.bind (run row36647Orientation.signs 1 0x9154)) = box36647_0_gram211_run0 := by decide +kernel

private theorem box36647_0_gram211_run : box36647_0_gram210_left.bind (run row36647Orientation.signs 1 0x9154) = box36647_0_gram211_run0 :=
  box36647_0_gram211_run0_eq

private def box36647_0_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram211_run0 0 0 4 6 (-142622073275568) false).map Grid.toRows)
private def box36647_0_gram211_left : Option (Grid 11) := box36647_0_gram211_leftRows.map Grid.ofRows
private theorem box36647_0_gram211_left_eq : splitChild? row36647Orientation.signs box36647_0_gram211_run0 0 0 4 6 (-142622073275568) false = box36647_0_gram211_left := by decide +kernel

private def box36647_0_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram211_run0 0 0 4 6 (-142622073275568) true).map Grid.toRows)
private def box36647_0_gram211_right : Option (Grid 11) := box36647_0_gram211_rightRows.map Grid.ofRows
private theorem box36647_0_gram211_right_eq : splitChild? row36647Orientation.signs box36647_0_gram211_run0 0 0 4 6 (-142622073275568) true = box36647_0_gram211_right := by decide +kernel

private def box36647_0_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram211_left.bind (run row36647Orientation.signs 1 0xa496))).map Grid.toRows)
private def box36647_0_gram212_run0 : Option (Grid 11) := box36647_0_gram212_run0Rows.map Grid.ofRows
private theorem box36647_0_gram212_run0_eq : (box36647_0_gram211_left.bind (run row36647Orientation.signs 1 0xa496)) = box36647_0_gram212_run0 := by decide +kernel

private theorem box36647_0_gram212_run : box36647_0_gram211_left.bind (run row36647Orientation.signs 1 0xa496) = box36647_0_gram212_run0 :=
  box36647_0_gram212_run0_eq

private def box36647_0_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram212_run0 0 0 5 6 (38571021834007) false).map Grid.toRows)
private def box36647_0_gram212_left : Option (Grid 11) := box36647_0_gram212_leftRows.map Grid.ofRows
private theorem box36647_0_gram212_left_eq : splitChild? row36647Orientation.signs box36647_0_gram212_run0 0 0 5 6 (38571021834007) false = box36647_0_gram212_left := by decide +kernel

private def box36647_0_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram212_run0 0 0 5 6 (38571021834007) true).map Grid.toRows)
private def box36647_0_gram212_right : Option (Grid 11) := box36647_0_gram212_rightRows.map Grid.ofRows
private theorem box36647_0_gram212_right_eq : splitChild? row36647Orientation.signs box36647_0_gram212_run0 0 0 5 6 (38571021834007) true = box36647_0_gram212_right := by decide +kernel

private def box36647_0_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram212_left.bind (run row36647Orientation.signs 3 0x65a261a5a265))).map Grid.toRows)
private def box36647_0_gram213_run0 : Option (Grid 11) := box36647_0_gram213_run0Rows.map Grid.ofRows
private theorem box36647_0_gram213_run0_eq : (box36647_0_gram212_left.bind (run row36647Orientation.signs 3 0x65a261a5a265)) = box36647_0_gram213_run0 := by decide +kernel

private theorem box36647_0_gram213_run : box36647_0_gram212_left.bind (run row36647Orientation.signs 3 0x65a261a5a265) = box36647_0_gram213_run0 :=
  box36647_0_gram213_run0_eq

private def box36647_0_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram213_run0 0 0 4 5 (116609310415177) false).map Grid.toRows)
private def box36647_0_gram213_left : Option (Grid 11) := box36647_0_gram213_leftRows.map Grid.ofRows
private theorem box36647_0_gram213_left_eq : splitChild? row36647Orientation.signs box36647_0_gram213_run0 0 0 4 5 (116609310415177) false = box36647_0_gram213_left := by decide +kernel

private def box36647_0_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram213_run0 0 0 4 5 (116609310415177) true).map Grid.toRows)
private def box36647_0_gram213_right : Option (Grid 11) := box36647_0_gram213_rightRows.map Grid.ofRows
private theorem box36647_0_gram213_right_eq : splitChild? row36647Orientation.signs box36647_0_gram213_run0 0 0 4 5 (116609310415177) true = box36647_0_gram213_right := by decide +kernel

private def box36647_0_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram213_left.bind (run row36647Orientation.signs 5 0x65416154619491549564))).map Grid.toRows)
private def box36647_0_gram214_run0 : Option (Grid 11) := box36647_0_gram214_run0Rows.map Grid.ofRows
private theorem box36647_0_gram214_run0_eq : (box36647_0_gram213_left.bind (run row36647Orientation.signs 5 0x65416154619491549564)) = box36647_0_gram214_run0 := by decide +kernel

private theorem box36647_0_gram214_run : box36647_0_gram213_left.bind (run row36647Orientation.signs 5 0x65416154619491549564) = box36647_0_gram214_run0 :=
  box36647_0_gram214_run0_eq

def box36647_0_gram214 : Tree 11 := .close 5 0x65416154619491549564
private theorem box36647_0_gram214_checked : box36647_0_gram214.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram213_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram214_run (by decide +kernel)

private def box36647_0_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram213_right.bind (run row36647Orientation.signs 4 0x9154a06260525041))).map Grid.toRows)
private def box36647_0_gram215_run0 : Option (Grid 11) := box36647_0_gram215_run0Rows.map Grid.ofRows
private theorem box36647_0_gram215_run0_eq : (box36647_0_gram213_right.bind (run row36647Orientation.signs 4 0x9154a06260525041)) = box36647_0_gram215_run0 := by decide +kernel

private theorem box36647_0_gram215_run : box36647_0_gram213_right.bind (run row36647Orientation.signs 4 0x9154a06260525041) = box36647_0_gram215_run0 :=
  box36647_0_gram215_run0_eq

private def box36647_0_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram215_run0 0 0 4 6 (-168634836135958) false).map Grid.toRows)
private def box36647_0_gram215_left : Option (Grid 11) := box36647_0_gram215_leftRows.map Grid.ofRows
private theorem box36647_0_gram215_left_eq : splitChild? row36647Orientation.signs box36647_0_gram215_run0 0 0 4 6 (-168634836135958) false = box36647_0_gram215_left := by decide +kernel

private def box36647_0_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram215_run0 0 0 4 6 (-168634836135958) true).map Grid.toRows)
private def box36647_0_gram215_right : Option (Grid 11) := box36647_0_gram215_rightRows.map Grid.ofRows
private theorem box36647_0_gram215_right_eq : splitChild? row36647Orientation.signs box36647_0_gram215_run0 0 0 4 6 (-168634836135958) true = box36647_0_gram215_right := by decide +kernel

private def box36647_0_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram215_left.bind (run row36647Orientation.signs 8 0x40a8a08480738742a042704240a1405174925042425121a992a64265a96482a642a6a496a4658694))).map Grid.toRows)
private def box36647_0_gram216_run0 : Option (Grid 11) := box36647_0_gram216_run0Rows.map Grid.ofRows
private theorem box36647_0_gram216_run0_eq : (box36647_0_gram215_left.bind (run row36647Orientation.signs 8 0x40a8a08480738742a042704240a1405174925042425121a992a64265a96482a642a6a496a4658694)) = box36647_0_gram216_run0 := by decide +kernel

private def box36647_0_gram216_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram216_run0.bind (run row36647Orientation.signs 8 0x40a8a08480738742a042704240a1405174925042425121a9))).map Grid.toRows)
private def box36647_0_gram216_run8 : Option (Grid 11) := box36647_0_gram216_run8Rows.map Grid.ofRows
private theorem box36647_0_gram216_run8_eq : (box36647_0_gram216_run0.bind (run row36647Orientation.signs 8 0x40a8a08480738742a042704240a1405174925042425121a9)) = box36647_0_gram216_run8 := by decide +kernel

private def box36647_0_gram216_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram216_run8.bind (run row36647Orientation.signs 4 0x40a8a08480738742))).map Grid.toRows)
private def box36647_0_gram216_run16 : Option (Grid 11) := box36647_0_gram216_run16Rows.map Grid.ofRows
private theorem box36647_0_gram216_run16_eq : (box36647_0_gram216_run8.bind (run row36647Orientation.signs 4 0x40a8a08480738742)) = box36647_0_gram216_run16 := by decide +kernel

private theorem box36647_0_gram216_run : box36647_0_gram215_left.bind (run row36647Orientation.signs 20 0x40a8a08480738742a042704240a1405174925042425121a992a64265a96482a642a6a496a4658694) = box36647_0_gram216_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x40a8a08480738742a042704240a1405174925042425121a992a64265a96482a642a6a496a4658694 box36647_0_gram216_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x40a8a08480738742a042704240a1405174925042425121a9 box36647_0_gram216_run8_eq (box36647_0_gram216_run16_eq))

def box36647_0_gram216 : Tree 11 := .close 20 0x40a8a08480738742a042704240a1405174925042425121a992a64265a96482a642a6a496a4658694
private theorem box36647_0_gram216_checked : box36647_0_gram216.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram215_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram216_run (by decide +kernel)

private def box36647_0_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram215_right.bind (run row36647Orientation.signs 2 0x61946154))).map Grid.toRows)
private def box36647_0_gram217_run0 : Option (Grid 11) := box36647_0_gram217_run0Rows.map Grid.ofRows
private theorem box36647_0_gram217_run0_eq : (box36647_0_gram215_right.bind (run row36647Orientation.signs 2 0x61946154)) = box36647_0_gram217_run0 := by decide +kernel

private theorem box36647_0_gram217_run : box36647_0_gram215_right.bind (run row36647Orientation.signs 2 0x61946154) = box36647_0_gram217_run0 :=
  box36647_0_gram217_run0_eq

def box36647_0_gram217 : Tree 11 := .close 2 0x61946154
private theorem box36647_0_gram217_checked : box36647_0_gram217.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram215_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram217_run (by decide +kernel)

def box36647_0_gram215 : Tree 11 := .split 4 0x9154a06260525041 4 6 (-168634836135958) box36647_0_gram216 box36647_0_gram217
private theorem box36647_0_gram215_checked : box36647_0_gram215.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram213_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram215_run box36647_0_gram215_left_eq box36647_0_gram215_right_eq box36647_0_gram216_checked box36647_0_gram217_checked

def box36647_0_gram213 : Tree 11 := .split 3 0x65a261a5a265 4 5 (116609310415177) box36647_0_gram214 box36647_0_gram215
private theorem box36647_0_gram213_checked : box36647_0_gram213.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram212_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram213_run box36647_0_gram213_left_eq box36647_0_gram213_right_eq box36647_0_gram214_checked box36647_0_gram215_checked

private theorem box36647_0_gram218_run : box36647_0_gram212_right.bind (run row36647Orientation.signs 0 0x0) = box36647_0_gram212_right :=
  run_from_zero row36647Orientation.signs 0 box36647_0_gram212_right

private def box36647_0_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram212_right 0 0 4 5 (116609310415177) false).map Grid.toRows)
private def box36647_0_gram218_left : Option (Grid 11) := box36647_0_gram218_leftRows.map Grid.ofRows
private theorem box36647_0_gram218_left_eq : splitChild? row36647Orientation.signs box36647_0_gram212_right 0 0 4 5 (116609310415177) false = box36647_0_gram218_left := by decide +kernel

private def box36647_0_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram212_right 0 0 4 5 (116609310415177) true).map Grid.toRows)
private def box36647_0_gram218_right : Option (Grid 11) := box36647_0_gram218_rightRows.map Grid.ofRows
private theorem box36647_0_gram218_right_eq : splitChild? row36647Orientation.signs box36647_0_gram212_right 0 0 4 5 (116609310415177) true = box36647_0_gram218_right := by decide +kernel

private def box36647_0_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram218_left.bind (run row36647Orientation.signs 1 0x9154))).map Grid.toRows)
private def box36647_0_gram219_run0 : Option (Grid 11) := box36647_0_gram219_run0Rows.map Grid.ofRows
private theorem box36647_0_gram219_run0_eq : (box36647_0_gram218_left.bind (run row36647Orientation.signs 1 0x9154)) = box36647_0_gram219_run0 := by decide +kernel

private theorem box36647_0_gram219_run : box36647_0_gram218_left.bind (run row36647Orientation.signs 1 0x9154) = box36647_0_gram219_run0 :=
  box36647_0_gram219_run0_eq

private def box36647_0_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram219_run0 0 0 5 6 (64583784694397) false).map Grid.toRows)
private def box36647_0_gram219_left : Option (Grid 11) := box36647_0_gram219_leftRows.map Grid.ofRows
private theorem box36647_0_gram219_left_eq : splitChild? row36647Orientation.signs box36647_0_gram219_run0 0 0 5 6 (64583784694397) false = box36647_0_gram219_left := by decide +kernel

private def box36647_0_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram219_run0 0 0 5 6 (64583784694397) true).map Grid.toRows)
private def box36647_0_gram219_right : Option (Grid 11) := box36647_0_gram219_rightRows.map Grid.ofRows
private theorem box36647_0_gram219_right_eq : splitChild? row36647Orientation.signs box36647_0_gram219_run0 0 0 5 6 (64583784694397) true = box36647_0_gram219_right := by decide +kernel

private def box36647_0_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram219_left.bind (run row36647Orientation.signs 1 0x61a5))).map Grid.toRows)
private def box36647_0_gram220_run0 : Option (Grid 11) := box36647_0_gram220_run0Rows.map Grid.ofRows
private theorem box36647_0_gram220_run0_eq : (box36647_0_gram219_left.bind (run row36647Orientation.signs 1 0x61a5)) = box36647_0_gram220_run0 := by decide +kernel

private theorem box36647_0_gram220_run : box36647_0_gram219_left.bind (run row36647Orientation.signs 1 0x61a5) = box36647_0_gram220_run0 :=
  box36647_0_gram220_run0_eq

private def box36647_0_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram220_run0 0 0 4 6 (-168634836135958) false).map Grid.toRows)
private def box36647_0_gram220_left : Option (Grid 11) := box36647_0_gram220_leftRows.map Grid.ofRows
private theorem box36647_0_gram220_left_eq : splitChild? row36647Orientation.signs box36647_0_gram220_run0 0 0 4 6 (-168634836135958) false = box36647_0_gram220_left := by decide +kernel

private def box36647_0_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram220_run0 0 0 4 6 (-168634836135958) true).map Grid.toRows)
private def box36647_0_gram220_right : Option (Grid 11) := box36647_0_gram220_rightRows.map Grid.ofRows
private theorem box36647_0_gram220_right_eq : splitChild? row36647Orientation.signs box36647_0_gram220_run0 0 0 4 6 (-168634836135958) true = box36647_0_gram220_right := by decide +kernel

private def box36647_0_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram220_left.bind (run row36647Orientation.signs 8 0x65416154546261526542425142655462645161546152425121a642656194915442a6a496a4659564))).map Grid.toRows)
private def box36647_0_gram221_run0 : Option (Grid 11) := box36647_0_gram221_run0Rows.map Grid.ofRows
private theorem box36647_0_gram221_run0_eq : (box36647_0_gram220_left.bind (run row36647Orientation.signs 8 0x65416154546261526542425142655462645161546152425121a642656194915442a6a496a4659564)) = box36647_0_gram221_run0 := by decide +kernel

private def box36647_0_gram221_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram221_run0.bind (run row36647Orientation.signs 8 0x654161545462615265424251426554626451615461524251))).map Grid.toRows)
private def box36647_0_gram221_run8 : Option (Grid 11) := box36647_0_gram221_run8Rows.map Grid.ofRows
private theorem box36647_0_gram221_run8_eq : (box36647_0_gram221_run0.bind (run row36647Orientation.signs 8 0x654161545462615265424251426554626451615461524251)) = box36647_0_gram221_run8 := by decide +kernel

private def box36647_0_gram221_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram221_run8.bind (run row36647Orientation.signs 4 0x6541615454626152))).map Grid.toRows)
private def box36647_0_gram221_run16 : Option (Grid 11) := box36647_0_gram221_run16Rows.map Grid.ofRows
private theorem box36647_0_gram221_run16_eq : (box36647_0_gram221_run8.bind (run row36647Orientation.signs 4 0x6541615454626152)) = box36647_0_gram221_run16 := by decide +kernel

private theorem box36647_0_gram221_run : box36647_0_gram220_left.bind (run row36647Orientation.signs 20 0x65416154546261526542425142655462645161546152425121a642656194915442a6a496a4659564) = box36647_0_gram221_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x65416154546261526542425142655462645161546152425121a642656194915442a6a496a4659564 box36647_0_gram221_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x654161545462615265424251426554626451615461524251 box36647_0_gram221_run8_eq (box36647_0_gram221_run16_eq))

def box36647_0_gram221 : Tree 11 := .close 20 0x65416154546261526542425142655462645161546152425121a642656194915442a6a496a4659564
private theorem box36647_0_gram221_checked : box36647_0_gram221.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram220_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram221_run (by decide +kernel)

private def box36647_0_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram220_right.bind (run row36647Orientation.signs 8 0x514254616451425121a6426561949154615242a621a661949564))).map Grid.toRows)
private def box36647_0_gram222_run0 : Option (Grid 11) := box36647_0_gram222_run0Rows.map Grid.ofRows
private theorem box36647_0_gram222_run0_eq : (box36647_0_gram220_right.bind (run row36647Orientation.signs 8 0x514254616451425121a6426561949154615242a621a661949564)) = box36647_0_gram222_run0 := by decide +kernel

private def box36647_0_gram222_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram222_run0.bind (run row36647Orientation.signs 5 0x514254616451425121a6))).map Grid.toRows)
private def box36647_0_gram222_run8 : Option (Grid 11) := box36647_0_gram222_run8Rows.map Grid.ofRows
private theorem box36647_0_gram222_run8_eq : (box36647_0_gram222_run0.bind (run row36647Orientation.signs 5 0x514254616451425121a6)) = box36647_0_gram222_run8 := by decide +kernel

private theorem box36647_0_gram222_run : box36647_0_gram220_right.bind (run row36647Orientation.signs 13 0x514254616451425121a6426561949154615242a621a661949564) = box36647_0_gram222_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x514254616451425121a6426561949154615242a621a661949564 box36647_0_gram222_run0_eq (box36647_0_gram222_run8_eq)

def box36647_0_gram222 : Tree 11 := .close 13 0x514254616451425121a6426561949154615242a621a661949564
private theorem box36647_0_gram222_checked : box36647_0_gram222.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram220_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram222_run (by decide +kernel)

def box36647_0_gram220 : Tree 11 := .split 1 0x61a5 4 6 (-168634836135958) box36647_0_gram221 box36647_0_gram222
private theorem box36647_0_gram220_checked : box36647_0_gram220.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram219_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram220_run box36647_0_gram220_left_eq box36647_0_gram220_right_eq box36647_0_gram221_checked box36647_0_gram222_checked

private def box36647_0_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram219_right.bind (run row36647Orientation.signs 2 0x92a6a265))).map Grid.toRows)
private def box36647_0_gram223_run0 : Option (Grid 11) := box36647_0_gram223_run0Rows.map Grid.ofRows
private theorem box36647_0_gram223_run0_eq : (box36647_0_gram219_right.bind (run row36647Orientation.signs 2 0x92a6a265)) = box36647_0_gram223_run0 := by decide +kernel

private theorem box36647_0_gram223_run : box36647_0_gram219_right.bind (run row36647Orientation.signs 2 0x92a6a265) = box36647_0_gram223_run0 :=
  box36647_0_gram223_run0_eq

private def box36647_0_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram223_run0 0 0 4 6 (-168634836135958) false).map Grid.toRows)
private def box36647_0_gram223_left : Option (Grid 11) := box36647_0_gram223_leftRows.map Grid.ofRows
private theorem box36647_0_gram223_left_eq : splitChild? row36647Orientation.signs box36647_0_gram223_run0 0 0 4 6 (-168634836135958) false = box36647_0_gram223_left := by decide +kernel

private def box36647_0_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram223_run0 0 0 4 6 (-168634836135958) true).map Grid.toRows)
private def box36647_0_gram223_right : Option (Grid 11) := box36647_0_gram223_rightRows.map Grid.ofRows
private theorem box36647_0_gram223_right_eq : splitChild? row36647Orientation.signs box36647_0_gram223_run0 0 0 4 6 (-168634836135958) true = box36647_0_gram223_right := by decide +kernel

private def box36647_0_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram223_left.bind (run row36647Orientation.signs 8 0x81a9a964a452425121a6618481a9a964a452425142a621a6618481a9a964a452425121a6618481a9a964a452425121a6618481a9a964986482a642a6a496a4658694))).map Grid.toRows)
private def box36647_0_gram224_run0 : Option (Grid 11) := box36647_0_gram224_run0Rows.map Grid.ofRows
private theorem box36647_0_gram224_run0_eq : (box36647_0_gram223_left.bind (run row36647Orientation.signs 8 0x81a9a964a452425121a6618481a9a964a452425142a621a6618481a9a964a452425121a6618481a9a964a452425121a6618481a9a964986482a642a6a496a4658694)) = box36647_0_gram224_run0 := by decide +kernel

private def box36647_0_gram224_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram224_run0.bind (run row36647Orientation.signs 8 0x81a9a964a452425121a6618481a9a964a452425142a621a6618481a9a964a452425121a6618481a9a964a452425121a66184))).map Grid.toRows)
private def box36647_0_gram224_run8 : Option (Grid 11) := box36647_0_gram224_run8Rows.map Grid.ofRows
private theorem box36647_0_gram224_run8_eq : (box36647_0_gram224_run0.bind (run row36647Orientation.signs 8 0x81a9a964a452425121a6618481a9a964a452425142a621a6618481a9a964a452425121a6618481a9a964a452425121a66184)) = box36647_0_gram224_run8 := by decide +kernel

private def box36647_0_gram224_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram224_run8.bind (run row36647Orientation.signs 8 0x81a9a964a452425121a6618481a9a964a452425142a621a6618481a9a964a4524251))).map Grid.toRows)
private def box36647_0_gram224_run16 : Option (Grid 11) := box36647_0_gram224_run16Rows.map Grid.ofRows
private theorem box36647_0_gram224_run16_eq : (box36647_0_gram224_run8.bind (run row36647Orientation.signs 8 0x81a9a964a452425121a6618481a9a964a452425142a621a6618481a9a964a4524251)) = box36647_0_gram224_run16 := by decide +kernel

private def box36647_0_gram224_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram224_run16.bind (run row36647Orientation.signs 8 0x81a9a964a452425121a6618481a9a964a452))).map Grid.toRows)
private def box36647_0_gram224_run24 : Option (Grid 11) := box36647_0_gram224_run24Rows.map Grid.ofRows
private theorem box36647_0_gram224_run24_eq : (box36647_0_gram224_run16.bind (run row36647Orientation.signs 8 0x81a9a964a452425121a6618481a9a964a452)) = box36647_0_gram224_run24 := by decide +kernel

private def box36647_0_gram224_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram224_run24.bind (run row36647Orientation.signs 1 0x81a9))).map Grid.toRows)
private def box36647_0_gram224_run32 : Option (Grid 11) := box36647_0_gram224_run32Rows.map Grid.ofRows
private theorem box36647_0_gram224_run32_eq : (box36647_0_gram224_run24.bind (run row36647Orientation.signs 1 0x81a9)) = box36647_0_gram224_run32 := by decide +kernel

private theorem box36647_0_gram224_run : box36647_0_gram223_left.bind (run row36647Orientation.signs 33 0x81a9a964a452425121a6618481a9a964a452425142a621a6618481a9a964a452425121a6618481a9a964a452425121a6618481a9a964986482a642a6a496a4658694) = box36647_0_gram224_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0x81a9a964a452425121a6618481a9a964a452425142a621a6618481a9a964a452425121a6618481a9a964a452425121a6618481a9a964986482a642a6a496a4658694 box36647_0_gram224_run0_eq (run_from_eq row36647Orientation.signs 8 17 0x81a9a964a452425121a6618481a9a964a452425142a621a6618481a9a964a452425121a6618481a9a964a452425121a66184 box36647_0_gram224_run8_eq (run_from_eq row36647Orientation.signs 8 9 0x81a9a964a452425121a6618481a9a964a452425142a621a6618481a9a964a4524251 box36647_0_gram224_run16_eq (run_from_eq row36647Orientation.signs 8 1 0x81a9a964a452425121a6618481a9a964a452 box36647_0_gram224_run24_eq (box36647_0_gram224_run32_eq))))

private def box36647_0_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram224_run32 0 0 4 5 (103602928984982) false).map Grid.toRows)
private def box36647_0_gram224_left : Option (Grid 11) := box36647_0_gram224_leftRows.map Grid.ofRows
private theorem box36647_0_gram224_left_eq : splitChild? row36647Orientation.signs box36647_0_gram224_run32 0 0 4 5 (103602928984982) false = box36647_0_gram224_left := by decide +kernel

private def box36647_0_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram224_run32 0 0 4 5 (103602928984982) true).map Grid.toRows)
private def box36647_0_gram224_right : Option (Grid 11) := box36647_0_gram224_rightRows.map Grid.ofRows
private theorem box36647_0_gram224_right_eq : splitChild? row36647Orientation.signs box36647_0_gram224_run32 0 0 4 5 (103602928984982) true = box36647_0_gram224_right := by decide +kernel

private def box36647_0_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram224_left.bind (run row36647Orientation.signs 5 0x65424251215442a6a465))).map Grid.toRows)
private def box36647_0_gram225_run0 : Option (Grid 11) := box36647_0_gram225_run0Rows.map Grid.ofRows
private theorem box36647_0_gram225_run0_eq : (box36647_0_gram224_left.bind (run row36647Orientation.signs 5 0x65424251215442a6a465)) = box36647_0_gram225_run0 := by decide +kernel

private theorem box36647_0_gram225_run : box36647_0_gram224_left.bind (run row36647Orientation.signs 5 0x65424251215442a6a465) = box36647_0_gram225_run0 :=
  box36647_0_gram225_run0_eq

def box36647_0_gram225 : Tree 11 := .close 5 0x65424251215442a6a465
private theorem box36647_0_gram225_checked : box36647_0_gram225.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram224_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram225_run (by decide +kernel)

private def box36647_0_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram224_right.bind (run row36647Orientation.signs 8 0x834243a1a3914391a9619361635143513120321063975397329782a672964296927686a576a591a4618495649264825481547692a46264526152a7428542654293a1a9613120321092a682a6429686a5a26586a492a491a461a4a462a452615285426542425185413120321081a9a9642154a452425142a621a6a46561849154))).map Grid.toRows)
private def box36647_0_gram226_run0 : Option (Grid 11) := box36647_0_gram226_run0Rows.map Grid.ofRows
private theorem box36647_0_gram226_run0_eq : (box36647_0_gram224_right.bind (run row36647Orientation.signs 8 0x834243a1a3914391a9619361635143513120321063975397329782a672964296927686a576a591a4618495649264825481547692a46264526152a7428542654293a1a9613120321092a682a6429686a5a26586a492a491a461a4a462a452615285426542425185413120321081a9a9642154a452425142a621a6a46561849154)) = box36647_0_gram226_run0 := by decide +kernel

private def box36647_0_gram226_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram226_run0.bind (run row36647Orientation.signs 8 0x834243a1a3914391a9619361635143513120321063975397329782a672964296927686a576a591a4618495649264825481547692a46264526152a7428542654293a1a9613120321092a682a6429686a5a26586a492a491a461a4a462a452615285426542425185413120321081a9a964))).map Grid.toRows)
private def box36647_0_gram226_run8 : Option (Grid 11) := box36647_0_gram226_run8Rows.map Grid.ofRows
private theorem box36647_0_gram226_run8_eq : (box36647_0_gram226_run0.bind (run row36647Orientation.signs 8 0x834243a1a3914391a9619361635143513120321063975397329782a672964296927686a576a591a4618495649264825481547692a46264526152a7428542654293a1a9613120321092a682a6429686a5a26586a492a491a461a4a462a452615285426542425185413120321081a9a964)) = box36647_0_gram226_run8 := by decide +kernel

private def box36647_0_gram226_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram226_run8.bind (run row36647Orientation.signs 8 0x834243a1a3914391a9619361635143513120321063975397329782a672964296927686a576a591a4618495649264825481547692a46264526152a7428542654293a1a9613120321092a682a6429686a5a26586a492a491a461a4a462a4526152))).map Grid.toRows)
private def box36647_0_gram226_run16 : Option (Grid 11) := box36647_0_gram226_run16Rows.map Grid.ofRows
private theorem box36647_0_gram226_run16_eq : (box36647_0_gram226_run8.bind (run row36647Orientation.signs 8 0x834243a1a3914391a9619361635143513120321063975397329782a672964296927686a576a591a4618495649264825481547692a46264526152a7428542654293a1a9613120321092a682a6429686a5a26586a492a491a461a4a462a4526152)) = box36647_0_gram226_run16 := by decide +kernel

private def box36647_0_gram226_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram226_run16.bind (run row36647Orientation.signs 8 0x834243a1a3914391a9619361635143513120321063975397329782a672964296927686a576a591a4618495649264825481547692a46264526152a7428542654293a1a9613120321092a682a6429686a5))).map Grid.toRows)
private def box36647_0_gram226_run24 : Option (Grid 11) := box36647_0_gram226_run24Rows.map Grid.ofRows
private theorem box36647_0_gram226_run24_eq : (box36647_0_gram226_run16.bind (run row36647Orientation.signs 8 0x834243a1a3914391a9619361635143513120321063975397329782a672964296927686a576a591a4618495649264825481547692a46264526152a7428542654293a1a9613120321092a682a6429686a5)) = box36647_0_gram226_run24 := by decide +kernel

private def box36647_0_gram226_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram226_run24.bind (run row36647Orientation.signs 8 0x834243a1a3914391a9619361635143513120321063975397329782a672964296927686a576a591a4618495649264825481547692a46264526152a74285426542))).map Grid.toRows)
private def box36647_0_gram226_run32 : Option (Grid 11) := box36647_0_gram226_run32Rows.map Grid.ofRows
private theorem box36647_0_gram226_run32_eq : (box36647_0_gram226_run24.bind (run row36647Orientation.signs 8 0x834243a1a3914391a9619361635143513120321063975397329782a672964296927686a576a591a4618495649264825481547692a46264526152a74285426542)) = box36647_0_gram226_run32 := by decide +kernel

private def box36647_0_gram226_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram226_run32.bind (run row36647Orientation.signs 8 0x834243a1a3914391a9619361635143513120321063975397329782a672964296927686a576a591a46184956492648254))).map Grid.toRows)
private def box36647_0_gram226_run40 : Option (Grid 11) := box36647_0_gram226_run40Rows.map Grid.ofRows
private theorem box36647_0_gram226_run40_eq : (box36647_0_gram226_run32.bind (run row36647Orientation.signs 8 0x834243a1a3914391a9619361635143513120321063975397329782a672964296927686a576a591a46184956492648254)) = box36647_0_gram226_run40 := by decide +kernel

private def box36647_0_gram226_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram226_run40.bind (run row36647Orientation.signs 8 0x834243a1a3914391a9619361635143513120321063975397329782a672964296))).map Grid.toRows)
private def box36647_0_gram226_run48 : Option (Grid 11) := box36647_0_gram226_run48Rows.map Grid.ofRows
private theorem box36647_0_gram226_run48_eq : (box36647_0_gram226_run40.bind (run row36647Orientation.signs 8 0x834243a1a3914391a9619361635143513120321063975397329782a672964296)) = box36647_0_gram226_run48 := by decide +kernel

private def box36647_0_gram226_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram226_run48.bind (run row36647Orientation.signs 8 0x834243a1a3914391a961936163514351))).map Grid.toRows)
private def box36647_0_gram226_run56 : Option (Grid 11) := box36647_0_gram226_run56Rows.map Grid.ofRows
private theorem box36647_0_gram226_run56_eq : (box36647_0_gram226_run48.bind (run row36647Orientation.signs 8 0x834243a1a3914391a961936163514351)) = box36647_0_gram226_run56 := by decide +kernel

private theorem box36647_0_gram226_run : box36647_0_gram224_right.bind (run row36647Orientation.signs 64 0x834243a1a3914391a9619361635143513120321063975397329782a672964296927686a576a591a4618495649264825481547692a46264526152a7428542654293a1a9613120321092a682a6429686a5a26586a492a491a461a4a462a452615285426542425185413120321081a9a9642154a452425142a621a6a46561849154) = box36647_0_gram226_run56 :=
  run_from_eq row36647Orientation.signs 8 56 0x834243a1a3914391a9619361635143513120321063975397329782a672964296927686a576a591a4618495649264825481547692a46264526152a7428542654293a1a9613120321092a682a6429686a5a26586a492a491a461a4a462a452615285426542425185413120321081a9a9642154a452425142a621a6a46561849154 box36647_0_gram226_run0_eq (run_from_eq row36647Orientation.signs 8 48 0x834243a1a3914391a9619361635143513120321063975397329782a672964296927686a576a591a4618495649264825481547692a46264526152a7428542654293a1a9613120321092a682a6429686a5a26586a492a491a461a4a462a452615285426542425185413120321081a9a964 box36647_0_gram226_run8_eq (run_from_eq row36647Orientation.signs 8 40 0x834243a1a3914391a9619361635143513120321063975397329782a672964296927686a576a591a4618495649264825481547692a46264526152a7428542654293a1a9613120321092a682a6429686a5a26586a492a491a461a4a462a4526152 box36647_0_gram226_run16_eq (run_from_eq row36647Orientation.signs 8 32 0x834243a1a3914391a9619361635143513120321063975397329782a672964296927686a576a591a4618495649264825481547692a46264526152a7428542654293a1a9613120321092a682a6429686a5 box36647_0_gram226_run24_eq (run_from_eq row36647Orientation.signs 8 24 0x834243a1a3914391a9619361635143513120321063975397329782a672964296927686a576a591a4618495649264825481547692a46264526152a74285426542 box36647_0_gram226_run32_eq (run_from_eq row36647Orientation.signs 8 16 0x834243a1a3914391a9619361635143513120321063975397329782a672964296927686a576a591a46184956492648254 box36647_0_gram226_run40_eq (run_from_eq row36647Orientation.signs 8 8 0x834243a1a3914391a9619361635143513120321063975397329782a672964296 box36647_0_gram226_run48_eq (box36647_0_gram226_run56_eq)))))))

def box36647_0_gram226 : Tree 11 := .close 64 0x834243a1a3914391a9619361635143513120321063975397329782a672964296927686a576a591a4618495649264825481547692a46264526152a7428542654293a1a9613120321092a682a6429686a5a26586a492a491a461a4a462a452615285426542425185413120321081a9a9642154a452425142a621a6a46561849154
private theorem box36647_0_gram226_checked : box36647_0_gram226.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram224_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram226_run (by decide +kernel)

def box36647_0_gram224 : Tree 11 := .split 33 0x81a9a964a452425121a6618481a9a964a452425142a621a6618481a9a964a452425121a6618481a9a964a452425121a6618481a9a964986482a642a6a496a4658694 4 5 (103602928984982) box36647_0_gram225 box36647_0_gram226
private theorem box36647_0_gram224_checked : box36647_0_gram224.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram223_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram224_run box36647_0_gram224_left_eq box36647_0_gram224_right_eq box36647_0_gram225_checked box36647_0_gram226_checked

private def box36647_0_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram223_right.bind (run row36647Orientation.signs 5 0x6542425142a621a66194))).map Grid.toRows)
private def box36647_0_gram227_run0 : Option (Grid 11) := box36647_0_gram227_run0Rows.map Grid.ofRows
private theorem box36647_0_gram227_run0_eq : (box36647_0_gram223_right.bind (run row36647Orientation.signs 5 0x6542425142a621a66194)) = box36647_0_gram227_run0 := by decide +kernel

private theorem box36647_0_gram227_run : box36647_0_gram223_right.bind (run row36647Orientation.signs 5 0x6542425142a621a66194) = box36647_0_gram227_run0 :=
  box36647_0_gram227_run0_eq

def box36647_0_gram227 : Tree 11 := .close 5 0x6542425142a621a66194
private theorem box36647_0_gram227_checked : box36647_0_gram227.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram223_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram227_run (by decide +kernel)

def box36647_0_gram223 : Tree 11 := .split 2 0x92a6a265 4 6 (-168634836135958) box36647_0_gram224 box36647_0_gram227
private theorem box36647_0_gram223_checked : box36647_0_gram223.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram219_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram223_run box36647_0_gram223_left_eq box36647_0_gram223_right_eq box36647_0_gram224_checked box36647_0_gram227_checked

def box36647_0_gram219 : Tree 11 := .split 1 0x9154 5 6 (64583784694397) box36647_0_gram220 box36647_0_gram223
private theorem box36647_0_gram219_checked : box36647_0_gram219.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram218_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram219_run box36647_0_gram219_left_eq box36647_0_gram219_right_eq box36647_0_gram220_checked box36647_0_gram223_checked

private def box36647_0_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram218_right.bind (run row36647Orientation.signs 4 0x91547154a4517451))).map Grid.toRows)
private def box36647_0_gram228_run0 : Option (Grid 11) := box36647_0_gram228_run0Rows.map Grid.ofRows
private theorem box36647_0_gram228_run0_eq : (box36647_0_gram218_right.bind (run row36647Orientation.signs 4 0x91547154a4517451)) = box36647_0_gram228_run0 := by decide +kernel

private theorem box36647_0_gram228_run : box36647_0_gram218_right.bind (run row36647Orientation.signs 4 0x91547154a4517451) = box36647_0_gram228_run0 :=
  box36647_0_gram228_run0_eq

private def box36647_0_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram228_run0 0 0 5 6 (64583784694397) false).map Grid.toRows)
private def box36647_0_gram228_left : Option (Grid 11) := box36647_0_gram228_leftRows.map Grid.ofRows
private theorem box36647_0_gram228_left_eq : splitChild? row36647Orientation.signs box36647_0_gram228_run0 0 0 5 6 (64583784694397) false = box36647_0_gram228_left := by decide +kernel

private def box36647_0_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram228_run0 0 0 5 6 (64583784694397) true).map Grid.toRows)
private def box36647_0_gram228_right : Option (Grid 11) := box36647_0_gram228_rightRows.map Grid.ofRows
private theorem box36647_0_gram228_right_eq : splitChild? row36647Orientation.signs box36647_0_gram228_run0 0 0 5 6 (64583784694397) true = box36647_0_gram228_right := by decide +kernel

private def box36647_0_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram228_left.bind (run row36647Orientation.signs 2 0x61a5a265))).map Grid.toRows)
private def box36647_0_gram229_run0 : Option (Grid 11) := box36647_0_gram229_run0Rows.map Grid.ofRows
private theorem box36647_0_gram229_run0_eq : (box36647_0_gram228_left.bind (run row36647Orientation.signs 2 0x61a5a265)) = box36647_0_gram229_run0 := by decide +kernel

private theorem box36647_0_gram229_run : box36647_0_gram228_left.bind (run row36647Orientation.signs 2 0x61a5a265) = box36647_0_gram229_run0 :=
  box36647_0_gram229_run0_eq

private def box36647_0_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram229_run0 0 0 4 6 (-168634836135958) false).map Grid.toRows)
private def box36647_0_gram229_left : Option (Grid 11) := box36647_0_gram229_leftRows.map Grid.ofRows
private theorem box36647_0_gram229_left_eq : splitChild? row36647Orientation.signs box36647_0_gram229_run0 0 0 4 6 (-168634836135958) false = box36647_0_gram229_left := by decide +kernel

private def box36647_0_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram229_run0 0 0 4 6 (-168634836135958) true).map Grid.toRows)
private def box36647_0_gram229_right : Option (Grid 11) := box36647_0_gram229_rightRows.map Grid.ofRows
private theorem box36647_0_gram229_right_eq : splitChild? row36647Orientation.signs box36647_0_gram229_run0 0 0 4 6 (-168634836135958) true = box36647_0_gram229_right := by decide +kernel

private def box36647_0_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram229_left.bind (run row36647Orientation.signs 8 0x31203210216561543120321092a62165618481a995a66152a96121a66184615281a921a992a6a964986482a642a6a4968694))).map Grid.toRows)
private def box36647_0_gram230_run0 : Option (Grid 11) := box36647_0_gram230_run0Rows.map Grid.ofRows
private theorem box36647_0_gram230_run0_eq : (box36647_0_gram229_left.bind (run row36647Orientation.signs 8 0x31203210216561543120321092a62165618481a995a66152a96121a66184615281a921a992a6a964986482a642a6a4968694)) = box36647_0_gram230_run0 := by decide +kernel

private def box36647_0_gram230_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram230_run0.bind (run row36647Orientation.signs 8 0x31203210216561543120321092a62165618481a995a66152a96121a66184615281a9))).map Grid.toRows)
private def box36647_0_gram230_run8 : Option (Grid 11) := box36647_0_gram230_run8Rows.map Grid.ofRows
private theorem box36647_0_gram230_run8_eq : (box36647_0_gram230_run0.bind (run row36647Orientation.signs 8 0x31203210216561543120321092a62165618481a995a66152a96121a66184615281a9)) = box36647_0_gram230_run8 := by decide +kernel

private def box36647_0_gram230_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram230_run8.bind (run row36647Orientation.signs 8 0x31203210216561543120321092a621656184))).map Grid.toRows)
private def box36647_0_gram230_run16 : Option (Grid 11) := box36647_0_gram230_run16Rows.map Grid.ofRows
private theorem box36647_0_gram230_run16_eq : (box36647_0_gram230_run8.bind (run row36647Orientation.signs 8 0x31203210216561543120321092a621656184)) = box36647_0_gram230_run16 := by decide +kernel

private def box36647_0_gram230_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram230_run16.bind (run row36647Orientation.signs 1 0x3120))).map Grid.toRows)
private def box36647_0_gram230_run24 : Option (Grid 11) := box36647_0_gram230_run24Rows.map Grid.ofRows
private theorem box36647_0_gram230_run24_eq : (box36647_0_gram230_run16.bind (run row36647Orientation.signs 1 0x3120)) = box36647_0_gram230_run24 := by decide +kernel

private theorem box36647_0_gram230_run : box36647_0_gram229_left.bind (run row36647Orientation.signs 25 0x31203210216561543120321092a62165618481a995a66152a96121a66184615281a921a992a6a964986482a642a6a4968694) = box36647_0_gram230_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x31203210216561543120321092a62165618481a995a66152a96121a66184615281a921a992a6a964986482a642a6a4968694 box36647_0_gram230_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x31203210216561543120321092a62165618481a995a66152a96121a66184615281a9 box36647_0_gram230_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x31203210216561543120321092a621656184 box36647_0_gram230_run16_eq (box36647_0_gram230_run24_eq)))

private def box36647_0_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram230_run24 0 0 4 5 (129615691845372) false).map Grid.toRows)
private def box36647_0_gram230_left : Option (Grid 11) := box36647_0_gram230_leftRows.map Grid.ofRows
private theorem box36647_0_gram230_left_eq : splitChild? row36647Orientation.signs box36647_0_gram230_run24 0 0 4 5 (129615691845372) false = box36647_0_gram230_left := by decide +kernel

private def box36647_0_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram230_run24 0 0 4 5 (129615691845372) true).map Grid.toRows)
private def box36647_0_gram230_right : Option (Grid 11) := box36647_0_gram230_rightRows.map Grid.ofRows
private theorem box36647_0_gram230_right_eq : splitChild? row36647Orientation.signs box36647_0_gram230_run24 0 0 4 5 (129615691845372) true = box36647_0_gram230_right := by decide +kernel

private def box36647_0_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram230_left.bind (run row36647Orientation.signs 8 0x749274828732324082a943a892a6a465426598648654a391a961645140515021312032102165825491546154937250424251854131203210))).map Grid.toRows)
private def box36647_0_gram231_run0 : Option (Grid 11) := box36647_0_gram231_run0Rows.map Grid.ofRows
private theorem box36647_0_gram231_run0_eq : (box36647_0_gram230_left.bind (run row36647Orientation.signs 8 0x749274828732324082a943a892a6a465426598648654a391a961645140515021312032102165825491546154937250424251854131203210)) = box36647_0_gram231_run0 := by decide +kernel

private def box36647_0_gram231_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram231_run0.bind (run row36647Orientation.signs 8 0x749274828732324082a943a892a6a465426598648654a391a9616451405150213120321021658254))).map Grid.toRows)
private def box36647_0_gram231_run8 : Option (Grid 11) := box36647_0_gram231_run8Rows.map Grid.ofRows
private theorem box36647_0_gram231_run8_eq : (box36647_0_gram231_run0.bind (run row36647Orientation.signs 8 0x749274828732324082a943a892a6a465426598648654a391a9616451405150213120321021658254)) = box36647_0_gram231_run8 := by decide +kernel

private def box36647_0_gram231_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram231_run8.bind (run row36647Orientation.signs 8 0x749274828732324082a943a892a6a465426598648654a391))).map Grid.toRows)
private def box36647_0_gram231_run16 : Option (Grid 11) := box36647_0_gram231_run16Rows.map Grid.ofRows
private theorem box36647_0_gram231_run16_eq : (box36647_0_gram231_run8.bind (run row36647Orientation.signs 8 0x749274828732324082a943a892a6a465426598648654a391)) = box36647_0_gram231_run16 := by decide +kernel

private def box36647_0_gram231_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram231_run16.bind (run row36647Orientation.signs 4 0x7492748287323240))).map Grid.toRows)
private def box36647_0_gram231_run24 : Option (Grid 11) := box36647_0_gram231_run24Rows.map Grid.ofRows
private theorem box36647_0_gram231_run24_eq : (box36647_0_gram231_run16.bind (run row36647Orientation.signs 4 0x7492748287323240)) = box36647_0_gram231_run24 := by decide +kernel

private theorem box36647_0_gram231_run : box36647_0_gram230_left.bind (run row36647Orientation.signs 28 0x749274828732324082a943a892a6a465426598648654a391a961645140515021312032102165825491546154937250424251854131203210) = box36647_0_gram231_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x749274828732324082a943a892a6a465426598648654a391a961645140515021312032102165825491546154937250424251854131203210 box36647_0_gram231_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x749274828732324082a943a892a6a465426598648654a391a9616451405150213120321021658254 box36647_0_gram231_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x749274828732324082a943a892a6a465426598648654a391 box36647_0_gram231_run16_eq (box36647_0_gram231_run24_eq)))

def box36647_0_gram231 : Tree 11 := .close 28 0x749274828732324082a943a892a6a465426598648654a391a961645140515021312032102165825491546154937250424251854131203210
private theorem box36647_0_gram231_checked : box36647_0_gram231.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram230_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram231_run (by decide +kernel)

private def box36647_0_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram230_right.bind (run row36647Orientation.signs 8 0x439243829372321082a9319792a642a6716591648254915493a17691a961956142518541312032107694915471546154a4517451))).map Grid.toRows)
private def box36647_0_gram232_run0 : Option (Grid 11) := box36647_0_gram232_run0Rows.map Grid.ofRows
private theorem box36647_0_gram232_run0_eq : (box36647_0_gram230_right.bind (run row36647Orientation.signs 8 0x439243829372321082a9319792a642a6716591648254915493a17691a961956142518541312032107694915471546154a4517451)) = box36647_0_gram232_run0 := by decide +kernel

private def box36647_0_gram232_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram232_run0.bind (run row36647Orientation.signs 8 0x439243829372321082a9319792a642a6716591648254915493a17691a961956142518541))).map Grid.toRows)
private def box36647_0_gram232_run8 : Option (Grid 11) := box36647_0_gram232_run8Rows.map Grid.ofRows
private theorem box36647_0_gram232_run8_eq : (box36647_0_gram232_run0.bind (run row36647Orientation.signs 8 0x439243829372321082a9319792a642a6716591648254915493a17691a961956142518541)) = box36647_0_gram232_run8 := by decide +kernel

private def box36647_0_gram232_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram232_run8.bind (run row36647Orientation.signs 8 0x439243829372321082a9319792a642a671659164))).map Grid.toRows)
private def box36647_0_gram232_run16 : Option (Grid 11) := box36647_0_gram232_run16Rows.map Grid.ofRows
private theorem box36647_0_gram232_run16_eq : (box36647_0_gram232_run8.bind (run row36647Orientation.signs 8 0x439243829372321082a9319792a642a671659164)) = box36647_0_gram232_run16 := by decide +kernel

private def box36647_0_gram232_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram232_run16.bind (run row36647Orientation.signs 2 0x43924382))).map Grid.toRows)
private def box36647_0_gram232_run24 : Option (Grid 11) := box36647_0_gram232_run24Rows.map Grid.ofRows
private theorem box36647_0_gram232_run24_eq : (box36647_0_gram232_run16.bind (run row36647Orientation.signs 2 0x43924382)) = box36647_0_gram232_run24 := by decide +kernel

private theorem box36647_0_gram232_run : box36647_0_gram230_right.bind (run row36647Orientation.signs 26 0x439243829372321082a9319792a642a6716591648254915493a17691a961956142518541312032107694915471546154a4517451) = box36647_0_gram232_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x439243829372321082a9319792a642a6716591648254915493a17691a961956142518541312032107694915471546154a4517451 box36647_0_gram232_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x439243829372321082a9319792a642a6716591648254915493a17691a961956142518541 box36647_0_gram232_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x439243829372321082a9319792a642a671659164 box36647_0_gram232_run16_eq (box36647_0_gram232_run24_eq)))

def box36647_0_gram232 : Tree 11 := .close 26 0x439243829372321082a9319792a642a6716591648254915493a17691a961956142518541312032107694915471546154a4517451
private theorem box36647_0_gram232_checked : box36647_0_gram232.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram230_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram232_run (by decide +kernel)

def box36647_0_gram230 : Tree 11 := .split 25 0x31203210216561543120321092a62165618481a995a66152a96121a66184615281a921a992a6a964986482a642a6a4968694 4 5 (129615691845372) box36647_0_gram231 box36647_0_gram232
private theorem box36647_0_gram230_checked : box36647_0_gram230.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram229_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram230_run box36647_0_gram230_left_eq box36647_0_gram230_right_eq box36647_0_gram231_checked box36647_0_gram232_checked

private def box36647_0_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram229_right.bind (run row36647Orientation.signs 8 0x6154546261526542425142a621a6a4656194))).map Grid.toRows)
private def box36647_0_gram233_run0 : Option (Grid 11) := box36647_0_gram233_run0Rows.map Grid.ofRows
private theorem box36647_0_gram233_run0_eq : (box36647_0_gram229_right.bind (run row36647Orientation.signs 8 0x6154546261526542425142a621a6a4656194)) = box36647_0_gram233_run0 := by decide +kernel

private def box36647_0_gram233_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram233_run0.bind (run row36647Orientation.signs 1 0x6154))).map Grid.toRows)
private def box36647_0_gram233_run8 : Option (Grid 11) := box36647_0_gram233_run8Rows.map Grid.ofRows
private theorem box36647_0_gram233_run8_eq : (box36647_0_gram233_run0.bind (run row36647Orientation.signs 1 0x6154)) = box36647_0_gram233_run8 := by decide +kernel

private theorem box36647_0_gram233_run : box36647_0_gram229_right.bind (run row36647Orientation.signs 9 0x6154546261526542425142a621a6a4656194) = box36647_0_gram233_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x6154546261526542425142a621a6a4656194 box36647_0_gram233_run0_eq (box36647_0_gram233_run8_eq)

def box36647_0_gram233 : Tree 11 := .close 9 0x6154546261526542425142a621a6a4656194
private theorem box36647_0_gram233_checked : box36647_0_gram233.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram229_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram233_run (by decide +kernel)

def box36647_0_gram229 : Tree 11 := .split 2 0x61a5a265 4 6 (-168634836135958) box36647_0_gram230 box36647_0_gram233
private theorem box36647_0_gram229_checked : box36647_0_gram229.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram228_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram229_run box36647_0_gram229_left_eq box36647_0_gram229_right_eq box36647_0_gram230_checked box36647_0_gram233_checked

private def box36647_0_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram228_right.bind (run row36647Orientation.signs 2 0x92a6a265))).map Grid.toRows)
private def box36647_0_gram234_run0 : Option (Grid 11) := box36647_0_gram234_run0Rows.map Grid.ofRows
private theorem box36647_0_gram234_run0_eq : (box36647_0_gram228_right.bind (run row36647Orientation.signs 2 0x92a6a265)) = box36647_0_gram234_run0 := by decide +kernel

private theorem box36647_0_gram234_run : box36647_0_gram228_right.bind (run row36647Orientation.signs 2 0x92a6a265) = box36647_0_gram234_run0 :=
  box36647_0_gram234_run0_eq

private def box36647_0_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram234_run0 0 0 4 6 (-168634836135958) false).map Grid.toRows)
private def box36647_0_gram234_left : Option (Grid 11) := box36647_0_gram234_leftRows.map Grid.ofRows
private theorem box36647_0_gram234_left_eq : splitChild? row36647Orientation.signs box36647_0_gram234_run0 0 0 4 6 (-168634836135958) false = box36647_0_gram234_left := by decide +kernel

private def box36647_0_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram234_run0 0 0 4 6 (-168634836135958) true).map Grid.toRows)
private def box36647_0_gram234_right : Option (Grid 11) := box36647_0_gram234_rightRows.map Grid.ofRows
private theorem box36647_0_gram234_right_eq : splitChild? row36647Orientation.signs box36647_0_gram234_run0 0 0 4 6 (-168634836135958) true = box36647_0_gram234_right := by decide +kernel

private def box36647_0_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram234_left.bind (run row36647Orientation.signs 8 0x723121303120321032973197927676a572a5a765769471547492745293a1a9614251312032107496927676a572a59164a7917691a961312032102165618491648691618491649154956181a96152a961312021a66184615281a921a9a964986442a6a49686947694))).map Grid.toRows)
private def box36647_0_gram235_run0 : Option (Grid 11) := box36647_0_gram235_run0Rows.map Grid.ofRows
private theorem box36647_0_gram235_run0_eq : (box36647_0_gram234_left.bind (run row36647Orientation.signs 8 0x723121303120321032973197927676a572a5a765769471547492745293a1a9614251312032107496927676a572a59164a7917691a961312032102165618491648691618491649154956181a96152a961312021a66184615281a921a9a964986442a6a49686947694)) = box36647_0_gram235_run0 := by decide +kernel

private def box36647_0_gram235_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram235_run0.bind (run row36647Orientation.signs 8 0x723121303120321032973197927676a572a5a765769471547492745293a1a9614251312032107496927676a572a59164a7917691a961312032102165618491648691618491649154956181a96152a961312021a661846152))).map Grid.toRows)
private def box36647_0_gram235_run8 : Option (Grid 11) := box36647_0_gram235_run8Rows.map Grid.ofRows
private theorem box36647_0_gram235_run8_eq : (box36647_0_gram235_run0.bind (run row36647Orientation.signs 8 0x723121303120321032973197927676a572a5a765769471547492745293a1a9614251312032107496927676a572a59164a7917691a961312032102165618491648691618491649154956181a96152a961312021a661846152)) = box36647_0_gram235_run8 := by decide +kernel

private def box36647_0_gram235_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram235_run8.bind (run row36647Orientation.signs 8 0x723121303120321032973197927676a572a5a765769471547492745293a1a9614251312032107496927676a572a59164a7917691a961312032102165618491648691618491649154))).map Grid.toRows)
private def box36647_0_gram235_run16 : Option (Grid 11) := box36647_0_gram235_run16Rows.map Grid.ofRows
private theorem box36647_0_gram235_run16_eq : (box36647_0_gram235_run8.bind (run row36647Orientation.signs 8 0x723121303120321032973197927676a572a5a765769471547492745293a1a9614251312032107496927676a572a59164a7917691a961312032102165618491648691618491649154)) = box36647_0_gram235_run16 := by decide +kernel

private def box36647_0_gram235_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram235_run16.bind (run row36647Orientation.signs 8 0x723121303120321032973197927676a572a5a765769471547492745293a1a9614251312032107496927676a572a59164a7917691a9613120))).map Grid.toRows)
private def box36647_0_gram235_run24 : Option (Grid 11) := box36647_0_gram235_run24Rows.map Grid.ofRows
private theorem box36647_0_gram235_run24_eq : (box36647_0_gram235_run16.bind (run row36647Orientation.signs 8 0x723121303120321032973197927676a572a5a765769471547492745293a1a9614251312032107496927676a572a59164a7917691a9613120)) = box36647_0_gram235_run24 := by decide +kernel

private def box36647_0_gram235_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram235_run24.bind (run row36647Orientation.signs 8 0x723121303120321032973197927676a572a5a765769471547492745293a1a9614251312032107496))).map Grid.toRows)
private def box36647_0_gram235_run32 : Option (Grid 11) := box36647_0_gram235_run32Rows.map Grid.ofRows
private theorem box36647_0_gram235_run32_eq : (box36647_0_gram235_run24.bind (run row36647Orientation.signs 8 0x723121303120321032973197927676a572a5a765769471547492745293a1a9614251312032107496)) = box36647_0_gram235_run32 := by decide +kernel

private def box36647_0_gram235_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram235_run32.bind (run row36647Orientation.signs 8 0x723121303120321032973197927676a572a5a76576947154))).map Grid.toRows)
private def box36647_0_gram235_run40 : Option (Grid 11) := box36647_0_gram235_run40Rows.map Grid.ofRows
private theorem box36647_0_gram235_run40_eq : (box36647_0_gram235_run32.bind (run row36647Orientation.signs 8 0x723121303120321032973197927676a572a5a76576947154)) = box36647_0_gram235_run40 := by decide +kernel

private def box36647_0_gram235_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram235_run40.bind (run row36647Orientation.signs 4 0x7231213031203210))).map Grid.toRows)
private def box36647_0_gram235_run48 : Option (Grid 11) := box36647_0_gram235_run48Rows.map Grid.ofRows
private theorem box36647_0_gram235_run48_eq : (box36647_0_gram235_run40.bind (run row36647Orientation.signs 4 0x7231213031203210)) = box36647_0_gram235_run48 := by decide +kernel

private theorem box36647_0_gram235_run : box36647_0_gram234_left.bind (run row36647Orientation.signs 52 0x723121303120321032973197927676a572a5a765769471547492745293a1a9614251312032107496927676a572a59164a7917691a961312032102165618491648691618491649154956181a96152a961312021a66184615281a921a9a964986442a6a49686947694) = box36647_0_gram235_run48 :=
  run_from_eq row36647Orientation.signs 8 44 0x723121303120321032973197927676a572a5a765769471547492745293a1a9614251312032107496927676a572a59164a7917691a961312032102165618491648691618491649154956181a96152a961312021a66184615281a921a9a964986442a6a49686947694 box36647_0_gram235_run0_eq (run_from_eq row36647Orientation.signs 8 36 0x723121303120321032973197927676a572a5a765769471547492745293a1a9614251312032107496927676a572a59164a7917691a961312032102165618491648691618491649154956181a96152a961312021a661846152 box36647_0_gram235_run8_eq (run_from_eq row36647Orientation.signs 8 28 0x723121303120321032973197927676a572a5a765769471547492745293a1a9614251312032107496927676a572a59164a7917691a961312032102165618491648691618491649154 box36647_0_gram235_run16_eq (run_from_eq row36647Orientation.signs 8 20 0x723121303120321032973197927676a572a5a765769471547492745293a1a9614251312032107496927676a572a59164a7917691a9613120 box36647_0_gram235_run24_eq (run_from_eq row36647Orientation.signs 8 12 0x723121303120321032973197927676a572a5a765769471547492745293a1a9614251312032107496 box36647_0_gram235_run32_eq (run_from_eq row36647Orientation.signs 8 4 0x723121303120321032973197927676a572a5a76576947154 box36647_0_gram235_run40_eq (box36647_0_gram235_run48_eq))))))

def box36647_0_gram235 : Tree 11 := .close 52 0x723121303120321032973197927676a572a5a765769471547492745293a1a9614251312032107496927676a572a59164a7917691a961312032102165618491648691618491649154956181a96152a961312021a66184615281a921a9a964986442a6a49686947694
private theorem box36647_0_gram235_checked : box36647_0_gram235.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram234_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram235_run (by decide +kernel)

private def box36647_0_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram234_right.bind (run row36647Orientation.signs 8 0x425142a6a465a26521546542425142a621a66194))).map Grid.toRows)
private def box36647_0_gram236_run0 : Option (Grid 11) := box36647_0_gram236_run0Rows.map Grid.ofRows
private theorem box36647_0_gram236_run0_eq : (box36647_0_gram234_right.bind (run row36647Orientation.signs 8 0x425142a6a465a26521546542425142a621a66194)) = box36647_0_gram236_run0 := by decide +kernel

private def box36647_0_gram236_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram236_run0.bind (run row36647Orientation.signs 2 0x425142a6))).map Grid.toRows)
private def box36647_0_gram236_run8 : Option (Grid 11) := box36647_0_gram236_run8Rows.map Grid.ofRows
private theorem box36647_0_gram236_run8_eq : (box36647_0_gram236_run0.bind (run row36647Orientation.signs 2 0x425142a6)) = box36647_0_gram236_run8 := by decide +kernel

private theorem box36647_0_gram236_run : box36647_0_gram234_right.bind (run row36647Orientation.signs 10 0x425142a6a465a26521546542425142a621a66194) = box36647_0_gram236_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x425142a6a465a26521546542425142a621a66194 box36647_0_gram236_run0_eq (box36647_0_gram236_run8_eq)

def box36647_0_gram236 : Tree 11 := .close 10 0x425142a6a465a26521546542425142a621a66194
private theorem box36647_0_gram236_checked : box36647_0_gram236.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram234_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram236_run (by decide +kernel)

def box36647_0_gram234 : Tree 11 := .split 2 0x92a6a265 4 6 (-168634836135958) box36647_0_gram235 box36647_0_gram236
private theorem box36647_0_gram234_checked : box36647_0_gram234.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram228_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram234_run box36647_0_gram234_left_eq box36647_0_gram234_right_eq box36647_0_gram235_checked box36647_0_gram236_checked

def box36647_0_gram228 : Tree 11 := .split 4 0x91547154a4517451 5 6 (64583784694397) box36647_0_gram229 box36647_0_gram234
private theorem box36647_0_gram228_checked : box36647_0_gram228.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram218_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram228_run box36647_0_gram228_left_eq box36647_0_gram228_right_eq box36647_0_gram229_checked box36647_0_gram234_checked

def box36647_0_gram218 : Tree 11 := .split 0 0x0 4 5 (116609310415177) box36647_0_gram219 box36647_0_gram228
private theorem box36647_0_gram218_checked : box36647_0_gram218.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram212_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram218_run box36647_0_gram218_left_eq box36647_0_gram218_right_eq box36647_0_gram219_checked box36647_0_gram228_checked

def box36647_0_gram212 : Tree 11 := .split 1 0xa496 5 6 (38571021834007) box36647_0_gram213 box36647_0_gram218
private theorem box36647_0_gram212_checked : box36647_0_gram212.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram211_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram212_run box36647_0_gram212_left_eq box36647_0_gram212_right_eq box36647_0_gram213_checked box36647_0_gram218_checked

private def box36647_0_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram211_right.bind (run row36647Orientation.signs 3 0x42a621a66194))).map Grid.toRows)
private def box36647_0_gram237_run0 : Option (Grid 11) := box36647_0_gram237_run0Rows.map Grid.ofRows
private theorem box36647_0_gram237_run0_eq : (box36647_0_gram211_right.bind (run row36647Orientation.signs 3 0x42a621a66194)) = box36647_0_gram237_run0 := by decide +kernel

private theorem box36647_0_gram237_run : box36647_0_gram211_right.bind (run row36647Orientation.signs 3 0x42a621a66194) = box36647_0_gram237_run0 :=
  box36647_0_gram237_run0_eq

private def box36647_0_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram237_run0 0 0 5 6 (38571021834007) false).map Grid.toRows)
private def box36647_0_gram237_left : Option (Grid 11) := box36647_0_gram237_leftRows.map Grid.ofRows
private theorem box36647_0_gram237_left_eq : splitChild? row36647Orientation.signs box36647_0_gram237_run0 0 0 5 6 (38571021834007) false = box36647_0_gram237_left := by decide +kernel

private def box36647_0_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram237_run0 0 0 5 6 (38571021834007) true).map Grid.toRows)
private def box36647_0_gram237_right : Option (Grid 11) := box36647_0_gram237_rightRows.map Grid.ofRows
private theorem box36647_0_gram237_right_eq : splitChild? row36647Orientation.signs box36647_0_gram237_run0 0 0 5 6 (38571021834007) true = box36647_0_gram237_right := by decide +kernel

private def box36647_0_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram237_left.bind (run row36647Orientation.signs 2 0x654161a5))).map Grid.toRows)
private def box36647_0_gram238_run0 : Option (Grid 11) := box36647_0_gram238_run0Rows.map Grid.ofRows
private theorem box36647_0_gram238_run0_eq : (box36647_0_gram237_left.bind (run row36647Orientation.signs 2 0x654161a5)) = box36647_0_gram238_run0 := by decide +kernel

private theorem box36647_0_gram238_run : box36647_0_gram237_left.bind (run row36647Orientation.signs 2 0x654161a5) = box36647_0_gram238_run0 :=
  box36647_0_gram238_run0_eq

def box36647_0_gram238 : Tree 11 := .close 2 0x654161a5
private theorem box36647_0_gram238_checked : box36647_0_gram238.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram237_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram238_run (by decide +kernel)

private def box36647_0_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram237_right.bind (run row36647Orientation.signs 2 0x21a66152))).map Grid.toRows)
private def box36647_0_gram239_run0 : Option (Grid 11) := box36647_0_gram239_run0Rows.map Grid.ofRows
private theorem box36647_0_gram239_run0_eq : (box36647_0_gram237_right.bind (run row36647Orientation.signs 2 0x21a66152)) = box36647_0_gram239_run0 := by decide +kernel

private theorem box36647_0_gram239_run : box36647_0_gram237_right.bind (run row36647Orientation.signs 2 0x21a66152) = box36647_0_gram239_run0 :=
  box36647_0_gram239_run0_eq

private def box36647_0_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram239_run0 0 0 4 5 (116609310415177) false).map Grid.toRows)
private def box36647_0_gram239_left : Option (Grid 11) := box36647_0_gram239_leftRows.map Grid.ofRows
private theorem box36647_0_gram239_left_eq : splitChild? row36647Orientation.signs box36647_0_gram239_run0 0 0 4 5 (116609310415177) false = box36647_0_gram239_left := by decide +kernel

private def box36647_0_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram239_run0 0 0 4 5 (116609310415177) true).map Grid.toRows)
private def box36647_0_gram239_right : Option (Grid 11) := box36647_0_gram239_rightRows.map Grid.ofRows
private theorem box36647_0_gram239_right_eq : splitChild? row36647Orientation.signs box36647_0_gram239_run0 0 0 4 5 (116609310415177) true = box36647_0_gram239_right := by decide +kernel

private def box36647_0_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram239_left.bind (run row36647Orientation.signs 4 0x5462645265424251))).map Grid.toRows)
private def box36647_0_gram240_run0 : Option (Grid 11) := box36647_0_gram240_run0Rows.map Grid.ofRows
private theorem box36647_0_gram240_run0_eq : (box36647_0_gram239_left.bind (run row36647Orientation.signs 4 0x5462645265424251)) = box36647_0_gram240_run0 := by decide +kernel

private theorem box36647_0_gram240_run : box36647_0_gram239_left.bind (run row36647Orientation.signs 4 0x5462645265424251) = box36647_0_gram240_run0 :=
  box36647_0_gram240_run0_eq

def box36647_0_gram240 : Tree 11 := .close 4 0x5462645265424251
private theorem box36647_0_gram240_checked : box36647_0_gram240.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram239_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram240_run (by decide +kernel)

private def box36647_0_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram239_right.bind (run row36647Orientation.signs 7 0x6542425142a621a661949154a451))).map Grid.toRows)
private def box36647_0_gram241_run0 : Option (Grid 11) := box36647_0_gram241_run0Rows.map Grid.ofRows
private theorem box36647_0_gram241_run0_eq : (box36647_0_gram239_right.bind (run row36647Orientation.signs 7 0x6542425142a621a661949154a451)) = box36647_0_gram241_run0 := by decide +kernel

private theorem box36647_0_gram241_run : box36647_0_gram239_right.bind (run row36647Orientation.signs 7 0x6542425142a621a661949154a451) = box36647_0_gram241_run0 :=
  box36647_0_gram241_run0_eq

def box36647_0_gram241 : Tree 11 := .close 7 0x6542425142a621a661949154a451
private theorem box36647_0_gram241_checked : box36647_0_gram241.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram239_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram241_run (by decide +kernel)

def box36647_0_gram239 : Tree 11 := .split 2 0x21a66152 4 5 (116609310415177) box36647_0_gram240 box36647_0_gram241
private theorem box36647_0_gram239_checked : box36647_0_gram239.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram237_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram239_run box36647_0_gram239_left_eq box36647_0_gram239_right_eq box36647_0_gram240_checked box36647_0_gram241_checked

def box36647_0_gram237 : Tree 11 := .split 3 0x42a621a66194 5 6 (38571021834007) box36647_0_gram238 box36647_0_gram239
private theorem box36647_0_gram237_checked : box36647_0_gram237.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram211_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram237_run box36647_0_gram237_left_eq box36647_0_gram237_right_eq box36647_0_gram238_checked box36647_0_gram239_checked

def box36647_0_gram211 : Tree 11 := .split 1 0x9154 4 6 (-142622073275568) box36647_0_gram212 box36647_0_gram237
theorem box36647_0_gram211_checked : box36647_0_gram211.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram210_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram211_run box36647_0_gram211_left_eq box36647_0_gram211_right_eq box36647_0_gram212_checked box36647_0_gram237_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
