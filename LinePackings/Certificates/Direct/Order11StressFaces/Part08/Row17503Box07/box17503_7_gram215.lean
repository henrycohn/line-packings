module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box07.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box07.Bounds

/-! # Gram checks for row 17503 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_7_gram215_run : box17503_7_gram214_left.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram214_left :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram214_left

private def box17503_7_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram214_left 0 0 8 10 (-121628468289458) false).map Grid.toRows)
private def box17503_7_gram215_left : Option (Grid 11) := box17503_7_gram215_leftRows.map Grid.ofRows
private theorem box17503_7_gram215_left_eq : splitChild? row17503Orientation.signs box17503_7_gram214_left 0 0 8 10 (-121628468289458) false = box17503_7_gram215_left := by decide +kernel

private def box17503_7_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram214_left 0 0 8 10 (-121628468289458) true).map Grid.toRows)
private def box17503_7_gram215_right : Option (Grid 11) := box17503_7_gram215_rightRows.map Grid.ofRows
private theorem box17503_7_gram215_right_eq : splitChild? row17503Orientation.signs box17503_7_gram214_left 0 0 8 10 (-121628468289458) true = box17503_7_gram215_right := by decide +kernel

private def box17503_7_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram215_left.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_7_gram216_run0 : Option (Grid 11) := box17503_7_gram216_run0Rows.map Grid.ofRows
private theorem box17503_7_gram216_run0_eq : (box17503_7_gram215_left.bind (run row17503Orientation.signs 1 0xa285)) = box17503_7_gram216_run0 := by decide +kernel

private theorem box17503_7_gram216_run : box17503_7_gram215_left.bind (run row17503Orientation.signs 1 0xa285) = box17503_7_gram216_run0 :=
  box17503_7_gram216_run0_eq

private def box17503_7_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram216_run0 0 0 1 8 (173097215861337) false).map Grid.toRows)
private def box17503_7_gram216_left : Option (Grid 11) := box17503_7_gram216_leftRows.map Grid.ofRows
private theorem box17503_7_gram216_left_eq : splitChild? row17503Orientation.signs box17503_7_gram216_run0 0 0 1 8 (173097215861337) false = box17503_7_gram216_left := by decide +kernel

private def box17503_7_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram216_run0 0 0 1 8 (173097215861337) true).map Grid.toRows)
private def box17503_7_gram216_right : Option (Grid 11) := box17503_7_gram216_rightRows.map Grid.ofRows
private theorem box17503_7_gram216_right_eq : splitChild? row17503Orientation.signs box17503_7_gram216_run0 0 0 1 8 (173097215861337) true = box17503_7_gram216_right := by decide +kernel

private def box17503_7_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram216_left.bind (run row17503Orientation.signs 4 0x4031438184a18031))).map Grid.toRows)
private def box17503_7_gram217_run0 : Option (Grid 11) := box17503_7_gram217_run0Rows.map Grid.ofRows
private theorem box17503_7_gram217_run0_eq : (box17503_7_gram216_left.bind (run row17503Orientation.signs 4 0x4031438184a18031)) = box17503_7_gram217_run0 := by decide +kernel

private theorem box17503_7_gram217_run : box17503_7_gram216_left.bind (run row17503Orientation.signs 4 0x4031438184a18031) = box17503_7_gram217_run0 :=
  box17503_7_gram217_run0_eq

private def box17503_7_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram217_run0 0 0 1 10 (58271646482075) false).map Grid.toRows)
private def box17503_7_gram217_left : Option (Grid 11) := box17503_7_gram217_leftRows.map Grid.ofRows
private theorem box17503_7_gram217_left_eq : splitChild? row17503Orientation.signs box17503_7_gram217_run0 0 0 1 10 (58271646482075) false = box17503_7_gram217_left := by decide +kernel

private def box17503_7_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram217_run0 0 0 1 10 (58271646482075) true).map Grid.toRows)
private def box17503_7_gram217_right : Option (Grid 11) := box17503_7_gram217_rightRows.map Grid.ofRows
private theorem box17503_7_gram217_right_eq : splitChild? row17503Orientation.signs box17503_7_gram217_run0 0 0 1 10 (58271646482075) true = box17503_7_gram217_right := by decide +kernel

private def box17503_7_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram217_left.bind (run row17503Orientation.signs 7 0x75a1512075a851a850a8a081a041))).map Grid.toRows)
private def box17503_7_gram218_run0 : Option (Grid 11) := box17503_7_gram218_run0Rows.map Grid.ofRows
private theorem box17503_7_gram218_run0_eq : (box17503_7_gram217_left.bind (run row17503Orientation.signs 7 0x75a1512075a851a850a8a081a041)) = box17503_7_gram218_run0 := by decide +kernel

private theorem box17503_7_gram218_run : box17503_7_gram217_left.bind (run row17503Orientation.signs 7 0x75a1512075a851a850a8a081a041) = box17503_7_gram218_run0 :=
  box17503_7_gram218_run0_eq

private def box17503_7_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram218_run0 0 0 8 10 (-134299832650934) false).map Grid.toRows)
private def box17503_7_gram218_left : Option (Grid 11) := box17503_7_gram218_leftRows.map Grid.ofRows
private theorem box17503_7_gram218_left_eq : splitChild? row17503Orientation.signs box17503_7_gram218_run0 0 0 8 10 (-134299832650934) false = box17503_7_gram218_left := by decide +kernel

private def box17503_7_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram218_run0 0 0 8 10 (-134299832650934) true).map Grid.toRows)
private def box17503_7_gram218_right : Option (Grid 11) := box17503_7_gram218_rightRows.map Grid.ofRows
private theorem box17503_7_gram218_right_eq : splitChild? row17503Orientation.signs box17503_7_gram218_run0 0 0 8 10 (-134299832650934) true = box17503_7_gram218_right := by decide +kernel

private def box17503_7_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram218_left.bind (run row17503Orientation.signs 8 0x312021a932a89276a285725182a021a097a175a19781a25151a8518787a182a5a984918487a384a1a381a081))).map Grid.toRows)
private def box17503_7_gram219_run0 : Option (Grid 11) := box17503_7_gram219_run0Rows.map Grid.ofRows
private theorem box17503_7_gram219_run0_eq : (box17503_7_gram218_left.bind (run row17503Orientation.signs 8 0x312021a932a89276a285725182a021a097a175a19781a25151a8518787a182a5a984918487a384a1a381a081)) = box17503_7_gram219_run0 := by decide +kernel

private def box17503_7_gram219_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram219_run0.bind (run row17503Orientation.signs 8 0x312021a932a89276a285725182a021a097a175a19781a25151a85187))).map Grid.toRows)
private def box17503_7_gram219_run8 : Option (Grid 11) := box17503_7_gram219_run8Rows.map Grid.ofRows
private theorem box17503_7_gram219_run8_eq : (box17503_7_gram219_run0.bind (run row17503Orientation.signs 8 0x312021a932a89276a285725182a021a097a175a19781a25151a85187)) = box17503_7_gram219_run8 := by decide +kernel

private def box17503_7_gram219_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram219_run8.bind (run row17503Orientation.signs 6 0x312021a932a89276a2857251))).map Grid.toRows)
private def box17503_7_gram219_run16 : Option (Grid 11) := box17503_7_gram219_run16Rows.map Grid.ofRows
private theorem box17503_7_gram219_run16_eq : (box17503_7_gram219_run8.bind (run row17503Orientation.signs 6 0x312021a932a89276a2857251)) = box17503_7_gram219_run16 := by decide +kernel

private theorem box17503_7_gram219_run : box17503_7_gram218_left.bind (run row17503Orientation.signs 22 0x312021a932a89276a285725182a021a097a175a19781a25151a8518787a182a5a984918487a384a1a381a081) = box17503_7_gram219_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x312021a932a89276a285725182a021a097a175a19781a25151a8518787a182a5a984918487a384a1a381a081 box17503_7_gram219_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x312021a932a89276a285725182a021a097a175a19781a25151a85187 box17503_7_gram219_run8_eq (box17503_7_gram219_run16_eq))

def box17503_7_gram219 : Tree 11 := .close 22 0x312021a932a89276a285725182a021a097a175a19781a25151a8518787a182a5a984918487a384a1a381a081
private theorem box17503_7_gram219_checked : box17503_7_gram219.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram218_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram219_run (by decide +kernel)

private def box17503_7_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram218_right.bind (run row17503Orientation.signs 8 0x21a77296a28592a19781a25182a021a0a08787a1a25151a870a85187a984918487a384a1a381a081))).map Grid.toRows)
private def box17503_7_gram220_run0 : Option (Grid 11) := box17503_7_gram220_run0Rows.map Grid.ofRows
private theorem box17503_7_gram220_run0_eq : (box17503_7_gram218_right.bind (run row17503Orientation.signs 8 0x21a77296a28592a19781a25182a021a0a08787a1a25151a870a85187a984918487a384a1a381a081)) = box17503_7_gram220_run0 := by decide +kernel

private def box17503_7_gram220_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram220_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a19781a25182a021a0a08787a1a25151a8))).map Grid.toRows)
private def box17503_7_gram220_run8 : Option (Grid 11) := box17503_7_gram220_run8Rows.map Grid.ofRows
private theorem box17503_7_gram220_run8_eq : (box17503_7_gram220_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a19781a25182a021a0a08787a1a25151a8)) = box17503_7_gram220_run8 := by decide +kernel

private def box17503_7_gram220_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram220_run8.bind (run row17503Orientation.signs 4 0x21a77296a28592a1))).map Grid.toRows)
private def box17503_7_gram220_run16 : Option (Grid 11) := box17503_7_gram220_run16Rows.map Grid.ofRows
private theorem box17503_7_gram220_run16_eq : (box17503_7_gram220_run8.bind (run row17503Orientation.signs 4 0x21a77296a28592a1)) = box17503_7_gram220_run16 := by decide +kernel

private theorem box17503_7_gram220_run : box17503_7_gram218_right.bind (run row17503Orientation.signs 20 0x21a77296a28592a19781a25182a021a0a08787a1a25151a870a85187a984918487a384a1a381a081) = box17503_7_gram220_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x21a77296a28592a19781a25182a021a0a08787a1a25151a870a85187a984918487a384a1a381a081 box17503_7_gram220_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x21a77296a28592a19781a25182a021a0a08787a1a25151a8 box17503_7_gram220_run8_eq (box17503_7_gram220_run16_eq))

def box17503_7_gram220 : Tree 11 := .close 20 0x21a77296a28592a19781a25182a021a0a08787a1a25151a870a85187a984918487a384a1a381a081
private theorem box17503_7_gram220_checked : box17503_7_gram220.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram218_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram220_run (by decide +kernel)

def box17503_7_gram218 : Tree 11 := .split 7 0x75a1512075a851a850a8a081a041 8 10 (-134299832650934) box17503_7_gram219 box17503_7_gram220
private theorem box17503_7_gram218_checked : box17503_7_gram218.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram217_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram218_run box17503_7_gram218_left_eq box17503_7_gram218_right_eq box17503_7_gram219_checked box17503_7_gram220_checked

private def box17503_7_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram217_right.bind (run row17503Orientation.signs 5 0xa0414031438184a1a371))).map Grid.toRows)
private def box17503_7_gram221_run0 : Option (Grid 11) := box17503_7_gram221_run0Rows.map Grid.ofRows
private theorem box17503_7_gram221_run0_eq : (box17503_7_gram217_right.bind (run row17503Orientation.signs 5 0xa0414031438184a1a371)) = box17503_7_gram221_run0 := by decide +kernel

private theorem box17503_7_gram221_run : box17503_7_gram217_right.bind (run row17503Orientation.signs 5 0xa0414031438184a1a371) = box17503_7_gram221_run0 :=
  box17503_7_gram221_run0_eq

private def box17503_7_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram221_run0 0 0 8 10 (-134299832650934) false).map Grid.toRows)
private def box17503_7_gram221_left : Option (Grid 11) := box17503_7_gram221_leftRows.map Grid.ofRows
private theorem box17503_7_gram221_left_eq : splitChild? row17503Orientation.signs box17503_7_gram221_run0 0 0 8 10 (-134299832650934) false = box17503_7_gram221_left := by decide +kernel

private def box17503_7_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram221_run0 0 0 8 10 (-134299832650934) true).map Grid.toRows)
private def box17503_7_gram221_right : Option (Grid 11) := box17503_7_gram221_rightRows.map Grid.ofRows
private theorem box17503_7_gram221_right_eq : splitChild? row17503Orientation.signs box17503_7_gram221_run0 0 0 8 10 (-134299832650934) true = box17503_7_gram221_right := by decide +kernel

private def box17503_7_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram221_left.bind (run row17503Orientation.signs 4 0x512050a8a285a081))).map Grid.toRows)
private def box17503_7_gram222_run0 : Option (Grid 11) := box17503_7_gram222_run0Rows.map Grid.ofRows
private theorem box17503_7_gram222_run0_eq : (box17503_7_gram221_left.bind (run row17503Orientation.signs 4 0x512050a8a285a081)) = box17503_7_gram222_run0 := by decide +kernel

private theorem box17503_7_gram222_run : box17503_7_gram221_left.bind (run row17503Orientation.signs 4 0x512050a8a285a081) = box17503_7_gram222_run0 :=
  box17503_7_gram222_run0_eq

private def box17503_7_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram222_run0 0 0 1 8 (160817496562848) false).map Grid.toRows)
private def box17503_7_gram222_left : Option (Grid 11) := box17503_7_gram222_leftRows.map Grid.ofRows
private theorem box17503_7_gram222_left_eq : splitChild? row17503Orientation.signs box17503_7_gram222_run0 0 0 1 8 (160817496562848) false = box17503_7_gram222_left := by decide +kernel

private def box17503_7_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram222_run0 0 0 1 8 (160817496562848) true).map Grid.toRows)
private def box17503_7_gram222_right : Option (Grid 11) := box17503_7_gram222_rightRows.map Grid.ofRows
private theorem box17503_7_gram222_right_eq : splitChild? row17503Orientation.signs box17503_7_gram222_run0 0 0 1 8 (160817496562848) true = box17503_7_gram222_right := by decide +kernel

private def box17503_7_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram222_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a021a051a8a984918484a1a0818031))).map Grid.toRows)
private def box17503_7_gram223_run0 : Option (Grid 11) := box17503_7_gram223_run0Rows.map Grid.ofRows
private theorem box17503_7_gram223_run0_eq : (box17503_7_gram222_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a021a051a8a984918484a1a0818031)) = box17503_7_gram223_run0 := by decide +kernel

private def box17503_7_gram223_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram223_run0.bind (run row17503Orientation.signs 6 0x21a77296a28597a192a1a251))).map Grid.toRows)
private def box17503_7_gram223_run8 : Option (Grid 11) := box17503_7_gram223_run8Rows.map Grid.ofRows
private theorem box17503_7_gram223_run8_eq : (box17503_7_gram223_run0.bind (run row17503Orientation.signs 6 0x21a77296a28597a192a1a251)) = box17503_7_gram223_run8 := by decide +kernel

private theorem box17503_7_gram223_run : box17503_7_gram222_left.bind (run row17503Orientation.signs 14 0x21a77296a28597a192a1a25182a021a051a8a984918484a1a0818031) = box17503_7_gram223_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x21a77296a28597a192a1a25182a021a051a8a984918484a1a0818031 box17503_7_gram223_run0_eq (box17503_7_gram223_run8_eq)

def box17503_7_gram223 : Tree 11 := .close 14 0x21a77296a28597a192a1a25182a021a051a8a984918484a1a0818031
private theorem box17503_7_gram223_checked : box17503_7_gram223.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram222_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram223_run (by decide +kernel)

private def box17503_7_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram222_right.bind (run row17503Orientation.signs 8 0x21a921a77296927697a192a172a1a251a94121a051a8918484a1a0818031))).map Grid.toRows)
private def box17503_7_gram224_run0 : Option (Grid 11) := box17503_7_gram224_run0Rows.map Grid.ofRows
private theorem box17503_7_gram224_run0_eq : (box17503_7_gram222_right.bind (run row17503Orientation.signs 8 0x21a921a77296927697a192a172a1a251a94121a051a8918484a1a0818031)) = box17503_7_gram224_run0 := by decide +kernel

private def box17503_7_gram224_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram224_run0.bind (run row17503Orientation.signs 7 0x21a921a77296927697a192a172a1))).map Grid.toRows)
private def box17503_7_gram224_run8 : Option (Grid 11) := box17503_7_gram224_run8Rows.map Grid.ofRows
private theorem box17503_7_gram224_run8_eq : (box17503_7_gram224_run0.bind (run row17503Orientation.signs 7 0x21a921a77296927697a192a172a1)) = box17503_7_gram224_run8 := by decide +kernel

private theorem box17503_7_gram224_run : box17503_7_gram222_right.bind (run row17503Orientation.signs 15 0x21a921a77296927697a192a172a1a251a94121a051a8918484a1a0818031) = box17503_7_gram224_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x21a921a77296927697a192a172a1a251a94121a051a8918484a1a0818031 box17503_7_gram224_run0_eq (box17503_7_gram224_run8_eq)

def box17503_7_gram224 : Tree 11 := .close 15 0x21a921a77296927697a192a172a1a251a94121a051a8918484a1a0818031
private theorem box17503_7_gram224_checked : box17503_7_gram224.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram222_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram224_run (by decide +kernel)

def box17503_7_gram222 : Tree 11 := .split 4 0x512050a8a285a081 1 8 (160817496562848) box17503_7_gram223 box17503_7_gram224
private theorem box17503_7_gram222_checked : box17503_7_gram222.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram221_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram222_run box17503_7_gram222_left_eq box17503_7_gram222_right_eq box17503_7_gram223_checked box17503_7_gram224_checked

private def box17503_7_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram221_right.bind (run row17503Orientation.signs 8 0x21a77296a28582942194924391a242a182a042a021a0324042989276a2859781725182a042a021a0518782a575a1a25151a89384518387a153a8918487a384a140a1a381a081))).map Grid.toRows)
private def box17503_7_gram225_run0 : Option (Grid 11) := box17503_7_gram225_run0Rows.map Grid.ofRows
private theorem box17503_7_gram225_run0_eq : (box17503_7_gram221_right.bind (run row17503Orientation.signs 8 0x21a77296a28582942194924391a242a182a042a021a0324042989276a2859781725182a042a021a0518782a575a1a25151a89384518387a153a8918487a384a140a1a381a081)) = box17503_7_gram225_run0 := by decide +kernel

private def box17503_7_gram225_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram225_run0.bind (run row17503Orientation.signs 8 0x21a77296a28582942194924391a242a182a042a021a0324042989276a2859781725182a042a021a0518782a575a1a25151a893845183))).map Grid.toRows)
private def box17503_7_gram225_run8 : Option (Grid 11) := box17503_7_gram225_run8Rows.map Grid.ofRows
private theorem box17503_7_gram225_run8_eq : (box17503_7_gram225_run0.bind (run row17503Orientation.signs 8 0x21a77296a28582942194924391a242a182a042a021a0324042989276a2859781725182a042a021a0518782a575a1a25151a893845183)) = box17503_7_gram225_run8 := by decide +kernel

private def box17503_7_gram225_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram225_run8.bind (run row17503Orientation.signs 8 0x21a77296a28582942194924391a242a182a042a021a0324042989276a2859781725182a042a0))).map Grid.toRows)
private def box17503_7_gram225_run16 : Option (Grid 11) := box17503_7_gram225_run16Rows.map Grid.ofRows
private theorem box17503_7_gram225_run16_eq : (box17503_7_gram225_run8.bind (run row17503Orientation.signs 8 0x21a77296a28582942194924391a242a182a042a021a0324042989276a2859781725182a042a0)) = box17503_7_gram225_run16 := by decide +kernel

private def box17503_7_gram225_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram225_run16.bind (run row17503Orientation.signs 8 0x21a77296a28582942194924391a242a182a042a021a0))).map Grid.toRows)
private def box17503_7_gram225_run24 : Option (Grid 11) := box17503_7_gram225_run24Rows.map Grid.ofRows
private theorem box17503_7_gram225_run24_eq : (box17503_7_gram225_run16.bind (run row17503Orientation.signs 8 0x21a77296a28582942194924391a242a182a042a021a0)) = box17503_7_gram225_run24 := by decide +kernel

private def box17503_7_gram225_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram225_run24.bind (run row17503Orientation.signs 3 0x21a77296a285))).map Grid.toRows)
private def box17503_7_gram225_run32 : Option (Grid 11) := box17503_7_gram225_run32Rows.map Grid.ofRows
private theorem box17503_7_gram225_run32_eq : (box17503_7_gram225_run24.bind (run row17503Orientation.signs 3 0x21a77296a285)) = box17503_7_gram225_run32 := by decide +kernel

private theorem box17503_7_gram225_run : box17503_7_gram221_right.bind (run row17503Orientation.signs 35 0x21a77296a28582942194924391a242a182a042a021a0324042989276a2859781725182a042a021a0518782a575a1a25151a89384518387a153a8918487a384a140a1a381a081) = box17503_7_gram225_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x21a77296a28582942194924391a242a182a042a021a0324042989276a2859781725182a042a021a0518782a575a1a25151a89384518387a153a8918487a384a140a1a381a081 box17503_7_gram225_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x21a77296a28582942194924391a242a182a042a021a0324042989276a2859781725182a042a021a0518782a575a1a25151a893845183 box17503_7_gram225_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x21a77296a28582942194924391a242a182a042a021a0324042989276a2859781725182a042a0 box17503_7_gram225_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x21a77296a28582942194924391a242a182a042a021a0 box17503_7_gram225_run24_eq (box17503_7_gram225_run32_eq))))

def box17503_7_gram225 : Tree 11 := .close 35 0x21a77296a28582942194924391a242a182a042a021a0324042989276a2859781725182a042a021a0518782a575a1a25151a89384518387a153a8918487a384a140a1a381a081
private theorem box17503_7_gram225_checked : box17503_7_gram225.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram221_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram225_run (by decide +kernel)

def box17503_7_gram221 : Tree 11 := .split 5 0xa0414031438184a1a371 8 10 (-134299832650934) box17503_7_gram222 box17503_7_gram225
private theorem box17503_7_gram221_checked : box17503_7_gram221.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram217_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram221_run box17503_7_gram221_left_eq box17503_7_gram221_right_eq box17503_7_gram222_checked box17503_7_gram225_checked

def box17503_7_gram217 : Tree 11 := .split 4 0x4031438184a18031 1 10 (58271646482075) box17503_7_gram218 box17503_7_gram221
private theorem box17503_7_gram217_checked : box17503_7_gram217.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram216_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram217_run box17503_7_gram217_left_eq box17503_7_gram217_right_eq box17503_7_gram218_checked box17503_7_gram221_checked

private def box17503_7_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram216_right.bind (run row17503Orientation.signs 3 0xa08184318031))).map Grid.toRows)
private def box17503_7_gram226_run0 : Option (Grid 11) := box17503_7_gram226_run0Rows.map Grid.ofRows
private theorem box17503_7_gram226_run0_eq : (box17503_7_gram216_right.bind (run row17503Orientation.signs 3 0xa08184318031)) = box17503_7_gram226_run0 := by decide +kernel

private theorem box17503_7_gram226_run : box17503_7_gram216_right.bind (run row17503Orientation.signs 3 0xa08184318031) = box17503_7_gram226_run0 :=
  box17503_7_gram226_run0_eq

private def box17503_7_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram226_run0 0 0 1 10 (58271646482075) false).map Grid.toRows)
private def box17503_7_gram226_left : Option (Grid 11) := box17503_7_gram226_leftRows.map Grid.ofRows
private theorem box17503_7_gram226_left_eq : splitChild? row17503Orientation.signs box17503_7_gram226_run0 0 0 1 10 (58271646482075) false = box17503_7_gram226_left := by decide +kernel

private def box17503_7_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram226_run0 0 0 1 10 (58271646482075) true).map Grid.toRows)
private def box17503_7_gram226_right : Option (Grid 11) := box17503_7_gram226_rightRows.map Grid.ofRows
private theorem box17503_7_gram226_right_eq : splitChild? row17503Orientation.signs box17503_7_gram226_run0 0 0 1 10 (58271646482075) true = box17503_7_gram226_right := by decide +kernel

private theorem box17503_7_gram227_run : box17503_7_gram226_left.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram226_left :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram226_left

private def box17503_7_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram226_left 0 0 8 10 (-134299832650934) false).map Grid.toRows)
private def box17503_7_gram227_left : Option (Grid 11) := box17503_7_gram227_leftRows.map Grid.ofRows
private theorem box17503_7_gram227_left_eq : splitChild? row17503Orientation.signs box17503_7_gram226_left 0 0 8 10 (-134299832650934) false = box17503_7_gram227_left := by decide +kernel

private def box17503_7_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram226_left 0 0 8 10 (-134299832650934) true).map Grid.toRows)
private def box17503_7_gram227_right : Option (Grid 11) := box17503_7_gram227_rightRows.map Grid.ofRows
private theorem box17503_7_gram227_right_eq : splitChild? row17503Orientation.signs box17503_7_gram226_left 0 0 8 10 (-134299832650934) true = box17503_7_gram227_right := by decide +kernel

private def box17503_7_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram227_left.bind (run row17503Orientation.signs 8 0x512050a8a041403143819041a285918484a140a1a081))).map Grid.toRows)
private def box17503_7_gram228_run0 : Option (Grid 11) := box17503_7_gram228_run0Rows.map Grid.ofRows
private theorem box17503_7_gram228_run0_eq : (box17503_7_gram227_left.bind (run row17503Orientation.signs 8 0x512050a8a041403143819041a285918484a140a1a081)) = box17503_7_gram228_run0 := by decide +kernel

private def box17503_7_gram228_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram228_run0.bind (run row17503Orientation.signs 3 0x512050a8a041))).map Grid.toRows)
private def box17503_7_gram228_run8 : Option (Grid 11) := box17503_7_gram228_run8Rows.map Grid.ofRows
private theorem box17503_7_gram228_run8_eq : (box17503_7_gram228_run0.bind (run row17503Orientation.signs 3 0x512050a8a041)) = box17503_7_gram228_run8 := by decide +kernel

private theorem box17503_7_gram228_run : box17503_7_gram227_left.bind (run row17503Orientation.signs 11 0x512050a8a041403143819041a285918484a140a1a081) = box17503_7_gram228_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x512050a8a041403143819041a285918484a140a1a081 box17503_7_gram228_run0_eq (box17503_7_gram228_run8_eq)

private def box17503_7_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram228_run8 0 0 1 8 (185376935159826) false).map Grid.toRows)
private def box17503_7_gram228_left : Option (Grid 11) := box17503_7_gram228_leftRows.map Grid.ofRows
private theorem box17503_7_gram228_left_eq : splitChild? row17503Orientation.signs box17503_7_gram228_run8 0 0 1 8 (185376935159826) false = box17503_7_gram228_left := by decide +kernel

private def box17503_7_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram228_run8 0 0 1 8 (185376935159826) true).map Grid.toRows)
private def box17503_7_gram228_right : Option (Grid 11) := box17503_7_gram228_rightRows.map Grid.ofRows
private theorem box17503_7_gram228_right_eq : splitChild? row17503Orientation.signs box17503_7_gram228_run8 0 0 1 8 (185376935159826) true = box17503_7_gram228_right := by decide +kernel

private def box17503_7_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram228_left.bind (run row17503Orientation.signs 8 0x729697a192a172a1a25121a0a98051a8908484a190a1a981a0818031))).map Grid.toRows)
private def box17503_7_gram229_run0 : Option (Grid 11) := box17503_7_gram229_run0Rows.map Grid.ofRows
private theorem box17503_7_gram229_run0_eq : (box17503_7_gram228_left.bind (run row17503Orientation.signs 8 0x729697a192a172a1a25121a0a98051a8908484a190a1a981a0818031)) = box17503_7_gram229_run0 := by decide +kernel

private def box17503_7_gram229_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram229_run0.bind (run row17503Orientation.signs 6 0x729697a192a172a1a25121a0))).map Grid.toRows)
private def box17503_7_gram229_run8 : Option (Grid 11) := box17503_7_gram229_run8Rows.map Grid.ofRows
private theorem box17503_7_gram229_run8_eq : (box17503_7_gram229_run0.bind (run row17503Orientation.signs 6 0x729697a192a172a1a25121a0)) = box17503_7_gram229_run8 := by decide +kernel

private theorem box17503_7_gram229_run : box17503_7_gram228_left.bind (run row17503Orientation.signs 14 0x729697a192a172a1a25121a0a98051a8908484a190a1a981a0818031) = box17503_7_gram229_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x729697a192a172a1a25121a0a98051a8908484a190a1a981a0818031 box17503_7_gram229_run0_eq (box17503_7_gram229_run8_eq)

def box17503_7_gram229 : Tree 11 := .close 14 0x729697a192a172a1a25121a0a98051a8908484a190a1a981a0818031
private theorem box17503_7_gram229_checked : box17503_7_gram229.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram228_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram229_run (by decide +kernel)

private def box17503_7_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram228_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0512051a850a8a984918484a1a0818431))).map Grid.toRows)
private def box17503_7_gram230_run0 : Option (Grid 11) := box17503_7_gram230_run0Rows.map Grid.ofRows
private theorem box17503_7_gram230_run0_eq : (box17503_7_gram228_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0512051a850a8a984918484a1a0818431)) = box17503_7_gram230_run0 := by decide +kernel

private def box17503_7_gram230_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram230_run0.bind (run row17503Orientation.signs 6 0x927697a192a172a1a25121a0))).map Grid.toRows)
private def box17503_7_gram230_run8 : Option (Grid 11) := box17503_7_gram230_run8Rows.map Grid.ofRows
private theorem box17503_7_gram230_run8_eq : (box17503_7_gram230_run0.bind (run row17503Orientation.signs 6 0x927697a192a172a1a25121a0)) = box17503_7_gram230_run8 := by decide +kernel

private theorem box17503_7_gram230_run : box17503_7_gram228_right.bind (run row17503Orientation.signs 14 0x927697a192a172a1a25121a0512051a850a8a984918484a1a0818431) = box17503_7_gram230_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x927697a192a172a1a25121a0512051a850a8a984918484a1a0818431 box17503_7_gram230_run0_eq (box17503_7_gram230_run8_eq)

def box17503_7_gram230 : Tree 11 := .close 14 0x927697a192a172a1a25121a0512051a850a8a984918484a1a0818431
private theorem box17503_7_gram230_checked : box17503_7_gram230.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram228_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram230_run (by decide +kernel)

def box17503_7_gram228 : Tree 11 := .split 11 0x512050a8a041403143819041a285918484a140a1a081 1 8 (185376935159826) box17503_7_gram229 box17503_7_gram230
private theorem box17503_7_gram228_checked : box17503_7_gram228.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram227_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram228_run box17503_7_gram228_left_eq box17503_7_gram228_right_eq box17503_7_gram229_checked box17503_7_gram230_checked

private def box17503_7_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram227_right.bind (run row17503Orientation.signs 6 0x512050a8a0414031438184a1))).map Grid.toRows)
private def box17503_7_gram231_run0 : Option (Grid 11) := box17503_7_gram231_run0Rows.map Grid.ofRows
private theorem box17503_7_gram231_run0_eq : (box17503_7_gram227_right.bind (run row17503Orientation.signs 6 0x512050a8a0414031438184a1)) = box17503_7_gram231_run0 := by decide +kernel

private theorem box17503_7_gram231_run : box17503_7_gram227_right.bind (run row17503Orientation.signs 6 0x512050a8a0414031438184a1) = box17503_7_gram231_run0 :=
  box17503_7_gram231_run0_eq

private def box17503_7_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram231_run0 0 0 1 8 (185376935159826) false).map Grid.toRows)
private def box17503_7_gram231_left : Option (Grid 11) := box17503_7_gram231_leftRows.map Grid.ofRows
private theorem box17503_7_gram231_left_eq : splitChild? row17503Orientation.signs box17503_7_gram231_run0 0 0 1 8 (185376935159826) false = box17503_7_gram231_left := by decide +kernel

private def box17503_7_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram231_run0 0 0 1 8 (185376935159826) true).map Grid.toRows)
private def box17503_7_gram231_right : Option (Grid 11) := box17503_7_gram231_rightRows.map Grid.ofRows
private theorem box17503_7_gram231_right_eq : splitChild? row17503Orientation.signs box17503_7_gram231_run0 0 0 1 8 (185376935159826) true = box17503_7_gram231_right := by decide +kernel

private def box17503_7_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram231_left.bind (run row17503Orientation.signs 8 0xa21021a99276a985954397a154a172a14381a251a941215053a851a850a89384918484a14381a0818031))).map Grid.toRows)
private def box17503_7_gram232_run0 : Option (Grid 11) := box17503_7_gram232_run0Rows.map Grid.ofRows
private theorem box17503_7_gram232_run0_eq : (box17503_7_gram231_left.bind (run row17503Orientation.signs 8 0xa21021a99276a985954397a154a172a14381a251a941215053a851a850a89384918484a14381a0818031)) = box17503_7_gram232_run0 := by decide +kernel

private def box17503_7_gram232_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram232_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a985954397a154a172a14381a251a941215053a8))).map Grid.toRows)
private def box17503_7_gram232_run8 : Option (Grid 11) := box17503_7_gram232_run8Rows.map Grid.ofRows
private theorem box17503_7_gram232_run8_eq : (box17503_7_gram232_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a985954397a154a172a14381a251a941215053a8)) = box17503_7_gram232_run8 := by decide +kernel

private def box17503_7_gram232_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram232_run8.bind (run row17503Orientation.signs 5 0xa21021a99276a9859543))).map Grid.toRows)
private def box17503_7_gram232_run16 : Option (Grid 11) := box17503_7_gram232_run16Rows.map Grid.ofRows
private theorem box17503_7_gram232_run16_eq : (box17503_7_gram232_run8.bind (run row17503Orientation.signs 5 0xa21021a99276a9859543)) = box17503_7_gram232_run16 := by decide +kernel

private theorem box17503_7_gram232_run : box17503_7_gram231_left.bind (run row17503Orientation.signs 21 0xa21021a99276a985954397a154a172a14381a251a941215053a851a850a89384918484a14381a0818031) = box17503_7_gram232_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa21021a99276a985954397a154a172a14381a251a941215053a851a850a89384918484a14381a0818031 box17503_7_gram232_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa21021a99276a985954397a154a172a14381a251a941215053a8 box17503_7_gram232_run8_eq (box17503_7_gram232_run16_eq))

def box17503_7_gram232 : Tree 11 := .close 21 0xa21021a99276a985954397a154a172a14381a251a941215053a851a850a89384918484a14381a0818031
private theorem box17503_7_gram232_checked : box17503_7_gram232.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram231_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram232_run (by decide +kernel)

private def box17503_7_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram231_right.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a251a94121a051a8918484a1a081))).map Grid.toRows)
private def box17503_7_gram233_run0 : Option (Grid 11) := box17503_7_gram233_run0Rows.map Grid.ofRows
private theorem box17503_7_gram233_run0_eq : (box17503_7_gram231_right.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a251a94121a051a8918484a1a081)) = box17503_7_gram233_run0 := by decide +kernel

private def box17503_7_gram233_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram233_run0.bind (run row17503Orientation.signs 4 0xa21021a9927697a1))).map Grid.toRows)
private def box17503_7_gram233_run8 : Option (Grid 11) := box17503_7_gram233_run8Rows.map Grid.ofRows
private theorem box17503_7_gram233_run8_eq : (box17503_7_gram233_run0.bind (run row17503Orientation.signs 4 0xa21021a9927697a1)) = box17503_7_gram233_run8 := by decide +kernel

private theorem box17503_7_gram233_run : box17503_7_gram231_right.bind (run row17503Orientation.signs 12 0xa21021a9927697a172a1a251a94121a051a8918484a1a081) = box17503_7_gram233_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa21021a9927697a172a1a251a94121a051a8918484a1a081 box17503_7_gram233_run0_eq (box17503_7_gram233_run8_eq)

def box17503_7_gram233 : Tree 11 := .close 12 0xa21021a9927697a172a1a251a94121a051a8918484a1a081
private theorem box17503_7_gram233_checked : box17503_7_gram233.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram231_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram233_run (by decide +kernel)

def box17503_7_gram231 : Tree 11 := .split 6 0x512050a8a0414031438184a1 1 8 (185376935159826) box17503_7_gram232 box17503_7_gram233
private theorem box17503_7_gram231_checked : box17503_7_gram231.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram227_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram231_run box17503_7_gram231_left_eq box17503_7_gram231_right_eq box17503_7_gram232_checked box17503_7_gram233_checked

def box17503_7_gram227 : Tree 11 := .split 0 0x0 8 10 (-134299832650934) box17503_7_gram228 box17503_7_gram231
private theorem box17503_7_gram227_checked : box17503_7_gram227.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram226_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram227_run box17503_7_gram227_left_eq box17503_7_gram227_right_eq box17503_7_gram228_checked box17503_7_gram231_checked

private def box17503_7_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram226_right.bind (run row17503Orientation.signs 8 0xa04190414031438191a884a140a1a081))).map Grid.toRows)
private def box17503_7_gram234_run0 : Option (Grid 11) := box17503_7_gram234_run0Rows.map Grid.ofRows
private theorem box17503_7_gram234_run0_eq : (box17503_7_gram226_right.bind (run row17503Orientation.signs 8 0xa04190414031438191a884a140a1a081)) = box17503_7_gram234_run0 := by decide +kernel

private theorem box17503_7_gram234_run : box17503_7_gram226_right.bind (run row17503Orientation.signs 8 0xa04190414031438191a884a140a1a081) = box17503_7_gram234_run0 :=
  box17503_7_gram234_run0_eq

private def box17503_7_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram234_run0 0 0 8 10 (-134299832650934) false).map Grid.toRows)
private def box17503_7_gram234_left : Option (Grid 11) := box17503_7_gram234_leftRows.map Grid.ofRows
private theorem box17503_7_gram234_left_eq : splitChild? row17503Orientation.signs box17503_7_gram234_run0 0 0 8 10 (-134299832650934) false = box17503_7_gram234_left := by decide +kernel

private def box17503_7_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram234_run0 0 0 8 10 (-134299832650934) true).map Grid.toRows)
private def box17503_7_gram234_right : Option (Grid 11) := box17503_7_gram234_rightRows.map Grid.ofRows
private theorem box17503_7_gram234_right_eq : splitChild? row17503Orientation.signs box17503_7_gram234_run0 0 0 8 10 (-134299832650934) true = box17503_7_gram234_right := by decide +kernel

private def box17503_7_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram234_left.bind (run row17503Orientation.signs 8 0x54a1a941512053a891a851a850a8a28584a1a081))).map Grid.toRows)
private def box17503_7_gram235_run0 : Option (Grid 11) := box17503_7_gram235_run0Rows.map Grid.ofRows
private theorem box17503_7_gram235_run0_eq : (box17503_7_gram234_left.bind (run row17503Orientation.signs 8 0x54a1a941512053a891a851a850a8a28584a1a081)) = box17503_7_gram235_run0 := by decide +kernel

private def box17503_7_gram235_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram235_run0.bind (run row17503Orientation.signs 2 0x54a1a941))).map Grid.toRows)
private def box17503_7_gram235_run8 : Option (Grid 11) := box17503_7_gram235_run8Rows.map Grid.ofRows
private theorem box17503_7_gram235_run8_eq : (box17503_7_gram235_run0.bind (run row17503Orientation.signs 2 0x54a1a941)) = box17503_7_gram235_run8 := by decide +kernel

private theorem box17503_7_gram235_run : box17503_7_gram234_left.bind (run row17503Orientation.signs 10 0x54a1a941512053a891a851a850a8a28584a1a081) = box17503_7_gram235_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x54a1a941512053a891a851a850a8a28584a1a081 box17503_7_gram235_run0_eq (box17503_7_gram235_run8_eq)

private def box17503_7_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram235_run8 0 0 1 8 (185376935159826) false).map Grid.toRows)
private def box17503_7_gram235_left : Option (Grid 11) := box17503_7_gram235_leftRows.map Grid.ofRows
private theorem box17503_7_gram235_left_eq : splitChild? row17503Orientation.signs box17503_7_gram235_run8 0 0 1 8 (185376935159826) false = box17503_7_gram235_left := by decide +kernel

private def box17503_7_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram235_run8 0 0 1 8 (185376935159826) true).map Grid.toRows)
private def box17503_7_gram235_right : Option (Grid 11) := box17503_7_gram235_rightRows.map Grid.ofRows
private theorem box17503_7_gram235_right_eq : splitChild? row17503Orientation.signs box17503_7_gram235_run8 0 0 1 8 (185376935159826) true = box17503_7_gram235_right := by decide +kernel

private def box17503_7_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram235_left.bind (run row17503Orientation.signs 8 0x21a921a77296927697a192a172a1a25121a0a98051a8519891849084954384a190a140a193814381a0818031))).map Grid.toRows)
private def box17503_7_gram236_run0 : Option (Grid 11) := box17503_7_gram236_run0Rows.map Grid.ofRows
private theorem box17503_7_gram236_run0_eq : (box17503_7_gram235_left.bind (run row17503Orientation.signs 8 0x21a921a77296927697a192a172a1a25121a0a98051a8519891849084954384a190a140a193814381a0818031)) = box17503_7_gram236_run0 := by decide +kernel

private def box17503_7_gram236_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram236_run0.bind (run row17503Orientation.signs 8 0x21a921a77296927697a192a172a1a25121a0a98051a8519891849084))).map Grid.toRows)
private def box17503_7_gram236_run8 : Option (Grid 11) := box17503_7_gram236_run8Rows.map Grid.ofRows
private theorem box17503_7_gram236_run8_eq : (box17503_7_gram236_run0.bind (run row17503Orientation.signs 8 0x21a921a77296927697a192a172a1a25121a0a98051a8519891849084)) = box17503_7_gram236_run8 := by decide +kernel

private def box17503_7_gram236_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram236_run8.bind (run row17503Orientation.signs 6 0x21a921a77296927697a192a1))).map Grid.toRows)
private def box17503_7_gram236_run16 : Option (Grid 11) := box17503_7_gram236_run16Rows.map Grid.ofRows
private theorem box17503_7_gram236_run16_eq : (box17503_7_gram236_run8.bind (run row17503Orientation.signs 6 0x21a921a77296927697a192a1)) = box17503_7_gram236_run16 := by decide +kernel

private theorem box17503_7_gram236_run : box17503_7_gram235_left.bind (run row17503Orientation.signs 22 0x21a921a77296927697a192a172a1a25121a0a98051a8519891849084954384a190a140a193814381a0818031) = box17503_7_gram236_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x21a921a77296927697a192a172a1a25121a0a98051a8519891849084954384a190a140a193814381a0818031 box17503_7_gram236_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x21a921a77296927697a192a172a1a25121a0a98051a8519891849084 box17503_7_gram236_run8_eq (box17503_7_gram236_run16_eq))

def box17503_7_gram236 : Tree 11 := .close 22 0x21a921a77296927697a192a172a1a25121a0a98051a8519891849084954384a190a140a193814381a0818031
private theorem box17503_7_gram236_checked : box17503_7_gram236.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram235_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram236_run (by decide +kernel)

private def box17503_7_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram235_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a251a94121a0512091a850a8a0818031))).map Grid.toRows)
private def box17503_7_gram237_run0 : Option (Grid 11) := box17503_7_gram237_run0Rows.map Grid.ofRows
private theorem box17503_7_gram237_run0_eq : (box17503_7_gram235_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a251a94121a0512091a850a8a0818031)) = box17503_7_gram237_run0 := by decide +kernel

private def box17503_7_gram237_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram237_run0.bind (run row17503Orientation.signs 4 0x927697a192a172a1))).map Grid.toRows)
private def box17503_7_gram237_run8 : Option (Grid 11) := box17503_7_gram237_run8Rows.map Grid.ofRows
private theorem box17503_7_gram237_run8_eq : (box17503_7_gram237_run0.bind (run row17503Orientation.signs 4 0x927697a192a172a1)) = box17503_7_gram237_run8 := by decide +kernel

private theorem box17503_7_gram237_run : box17503_7_gram235_right.bind (run row17503Orientation.signs 12 0x927697a192a172a1a251a94121a0512091a850a8a0818031) = box17503_7_gram237_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x927697a192a172a1a251a94121a0512091a850a8a0818031 box17503_7_gram237_run0_eq (box17503_7_gram237_run8_eq)

def box17503_7_gram237 : Tree 11 := .close 12 0x927697a192a172a1a251a94121a0512091a850a8a0818031
private theorem box17503_7_gram237_checked : box17503_7_gram237.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram235_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram237_run (by decide +kernel)

def box17503_7_gram235 : Tree 11 := .split 10 0x54a1a941512053a891a851a850a8a28584a1a081 1 8 (185376935159826) box17503_7_gram236 box17503_7_gram237
private theorem box17503_7_gram235_checked : box17503_7_gram235.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram234_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram235_run box17503_7_gram235_left_eq box17503_7_gram235_right_eq box17503_7_gram236_checked box17503_7_gram237_checked

private def box17503_7_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram234_right.bind (run row17503Orientation.signs 1 0xa941))).map Grid.toRows)
private def box17503_7_gram238_run0 : Option (Grid 11) := box17503_7_gram238_run0Rows.map Grid.ofRows
private theorem box17503_7_gram238_run0_eq : (box17503_7_gram234_right.bind (run row17503Orientation.signs 1 0xa941)) = box17503_7_gram238_run0 := by decide +kernel

private theorem box17503_7_gram238_run : box17503_7_gram234_right.bind (run row17503Orientation.signs 1 0xa941) = box17503_7_gram238_run0 :=
  box17503_7_gram238_run0_eq

private def box17503_7_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram238_run0 0 0 1 8 (185376935159826) false).map Grid.toRows)
private def box17503_7_gram238_left : Option (Grid 11) := box17503_7_gram238_leftRows.map Grid.ofRows
private theorem box17503_7_gram238_left_eq : splitChild? row17503Orientation.signs box17503_7_gram238_run0 0 0 1 8 (185376935159826) false = box17503_7_gram238_left := by decide +kernel

private def box17503_7_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram238_run0 0 0 1 8 (185376935159826) true).map Grid.toRows)
private def box17503_7_gram238_right : Option (Grid 11) := box17503_7_gram238_rightRows.map Grid.ofRows
private theorem box17503_7_gram238_right_eq : splitChild? row17503Orientation.signs box17503_7_gram238_run0 0 0 1 8 (185376935159826) true = box17503_7_gram238_right := by decide +kernel

private def box17503_7_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram238_left.bind (run row17503Orientation.signs 8 0x512021a9927697a172a1a251a98051a8908421a0512050a8918484a190a140a1a0818031))).map Grid.toRows)
private def box17503_7_gram239_run0 : Option (Grid 11) := box17503_7_gram239_run0Rows.map Grid.ofRows
private theorem box17503_7_gram239_run0_eq : (box17503_7_gram238_left.bind (run row17503Orientation.signs 8 0x512021a9927697a172a1a251a98051a8908421a0512050a8918484a190a140a1a0818031)) = box17503_7_gram239_run0 := by decide +kernel

private def box17503_7_gram239_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram239_run0.bind (run row17503Orientation.signs 8 0x512021a9927697a172a1a251a98051a8908421a0))).map Grid.toRows)
private def box17503_7_gram239_run8 : Option (Grid 11) := box17503_7_gram239_run8Rows.map Grid.ofRows
private theorem box17503_7_gram239_run8_eq : (box17503_7_gram239_run0.bind (run row17503Orientation.signs 8 0x512021a9927697a172a1a251a98051a8908421a0)) = box17503_7_gram239_run8 := by decide +kernel

private def box17503_7_gram239_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram239_run8.bind (run row17503Orientation.signs 2 0x512021a9))).map Grid.toRows)
private def box17503_7_gram239_run16 : Option (Grid 11) := box17503_7_gram239_run16Rows.map Grid.ofRows
private theorem box17503_7_gram239_run16_eq : (box17503_7_gram239_run8.bind (run row17503Orientation.signs 2 0x512021a9)) = box17503_7_gram239_run16 := by decide +kernel

private theorem box17503_7_gram239_run : box17503_7_gram238_left.bind (run row17503Orientation.signs 18 0x512021a9927697a172a1a251a98051a8908421a0512050a8918484a190a140a1a0818031) = box17503_7_gram239_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x512021a9927697a172a1a251a98051a8908421a0512050a8918484a190a140a1a0818031 box17503_7_gram239_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x512021a9927697a172a1a251a98051a8908421a0 box17503_7_gram239_run8_eq (box17503_7_gram239_run16_eq))

def box17503_7_gram239 : Tree 11 := .close 18 0x512021a9927697a172a1a251a98051a8908421a0512050a8918484a190a140a1a0818031
private theorem box17503_7_gram239_checked : box17503_7_gram239.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram238_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram239_run (by decide +kernel)

private def box17503_7_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram238_right.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a051a8a941a0414031512091a850a84381a081))).map Grid.toRows)
private def box17503_7_gram240_run0 : Option (Grid 11) := box17503_7_gram240_run0Rows.map Grid.ofRows
private theorem box17503_7_gram240_run0_eq : (box17503_7_gram238_right.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a051a8a941a0414031512091a850a84381a081)) = box17503_7_gram240_run0 := by decide +kernel

private def box17503_7_gram240_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram240_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a051a8))).map Grid.toRows)
private def box17503_7_gram240_run8 : Option (Grid 11) := box17503_7_gram240_run8Rows.map Grid.ofRows
private theorem box17503_7_gram240_run8_eq : (box17503_7_gram240_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a051a8)) = box17503_7_gram240_run8 := by decide +kernel

private theorem box17503_7_gram240_run : box17503_7_gram238_right.bind (run row17503Orientation.signs 16 0xa21021a9927697a172a1a25121a051a8a941a0414031512091a850a84381a081) = box17503_7_gram240_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa21021a9927697a172a1a25121a051a8a941a0414031512091a850a84381a081 box17503_7_gram240_run0_eq (box17503_7_gram240_run8_eq)

def box17503_7_gram240 : Tree 11 := .close 16 0xa21021a9927697a172a1a25121a051a8a941a0414031512091a850a84381a081
private theorem box17503_7_gram240_checked : box17503_7_gram240.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram238_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram240_run (by decide +kernel)

def box17503_7_gram238 : Tree 11 := .split 1 0xa941 1 8 (185376935159826) box17503_7_gram239 box17503_7_gram240
private theorem box17503_7_gram238_checked : box17503_7_gram238.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram234_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram238_run box17503_7_gram238_left_eq box17503_7_gram238_right_eq box17503_7_gram239_checked box17503_7_gram240_checked

def box17503_7_gram234 : Tree 11 := .split 8 0xa04190414031438191a884a140a1a081 8 10 (-134299832650934) box17503_7_gram235 box17503_7_gram238
private theorem box17503_7_gram234_checked : box17503_7_gram234.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram226_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram234_run box17503_7_gram234_left_eq box17503_7_gram234_right_eq box17503_7_gram235_checked box17503_7_gram238_checked

def box17503_7_gram226 : Tree 11 := .split 3 0xa08184318031 1 10 (58271646482075) box17503_7_gram227 box17503_7_gram234
private theorem box17503_7_gram226_checked : box17503_7_gram226.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram216_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram226_run box17503_7_gram226_left_eq box17503_7_gram226_right_eq box17503_7_gram227_checked box17503_7_gram234_checked

def box17503_7_gram216 : Tree 11 := .split 1 0xa285 1 8 (173097215861337) box17503_7_gram217 box17503_7_gram226
private theorem box17503_7_gram216_checked : box17503_7_gram216.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram215_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram216_run box17503_7_gram216_left_eq box17503_7_gram216_right_eq box17503_7_gram217_checked box17503_7_gram226_checked

private theorem box17503_7_gram241_run : box17503_7_gram215_right.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram215_right :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram215_right

private def box17503_7_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram215_right 0 0 1 8 (173097215861337) false).map Grid.toRows)
private def box17503_7_gram241_left : Option (Grid 11) := box17503_7_gram241_leftRows.map Grid.ofRows
private theorem box17503_7_gram241_left_eq : splitChild? row17503Orientation.signs box17503_7_gram215_right 0 0 1 8 (173097215861337) false = box17503_7_gram241_left := by decide +kernel

private def box17503_7_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram215_right 0 0 1 8 (173097215861337) true).map Grid.toRows)
private def box17503_7_gram241_right : Option (Grid 11) := box17503_7_gram241_rightRows.map Grid.ofRows
private theorem box17503_7_gram241_right_eq : splitChild? row17503Orientation.signs box17503_7_gram215_right 0 0 1 8 (173097215861337) true = box17503_7_gram241_right := by decide +kernel

private def box17503_7_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram241_left.bind (run row17503Orientation.signs 8 0xa19491a2a92121a0a9809276a2859781725182a021a05187a28582a0a0879183708387a187a575a1a251904151a851839381a081408153a89183a08384a1a3818031))).map Grid.toRows)
private def box17503_7_gram242_run0 : Option (Grid 11) := box17503_7_gram242_run0Rows.map Grid.ofRows
private theorem box17503_7_gram242_run0_eq : (box17503_7_gram241_left.bind (run row17503Orientation.signs 8 0xa19491a2a92121a0a9809276a2859781725182a021a05187a28582a0a0879183708387a187a575a1a251904151a851839381a081408153a89183a08384a1a3818031)) = box17503_7_gram242_run0 := by decide +kernel

private def box17503_7_gram242_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram242_run0.bind (run row17503Orientation.signs 8 0xa19491a2a92121a0a9809276a2859781725182a021a05187a28582a0a0879183708387a187a575a1a251904151a851839381))).map Grid.toRows)
private def box17503_7_gram242_run8 : Option (Grid 11) := box17503_7_gram242_run8Rows.map Grid.ofRows
private theorem box17503_7_gram242_run8_eq : (box17503_7_gram242_run0.bind (run row17503Orientation.signs 8 0xa19491a2a92121a0a9809276a2859781725182a021a05187a28582a0a0879183708387a187a575a1a251904151a851839381)) = box17503_7_gram242_run8 := by decide +kernel

private def box17503_7_gram242_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram242_run8.bind (run row17503Orientation.signs 8 0xa19491a2a92121a0a9809276a2859781725182a021a05187a28582a0a08791837083))).map Grid.toRows)
private def box17503_7_gram242_run16 : Option (Grid 11) := box17503_7_gram242_run16Rows.map Grid.ofRows
private theorem box17503_7_gram242_run16_eq : (box17503_7_gram242_run8.bind (run row17503Orientation.signs 8 0xa19491a2a92121a0a9809276a2859781725182a021a05187a28582a0a08791837083)) = box17503_7_gram242_run16 := by decide +kernel

private def box17503_7_gram242_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram242_run16.bind (run row17503Orientation.signs 8 0xa19491a2a92121a0a9809276a28597817251))).map Grid.toRows)
private def box17503_7_gram242_run24 : Option (Grid 11) := box17503_7_gram242_run24Rows.map Grid.ofRows
private theorem box17503_7_gram242_run24_eq : (box17503_7_gram242_run16.bind (run row17503Orientation.signs 8 0xa19491a2a92121a0a9809276a28597817251)) = box17503_7_gram242_run24 := by decide +kernel

private def box17503_7_gram242_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram242_run24.bind (run row17503Orientation.signs 1 0xa194))).map Grid.toRows)
private def box17503_7_gram242_run32 : Option (Grid 11) := box17503_7_gram242_run32Rows.map Grid.ofRows
private theorem box17503_7_gram242_run32_eq : (box17503_7_gram242_run24.bind (run row17503Orientation.signs 1 0xa194)) = box17503_7_gram242_run32 := by decide +kernel

private theorem box17503_7_gram242_run : box17503_7_gram241_left.bind (run row17503Orientation.signs 33 0xa19491a2a92121a0a9809276a2859781725182a021a05187a28582a0a0879183708387a187a575a1a251904151a851839381a081408153a89183a08384a1a3818031) = box17503_7_gram242_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0xa19491a2a92121a0a9809276a2859781725182a021a05187a28582a0a0879183708387a187a575a1a251904151a851839381a081408153a89183a08384a1a3818031 box17503_7_gram242_run0_eq (run_from_eq row17503Orientation.signs 8 17 0xa19491a2a92121a0a9809276a2859781725182a021a05187a28582a0a0879183708387a187a575a1a251904151a851839381 box17503_7_gram242_run8_eq (run_from_eq row17503Orientation.signs 8 9 0xa19491a2a92121a0a9809276a2859781725182a021a05187a28582a0a08791837083 box17503_7_gram242_run16_eq (run_from_eq row17503Orientation.signs 8 1 0xa19491a2a92121a0a9809276a28597817251 box17503_7_gram242_run24_eq (box17503_7_gram242_run32_eq))))

def box17503_7_gram242 : Tree 11 := .close 33 0xa19491a2a92121a0a9809276a2859781725182a021a05187a28582a0a0879183708387a187a575a1a251904151a851839381a081408153a89183a08384a1a3818031
private theorem box17503_7_gram242_checked : box17503_7_gram242.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram241_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram242_run (by decide +kernel)

private def box17503_7_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram241_right.bind (run row17503Orientation.signs 2 0x84318031))).map Grid.toRows)
private def box17503_7_gram243_run0 : Option (Grid 11) := box17503_7_gram243_run0Rows.map Grid.ofRows
private theorem box17503_7_gram243_run0_eq : (box17503_7_gram241_right.bind (run row17503Orientation.signs 2 0x84318031)) = box17503_7_gram243_run0 := by decide +kernel

private theorem box17503_7_gram243_run : box17503_7_gram241_right.bind (run row17503Orientation.signs 2 0x84318031) = box17503_7_gram243_run0 :=
  box17503_7_gram243_run0_eq

private def box17503_7_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram243_run0 0 0 8 10 (-108957103927982) false).map Grid.toRows)
private def box17503_7_gram243_left : Option (Grid 11) := box17503_7_gram243_leftRows.map Grid.ofRows
private theorem box17503_7_gram243_left_eq : splitChild? row17503Orientation.signs box17503_7_gram243_run0 0 0 8 10 (-108957103927982) false = box17503_7_gram243_left := by decide +kernel

private def box17503_7_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram243_run0 0 0 8 10 (-108957103927982) true).map Grid.toRows)
private def box17503_7_gram243_right : Option (Grid 11) := box17503_7_gram243_rightRows.map Grid.ofRows
private theorem box17503_7_gram243_right_eq : splitChild? row17503Orientation.signs box17503_7_gram243_run0 0 0 8 10 (-108957103927982) true = box17503_7_gram243_right := by decide +kernel

private def box17503_7_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram243_left.bind (run row17503Orientation.signs 3 0x4031438184a1))).map Grid.toRows)
private def box17503_7_gram244_run0 : Option (Grid 11) := box17503_7_gram244_run0Rows.map Grid.ofRows
private theorem box17503_7_gram244_run0_eq : (box17503_7_gram243_left.bind (run row17503Orientation.signs 3 0x4031438184a1)) = box17503_7_gram244_run0 := by decide +kernel

private theorem box17503_7_gram244_run : box17503_7_gram243_left.bind (run row17503Orientation.signs 3 0x4031438184a1) = box17503_7_gram244_run0 :=
  box17503_7_gram244_run0_eq

private def box17503_7_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram244_run0 0 0 1 10 (58271646482075) false).map Grid.toRows)
private def box17503_7_gram244_left : Option (Grid 11) := box17503_7_gram244_leftRows.map Grid.ofRows
private theorem box17503_7_gram244_left_eq : splitChild? row17503Orientation.signs box17503_7_gram244_run0 0 0 1 10 (58271646482075) false = box17503_7_gram244_left := by decide +kernel

private def box17503_7_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram244_run0 0 0 1 10 (58271646482075) true).map Grid.toRows)
private def box17503_7_gram244_right : Option (Grid 11) := box17503_7_gram244_rightRows.map Grid.ofRows
private theorem box17503_7_gram244_right_eq : splitChild? row17503Orientation.signs box17503_7_gram244_run0 0 0 1 10 (58271646482075) true = box17503_7_gram244_right := by decide +kernel

private def box17503_7_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram244_left.bind (run row17503Orientation.signs 8 0x91a2a25121a09276a251725121a082a5a25121a0a25121a0a25121a0a25121a0a25121a0a97454a1a2515187a08797a4708387a174a1745187a575a154a151a8518353a884a1a381a081a041))).map Grid.toRows)
private def box17503_7_gram245_run0 : Option (Grid 11) := box17503_7_gram245_run0Rows.map Grid.ofRows
private theorem box17503_7_gram245_run0_eq : (box17503_7_gram244_left.bind (run row17503Orientation.signs 8 0x91a2a25121a09276a251725121a082a5a25121a0a25121a0a25121a0a25121a0a25121a0a97454a1a2515187a08797a4708387a174a1745187a575a154a151a8518353a884a1a381a081a041)) = box17503_7_gram245_run0 := by decide +kernel

private def box17503_7_gram245_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram245_run0.bind (run row17503Orientation.signs 8 0x91a2a25121a09276a251725121a082a5a25121a0a25121a0a25121a0a25121a0a25121a0a97454a1a2515187a08797a4708387a174a1745187a575a1))).map Grid.toRows)
private def box17503_7_gram245_run8 : Option (Grid 11) := box17503_7_gram245_run8Rows.map Grid.ofRows
private theorem box17503_7_gram245_run8_eq : (box17503_7_gram245_run0.bind (run row17503Orientation.signs 8 0x91a2a25121a09276a251725121a082a5a25121a0a25121a0a25121a0a25121a0a25121a0a97454a1a2515187a08797a4708387a174a1745187a575a1)) = box17503_7_gram245_run8 := by decide +kernel

private def box17503_7_gram245_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram245_run8.bind (run row17503Orientation.signs 8 0x91a2a25121a09276a251725121a082a5a25121a0a25121a0a25121a0a25121a0a25121a0a97454a1a2515187))).map Grid.toRows)
private def box17503_7_gram245_run16 : Option (Grid 11) := box17503_7_gram245_run16Rows.map Grid.ofRows
private theorem box17503_7_gram245_run16_eq : (box17503_7_gram245_run8.bind (run row17503Orientation.signs 8 0x91a2a25121a09276a251725121a082a5a25121a0a25121a0a25121a0a25121a0a25121a0a97454a1a2515187)) = box17503_7_gram245_run16 := by decide +kernel

private def box17503_7_gram245_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram245_run16.bind (run row17503Orientation.signs 8 0x91a2a25121a09276a251725121a082a5a25121a0a25121a0a25121a0))).map Grid.toRows)
private def box17503_7_gram245_run24 : Option (Grid 11) := box17503_7_gram245_run24Rows.map Grid.ofRows
private theorem box17503_7_gram245_run24_eq : (box17503_7_gram245_run16.bind (run row17503Orientation.signs 8 0x91a2a25121a09276a251725121a082a5a25121a0a25121a0a25121a0)) = box17503_7_gram245_run24 := by decide +kernel

private def box17503_7_gram245_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram245_run24.bind (run row17503Orientation.signs 6 0x91a2a25121a09276a2517251))).map Grid.toRows)
private def box17503_7_gram245_run32 : Option (Grid 11) := box17503_7_gram245_run32Rows.map Grid.ofRows
private theorem box17503_7_gram245_run32_eq : (box17503_7_gram245_run24.bind (run row17503Orientation.signs 6 0x91a2a25121a09276a2517251)) = box17503_7_gram245_run32 := by decide +kernel

private theorem box17503_7_gram245_run : box17503_7_gram244_left.bind (run row17503Orientation.signs 38 0x91a2a25121a09276a251725121a082a5a25121a0a25121a0a25121a0a25121a0a25121a0a97454a1a2515187a08797a4708387a174a1745187a575a154a151a8518353a884a1a381a081a041) = box17503_7_gram245_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x91a2a25121a09276a251725121a082a5a25121a0a25121a0a25121a0a25121a0a25121a0a97454a1a2515187a08797a4708387a174a1745187a575a154a151a8518353a884a1a381a081a041 box17503_7_gram245_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x91a2a25121a09276a251725121a082a5a25121a0a25121a0a25121a0a25121a0a25121a0a97454a1a2515187a08797a4708387a174a1745187a575a1 box17503_7_gram245_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x91a2a25121a09276a251725121a082a5a25121a0a25121a0a25121a0a25121a0a25121a0a97454a1a2515187 box17503_7_gram245_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x91a2a25121a09276a251725121a082a5a25121a0a25121a0a25121a0 box17503_7_gram245_run24_eq (box17503_7_gram245_run32_eq))))

private def box17503_7_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram245_run32 0 0 1 8 (185376935159826) false).map Grid.toRows)
private def box17503_7_gram245_left : Option (Grid 11) := box17503_7_gram245_leftRows.map Grid.ofRows
private theorem box17503_7_gram245_left_eq : splitChild? row17503Orientation.signs box17503_7_gram245_run32 0 0 1 8 (185376935159826) false = box17503_7_gram245_left := by decide +kernel

private def box17503_7_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram245_run32 0 0 1 8 (185376935159826) true).map Grid.toRows)
private def box17503_7_gram245_right : Option (Grid 11) := box17503_7_gram245_rightRows.map Grid.ofRows
private theorem box17503_7_gram245_right_eq : splitChild? row17503Orientation.signs box17503_7_gram245_run32 0 0 1 8 (185376935159826) true = box17503_7_gram245_right := by decide +kernel

private def box17503_7_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram245_left.bind (run row17503Orientation.signs 8 0x934292a142a14381a25121a0321021a951a84298518792769785a98493849184954387a184a193814381a081a25172514251803182a021a0))).map Grid.toRows)
private def box17503_7_gram246_run0 : Option (Grid 11) := box17503_7_gram246_run0Rows.map Grid.ofRows
private theorem box17503_7_gram246_run0_eq : (box17503_7_gram245_left.bind (run row17503Orientation.signs 8 0x934292a142a14381a25121a0321021a951a84298518792769785a98493849184954387a184a193814381a081a25172514251803182a021a0)) = box17503_7_gram246_run0 := by decide +kernel

private def box17503_7_gram246_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram246_run0.bind (run row17503Orientation.signs 8 0x934292a142a14381a25121a0321021a951a84298518792769785a98493849184954387a184a19381))).map Grid.toRows)
private def box17503_7_gram246_run8 : Option (Grid 11) := box17503_7_gram246_run8Rows.map Grid.ofRows
private theorem box17503_7_gram246_run8_eq : (box17503_7_gram246_run0.bind (run row17503Orientation.signs 8 0x934292a142a14381a25121a0321021a951a84298518792769785a98493849184954387a184a19381)) = box17503_7_gram246_run8 := by decide +kernel

private def box17503_7_gram246_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram246_run8.bind (run row17503Orientation.signs 8 0x934292a142a14381a25121a0321021a951a8429851879276))).map Grid.toRows)
private def box17503_7_gram246_run16 : Option (Grid 11) := box17503_7_gram246_run16Rows.map Grid.ofRows
private theorem box17503_7_gram246_run16_eq : (box17503_7_gram246_run8.bind (run row17503Orientation.signs 8 0x934292a142a14381a25121a0321021a951a8429851879276)) = box17503_7_gram246_run16 := by decide +kernel

private def box17503_7_gram246_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram246_run16.bind (run row17503Orientation.signs 4 0x934292a142a14381))).map Grid.toRows)
private def box17503_7_gram246_run24 : Option (Grid 11) := box17503_7_gram246_run24Rows.map Grid.ofRows
private theorem box17503_7_gram246_run24_eq : (box17503_7_gram246_run16.bind (run row17503Orientation.signs 4 0x934292a142a14381)) = box17503_7_gram246_run24 := by decide +kernel

private theorem box17503_7_gram246_run : box17503_7_gram245_left.bind (run row17503Orientation.signs 28 0x934292a142a14381a25121a0321021a951a84298518792769785a98493849184954387a184a193814381a081a25172514251803182a021a0) = box17503_7_gram246_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x934292a142a14381a25121a0321021a951a84298518792769785a98493849184954387a184a193814381a081a25172514251803182a021a0 box17503_7_gram246_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x934292a142a14381a25121a0321021a951a84298518792769785a98493849184954387a184a19381 box17503_7_gram246_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x934292a142a14381a25121a0321021a951a8429851879276 box17503_7_gram246_run16_eq (box17503_7_gram246_run24_eq)))

def box17503_7_gram246 : Tree 11 := .close 28 0x934292a142a14381a25121a0321021a951a84298518792769785a98493849184954387a184a193814381a081a25172514251803182a021a0
private theorem box17503_7_gram246_checked : box17503_7_gram246.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram245_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram246_run (by decide +kernel)

private def box17503_7_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram245_right.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a941a92121a051a89276918484a1a0817251803121a0))).map Grid.toRows)
private def box17503_7_gram247_run0 : Option (Grid 11) := box17503_7_gram247_run0Rows.map Grid.ofRows
private theorem box17503_7_gram247_run0_eq : (box17503_7_gram245_right.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a941a92121a051a89276918484a1a0817251803121a0)) = box17503_7_gram247_run0 := by decide +kernel

private def box17503_7_gram247_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram247_run0.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a941a92121a0))).map Grid.toRows)
private def box17503_7_gram247_run8 : Option (Grid 11) := box17503_7_gram247_run8Rows.map Grid.ofRows
private theorem box17503_7_gram247_run8_eq : (box17503_7_gram247_run0.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a941a92121a0)) = box17503_7_gram247_run8 := by decide +kernel

private theorem box17503_7_gram247_run : box17503_7_gram245_right.bind (run row17503Orientation.signs 16 0x976297a192a1a2517251a941a92121a051a89276918484a1a0817251803121a0) = box17503_7_gram247_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x976297a192a1a2517251a941a92121a051a89276918484a1a0817251803121a0 box17503_7_gram247_run0_eq (box17503_7_gram247_run8_eq)

def box17503_7_gram247 : Tree 11 := .close 16 0x976297a192a1a2517251a941a92121a051a89276918484a1a0817251803121a0
private theorem box17503_7_gram247_checked : box17503_7_gram247.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram245_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram247_run (by decide +kernel)

def box17503_7_gram245 : Tree 11 := .split 38 0x91a2a25121a09276a251725121a082a5a25121a0a25121a0a25121a0a25121a0a25121a0a97454a1a2515187a08797a4708387a174a1745187a575a154a151a8518353a884a1a381a081a041 1 8 (185376935159826) box17503_7_gram246 box17503_7_gram247
private theorem box17503_7_gram245_checked : box17503_7_gram245.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram244_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram245_run box17503_7_gram245_left_eq box17503_7_gram245_right_eq box17503_7_gram246_checked box17503_7_gram247_checked

private def box17503_7_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram244_right.bind (run row17503Orientation.signs 3 0xa04153a8a381))).map Grid.toRows)
private def box17503_7_gram248_run0 : Option (Grid 11) := box17503_7_gram248_run0Rows.map Grid.ofRows
private theorem box17503_7_gram248_run0_eq : (box17503_7_gram244_right.bind (run row17503Orientation.signs 3 0xa04153a8a381)) = box17503_7_gram248_run0 := by decide +kernel

private theorem box17503_7_gram248_run : box17503_7_gram244_right.bind (run row17503Orientation.signs 3 0xa04153a8a381) = box17503_7_gram248_run0 :=
  box17503_7_gram248_run0_eq

private def box17503_7_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram248_run0 0 0 1 8 (185376935159826) false).map Grid.toRows)
private def box17503_7_gram248_left : Option (Grid 11) := box17503_7_gram248_leftRows.map Grid.ofRows
private theorem box17503_7_gram248_left_eq : splitChild? row17503Orientation.signs box17503_7_gram248_run0 0 0 1 8 (185376935159826) false = box17503_7_gram248_left := by decide +kernel

private def box17503_7_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram248_run0 0 0 1 8 (185376935159826) true).map Grid.toRows)
private def box17503_7_gram248_right : Option (Grid 11) := box17503_7_gram248_rightRows.map Grid.ofRows
private theorem box17503_7_gram248_right_eq : splitChild? row17503Orientation.signs box17503_7_gram248_run0 0 0 1 8 (185376935159826) true = box17503_7_gram248_right := by decide +kernel

private def box17503_7_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram248_left.bind (run row17503Orientation.signs 8 0x512021a99276a97497a174a172a1a9817481a25151a850a8918487a3518384a1a381a0818031))).map Grid.toRows)
private def box17503_7_gram249_run0 : Option (Grid 11) := box17503_7_gram249_run0Rows.map Grid.ofRows
private theorem box17503_7_gram249_run0_eq : (box17503_7_gram248_left.bind (run row17503Orientation.signs 8 0x512021a99276a97497a174a172a1a9817481a25151a850a8918487a3518384a1a381a0818031)) = box17503_7_gram249_run0 := by decide +kernel

private def box17503_7_gram249_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram249_run0.bind (run row17503Orientation.signs 8 0x512021a99276a97497a174a172a1a9817481a25151a8))).map Grid.toRows)
private def box17503_7_gram249_run8 : Option (Grid 11) := box17503_7_gram249_run8Rows.map Grid.ofRows
private theorem box17503_7_gram249_run8_eq : (box17503_7_gram249_run0.bind (run row17503Orientation.signs 8 0x512021a99276a97497a174a172a1a9817481a25151a8)) = box17503_7_gram249_run8 := by decide +kernel

private def box17503_7_gram249_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram249_run8.bind (run row17503Orientation.signs 3 0x512021a99276))).map Grid.toRows)
private def box17503_7_gram249_run16 : Option (Grid 11) := box17503_7_gram249_run16Rows.map Grid.ofRows
private theorem box17503_7_gram249_run16_eq : (box17503_7_gram249_run8.bind (run row17503Orientation.signs 3 0x512021a99276)) = box17503_7_gram249_run16 := by decide +kernel

private theorem box17503_7_gram249_run : box17503_7_gram248_left.bind (run row17503Orientation.signs 19 0x512021a99276a97497a174a172a1a9817481a25151a850a8918487a3518384a1a381a0818031) = box17503_7_gram249_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x512021a99276a97497a174a172a1a9817481a25151a850a8918487a3518384a1a381a0818031 box17503_7_gram249_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x512021a99276a97497a174a172a1a9817481a25151a8 box17503_7_gram249_run8_eq (box17503_7_gram249_run16_eq))

def box17503_7_gram249 : Tree 11 := .close 19 0x512021a99276a97497a174a172a1a9817481a25151a850a8918487a3518384a1a381a0818031
private theorem box17503_7_gram249_checked : box17503_7_gram249.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram248_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram249_run (by decide +kernel)

private def box17503_7_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram248_right.bind (run row17503Orientation.signs 8 0x729697a192a1a251725121a0a980908475a1a251403151a890a14381a94190412150512091a851a850a884a1a0818031))).map Grid.toRows)
private def box17503_7_gram250_run0 : Option (Grid 11) := box17503_7_gram250_run0Rows.map Grid.ofRows
private theorem box17503_7_gram250_run0_eq : (box17503_7_gram248_right.bind (run row17503Orientation.signs 8 0x729697a192a1a251725121a0a980908475a1a251403151a890a14381a94190412150512091a851a850a884a1a0818031)) = box17503_7_gram250_run0 := by decide +kernel

private def box17503_7_gram250_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram250_run0.bind (run row17503Orientation.signs 8 0x729697a192a1a251725121a0a980908475a1a251403151a890a14381a9419041))).map Grid.toRows)
private def box17503_7_gram250_run8 : Option (Grid 11) := box17503_7_gram250_run8Rows.map Grid.ofRows
private theorem box17503_7_gram250_run8_eq : (box17503_7_gram250_run0.bind (run row17503Orientation.signs 8 0x729697a192a1a251725121a0a980908475a1a251403151a890a14381a9419041)) = box17503_7_gram250_run8 := by decide +kernel

private def box17503_7_gram250_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram250_run8.bind (run row17503Orientation.signs 8 0x729697a192a1a251725121a0a9809084))).map Grid.toRows)
private def box17503_7_gram250_run16 : Option (Grid 11) := box17503_7_gram250_run16Rows.map Grid.ofRows
private theorem box17503_7_gram250_run16_eq : (box17503_7_gram250_run8.bind (run row17503Orientation.signs 8 0x729697a192a1a251725121a0a9809084)) = box17503_7_gram250_run16 := by decide +kernel

private theorem box17503_7_gram250_run : box17503_7_gram248_right.bind (run row17503Orientation.signs 24 0x729697a192a1a251725121a0a980908475a1a251403151a890a14381a94190412150512091a851a850a884a1a0818031) = box17503_7_gram250_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x729697a192a1a251725121a0a980908475a1a251403151a890a14381a94190412150512091a851a850a884a1a0818031 box17503_7_gram250_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x729697a192a1a251725121a0a980908475a1a251403151a890a14381a9419041 box17503_7_gram250_run8_eq (box17503_7_gram250_run16_eq))

def box17503_7_gram250 : Tree 11 := .close 24 0x729697a192a1a251725121a0a980908475a1a251403151a890a14381a94190412150512091a851a850a884a1a0818031
private theorem box17503_7_gram250_checked : box17503_7_gram250.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram248_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram250_run (by decide +kernel)

def box17503_7_gram248 : Tree 11 := .split 3 0xa04153a8a381 1 8 (185376935159826) box17503_7_gram249 box17503_7_gram250
private theorem box17503_7_gram248_checked : box17503_7_gram248.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram244_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram248_run box17503_7_gram248_left_eq box17503_7_gram248_right_eq box17503_7_gram249_checked box17503_7_gram250_checked

def box17503_7_gram244 : Tree 11 := .split 3 0x4031438184a1 1 10 (58271646482075) box17503_7_gram245 box17503_7_gram248
private theorem box17503_7_gram244_checked : box17503_7_gram244.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram243_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram244_run box17503_7_gram244_left_eq box17503_7_gram244_right_eq box17503_7_gram245_checked box17503_7_gram248_checked

private def box17503_7_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram243_right.bind (run row17503Orientation.signs 8 0x75a140315183438175a853a851a884a1a381))).map Grid.toRows)
private def box17503_7_gram251_run0 : Option (Grid 11) := box17503_7_gram251_run0Rows.map Grid.ofRows
private theorem box17503_7_gram251_run0_eq : (box17503_7_gram243_right.bind (run row17503Orientation.signs 8 0x75a140315183438175a853a851a884a1a381)) = box17503_7_gram251_run0 := by decide +kernel

private def box17503_7_gram251_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram251_run0.bind (run row17503Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box17503_7_gram251_run8 : Option (Grid 11) := box17503_7_gram251_run8Rows.map Grid.ofRows
private theorem box17503_7_gram251_run8_eq : (box17503_7_gram251_run0.bind (run row17503Orientation.signs 1 0x75a1)) = box17503_7_gram251_run8 := by decide +kernel

private theorem box17503_7_gram251_run : box17503_7_gram243_right.bind (run row17503Orientation.signs 9 0x75a140315183438175a853a851a884a1a381) = box17503_7_gram251_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x75a140315183438175a853a851a884a1a381 box17503_7_gram251_run0_eq (box17503_7_gram251_run8_eq)

private def box17503_7_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram251_run8 0 0 1 10 (58271646482075) false).map Grid.toRows)
private def box17503_7_gram251_left : Option (Grid 11) := box17503_7_gram251_leftRows.map Grid.ofRows
private theorem box17503_7_gram251_left_eq : splitChild? row17503Orientation.signs box17503_7_gram251_run8 0 0 1 10 (58271646482075) false = box17503_7_gram251_left := by decide +kernel

private def box17503_7_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram251_run8 0 0 1 10 (58271646482075) true).map Grid.toRows)
private def box17503_7_gram251_right : Option (Grid 11) := box17503_7_gram251_rightRows.map Grid.ofRows
private theorem box17503_7_gram251_right_eq : splitChild? row17503Orientation.signs box17503_7_gram251_run8 0 0 1 10 (58271646482075) true = box17503_7_gram251_right := by decide +kernel

private def box17503_7_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram251_left.bind (run row17503Orientation.signs 8 0xa192a94292a142a1a25121a042989276a974a2517251425182a021a05187a08782a597a487a175a174a154a17451a25151a887a375a184a154a1a381a081a041))).map Grid.toRows)
private def box17503_7_gram252_run0 : Option (Grid 11) := box17503_7_gram252_run0Rows.map Grid.ofRows
private theorem box17503_7_gram252_run0_eq : (box17503_7_gram251_left.bind (run row17503Orientation.signs 8 0xa192a94292a142a1a25121a042989276a974a2517251425182a021a05187a08782a597a487a175a174a154a17451a25151a887a375a184a154a1a381a081a041)) = box17503_7_gram252_run0 := by decide +kernel

private def box17503_7_gram252_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram252_run0.bind (run row17503Orientation.signs 8 0xa192a94292a142a1a25121a042989276a974a2517251425182a021a05187a08782a597a487a175a174a154a17451a251))).map Grid.toRows)
private def box17503_7_gram252_run8 : Option (Grid 11) := box17503_7_gram252_run8Rows.map Grid.ofRows
private theorem box17503_7_gram252_run8_eq : (box17503_7_gram252_run0.bind (run row17503Orientation.signs 8 0xa192a94292a142a1a25121a042989276a974a2517251425182a021a05187a08782a597a487a175a174a154a17451a251)) = box17503_7_gram252_run8 := by decide +kernel

private def box17503_7_gram252_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram252_run8.bind (run row17503Orientation.signs 8 0xa192a94292a142a1a25121a042989276a974a2517251425182a021a05187a087))).map Grid.toRows)
private def box17503_7_gram252_run16 : Option (Grid 11) := box17503_7_gram252_run16Rows.map Grid.ofRows
private theorem box17503_7_gram252_run16_eq : (box17503_7_gram252_run8.bind (run row17503Orientation.signs 8 0xa192a94292a142a1a25121a042989276a974a2517251425182a021a05187a087)) = box17503_7_gram252_run16 := by decide +kernel

private def box17503_7_gram252_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram252_run16.bind (run row17503Orientation.signs 8 0xa192a94292a142a1a25121a042989276))).map Grid.toRows)
private def box17503_7_gram252_run24 : Option (Grid 11) := box17503_7_gram252_run24Rows.map Grid.ofRows
private theorem box17503_7_gram252_run24_eq : (box17503_7_gram252_run16.bind (run row17503Orientation.signs 8 0xa192a94292a142a1a25121a042989276)) = box17503_7_gram252_run24 := by decide +kernel

private theorem box17503_7_gram252_run : box17503_7_gram251_left.bind (run row17503Orientation.signs 32 0xa192a94292a142a1a25121a042989276a974a2517251425182a021a05187a08782a597a487a175a174a154a17451a25151a887a375a184a154a1a381a081a041) = box17503_7_gram252_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0xa192a94292a142a1a25121a042989276a974a2517251425182a021a05187a08782a597a487a175a174a154a17451a25151a887a375a184a154a1a381a081a041 box17503_7_gram252_run0_eq (run_from_eq row17503Orientation.signs 8 16 0xa192a94292a142a1a25121a042989276a974a2517251425182a021a05187a08782a597a487a175a174a154a17451a251 box17503_7_gram252_run8_eq (run_from_eq row17503Orientation.signs 8 8 0xa192a94292a142a1a25121a042989276a974a2517251425182a021a05187a087 box17503_7_gram252_run16_eq (box17503_7_gram252_run24_eq)))

def box17503_7_gram252 : Tree 11 := .close 32 0xa192a94292a142a1a25121a042989276a974a2517251425182a021a05187a08782a597a487a175a174a154a17451a25151a887a375a184a154a1a381a081a041
private theorem box17503_7_gram252_checked : box17503_7_gram252.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram251_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram252_run (by decide +kernel)

private def box17503_7_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram251_right.bind (run row17503Orientation.signs 8 0x97a475a174a17451a25151a8518354a153a8a083a381))).map Grid.toRows)
private def box17503_7_gram253_run0 : Option (Grid 11) := box17503_7_gram253_run0Rows.map Grid.ofRows
private theorem box17503_7_gram253_run0_eq : (box17503_7_gram251_right.bind (run row17503Orientation.signs 8 0x97a475a174a17451a25151a8518354a153a8a083a381)) = box17503_7_gram253_run0 := by decide +kernel

private def box17503_7_gram253_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram253_run0.bind (run row17503Orientation.signs 3 0x97a475a174a1))).map Grid.toRows)
private def box17503_7_gram253_run8 : Option (Grid 11) := box17503_7_gram253_run8Rows.map Grid.ofRows
private theorem box17503_7_gram253_run8_eq : (box17503_7_gram253_run0.bind (run row17503Orientation.signs 3 0x97a475a174a1)) = box17503_7_gram253_run8 := by decide +kernel

private theorem box17503_7_gram253_run : box17503_7_gram251_right.bind (run row17503Orientation.signs 11 0x97a475a174a17451a25151a8518354a153a8a083a381) = box17503_7_gram253_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x97a475a174a17451a25151a8518354a153a8a083a381 box17503_7_gram253_run0_eq (box17503_7_gram253_run8_eq)

private def box17503_7_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram253_run8 0 0 1 8 (185376935159826) false).map Grid.toRows)
private def box17503_7_gram253_left : Option (Grid 11) := box17503_7_gram253_leftRows.map Grid.ofRows
private theorem box17503_7_gram253_left_eq : splitChild? row17503Orientation.signs box17503_7_gram253_run8 0 0 1 8 (185376935159826) false = box17503_7_gram253_left := by decide +kernel

private def box17503_7_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram253_run8 0 0 1 8 (185376935159826) true).map Grid.toRows)
private def box17503_7_gram253_right : Option (Grid 11) := box17503_7_gram253_rightRows.map Grid.ofRows
private theorem box17503_7_gram253_right_eq : splitChild? row17503Orientation.signs box17503_7_gram253_run8 0 0 1 8 (185376935159826) true = box17503_7_gram253_right := by decide +kernel

private def box17503_7_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram253_left.bind (run row17503Orientation.signs 8 0x927697a192a1a981a251725121a051a8918484a1a0818031))).map Grid.toRows)
private def box17503_7_gram254_run0 : Option (Grid 11) := box17503_7_gram254_run0Rows.map Grid.ofRows
private theorem box17503_7_gram254_run0_eq : (box17503_7_gram253_left.bind (run row17503Orientation.signs 8 0x927697a192a1a981a251725121a051a8918484a1a0818031)) = box17503_7_gram254_run0 := by decide +kernel

private def box17503_7_gram254_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram254_run0.bind (run row17503Orientation.signs 4 0x927697a192a1a981))).map Grid.toRows)
private def box17503_7_gram254_run8 : Option (Grid 11) := box17503_7_gram254_run8Rows.map Grid.ofRows
private theorem box17503_7_gram254_run8_eq : (box17503_7_gram254_run0.bind (run row17503Orientation.signs 4 0x927697a192a1a981)) = box17503_7_gram254_run8 := by decide +kernel

private theorem box17503_7_gram254_run : box17503_7_gram253_left.bind (run row17503Orientation.signs 12 0x927697a192a1a981a251725121a051a8918484a1a0818031) = box17503_7_gram254_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x927697a192a1a981a251725121a051a8918484a1a0818031 box17503_7_gram254_run0_eq (box17503_7_gram254_run8_eq)

def box17503_7_gram254 : Tree 11 := .close 12 0x927697a192a1a981a251725121a051a8918484a1a0818031
private theorem box17503_7_gram254_checked : box17503_7_gram254.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram253_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram254_run (by decide +kernel)

private def box17503_7_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram253_right.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a2517251a94121a051a8918484a1a0818031))).map Grid.toRows)
private def box17503_7_gram255_run0 : Option (Grid 11) := box17503_7_gram255_run0Rows.map Grid.ofRows
private theorem box17503_7_gram255_run0_eq : (box17503_7_gram253_right.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a2517251a94121a051a8918484a1a0818031)) = box17503_7_gram255_run0 := by decide +kernel

private def box17503_7_gram255_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram255_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a251))).map Grid.toRows)
private def box17503_7_gram255_run8 : Option (Grid 11) := box17503_7_gram255_run8Rows.map Grid.ofRows
private theorem box17503_7_gram255_run8_eq : (box17503_7_gram255_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a251)) = box17503_7_gram255_run8 := by decide +kernel

private theorem box17503_7_gram255_run : box17503_7_gram253_right.bind (run row17503Orientation.signs 16 0x21a7219772969276976297a192a1a2517251a94121a051a8918484a1a0818031) = box17503_7_gram255_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x21a7219772969276976297a192a1a2517251a94121a051a8918484a1a0818031 box17503_7_gram255_run0_eq (box17503_7_gram255_run8_eq)

def box17503_7_gram255 : Tree 11 := .close 16 0x21a7219772969276976297a192a1a2517251a94121a051a8918484a1a0818031
private theorem box17503_7_gram255_checked : box17503_7_gram255.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram253_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram255_run (by decide +kernel)

def box17503_7_gram253 : Tree 11 := .split 11 0x97a475a174a17451a25151a8518354a153a8a083a381 1 8 (185376935159826) box17503_7_gram254 box17503_7_gram255
private theorem box17503_7_gram253_checked : box17503_7_gram253.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram251_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram253_run box17503_7_gram253_left_eq box17503_7_gram253_right_eq box17503_7_gram254_checked box17503_7_gram255_checked

def box17503_7_gram251 : Tree 11 := .split 9 0x75a140315183438175a853a851a884a1a381 1 10 (58271646482075) box17503_7_gram252 box17503_7_gram253
private theorem box17503_7_gram251_checked : box17503_7_gram251.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram243_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram251_run box17503_7_gram251_left_eq box17503_7_gram251_right_eq box17503_7_gram252_checked box17503_7_gram253_checked

def box17503_7_gram243 : Tree 11 := .split 2 0x84318031 8 10 (-108957103927982) box17503_7_gram244 box17503_7_gram251
private theorem box17503_7_gram243_checked : box17503_7_gram243.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram241_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram243_run box17503_7_gram243_left_eq box17503_7_gram243_right_eq box17503_7_gram244_checked box17503_7_gram251_checked

def box17503_7_gram241 : Tree 11 := .split 0 0x0 1 8 (173097215861337) box17503_7_gram242 box17503_7_gram243
private theorem box17503_7_gram241_checked : box17503_7_gram241.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram215_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram241_run box17503_7_gram241_left_eq box17503_7_gram241_right_eq box17503_7_gram242_checked box17503_7_gram243_checked

def box17503_7_gram215 : Tree 11 := .split 0 0x0 8 10 (-121628468289458) box17503_7_gram216 box17503_7_gram241
theorem box17503_7_gram215_checked : box17503_7_gram215.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram214_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram215_run box17503_7_gram215_left_eq box17503_7_gram215_right_eq box17503_7_gram216_checked box17503_7_gram241_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
