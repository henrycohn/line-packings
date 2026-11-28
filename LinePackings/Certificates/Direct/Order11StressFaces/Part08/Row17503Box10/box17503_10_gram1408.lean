module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

/-! # Gram checks for row 17503 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_10_gram1408_run : box17503_10_gram1407_left.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram1407_left :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram1407_left

private def box17503_10_gram1408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1407_left 0 0 8 10 (-23591716447108) false).map Grid.toRows)
private def box17503_10_gram1408_left : Option (Grid 11) := box17503_10_gram1408_leftRows.map Grid.ofRows
private theorem box17503_10_gram1408_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1407_left 0 0 8 10 (-23591716447108) false = box17503_10_gram1408_left := by decide +kernel

private def box17503_10_gram1408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1407_left 0 0 8 10 (-23591716447108) true).map Grid.toRows)
private def box17503_10_gram1408_right : Option (Grid 11) := box17503_10_gram1408_rightRows.map Grid.ofRows
private theorem box17503_10_gram1408_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1407_left 0 0 8 10 (-23591716447108) true = box17503_10_gram1408_right := by decide +kernel

private theorem box17503_10_gram1409_run : box17503_10_gram1408_left.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram1408_left :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram1408_left

private def box17503_10_gram1409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1408_left 0 0 1 10 (123794306852360) false).map Grid.toRows)
private def box17503_10_gram1409_left : Option (Grid 11) := box17503_10_gram1409_leftRows.map Grid.ofRows
private theorem box17503_10_gram1409_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1408_left 0 0 1 10 (123794306852360) false = box17503_10_gram1409_left := by decide +kernel

private def box17503_10_gram1409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1408_left 0 0 1 10 (123794306852360) true).map Grid.toRows)
private def box17503_10_gram1409_right : Option (Grid 11) := box17503_10_gram1409_rightRows.map Grid.ofRows
private theorem box17503_10_gram1409_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1408_left 0 0 1 10 (123794306852360) true = box17503_10_gram1409_right := by decide +kernel

private def box17503_10_gram1410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1409_left.bind (run row17503Orientation.signs 2 0xa083a381))).map Grid.toRows)
private def box17503_10_gram1410_run0 : Option (Grid 11) := box17503_10_gram1410_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1410_run0_eq : (box17503_10_gram1409_left.bind (run row17503Orientation.signs 2 0xa083a381)) = box17503_10_gram1410_run0 := by decide +kernel

private theorem box17503_10_gram1410_run : box17503_10_gram1409_left.bind (run row17503Orientation.signs 2 0xa083a381) = box17503_10_gram1410_run0 :=
  box17503_10_gram1410_run0_eq

private def box17503_10_gram1410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1410_run0 0 0 1 8 (126034387028458) false).map Grid.toRows)
private def box17503_10_gram1410_left : Option (Grid 11) := box17503_10_gram1410_leftRows.map Grid.ofRows
private theorem box17503_10_gram1410_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1410_run0 0 0 1 8 (126034387028458) false = box17503_10_gram1410_left := by decide +kernel

private def box17503_10_gram1410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1410_run0 0 0 1 8 (126034387028458) true).map Grid.toRows)
private def box17503_10_gram1410_right : Option (Grid 11) := box17503_10_gram1410_rightRows.map Grid.ofRows
private theorem box17503_10_gram1410_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1410_run0 0 0 1 8 (126034387028458) true = box17503_10_gram1410_right := by decide +kernel

private def box17503_10_gram1411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1410_left.bind (run row17503Orientation.signs 3 0xa87387a18731))).map Grid.toRows)
private def box17503_10_gram1411_run0 : Option (Grid 11) := box17503_10_gram1411_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1411_run0_eq : (box17503_10_gram1410_left.bind (run row17503Orientation.signs 3 0xa87387a18731)) = box17503_10_gram1411_run0 := by decide +kernel

private theorem box17503_10_gram1411_run : box17503_10_gram1410_left.bind (run row17503Orientation.signs 3 0xa87387a18731) = box17503_10_gram1411_run0 :=
  box17503_10_gram1411_run0_eq

def box17503_10_gram1411 : Tree 11 := .close 3 0xa87387a18731
private theorem box17503_10_gram1411_checked : box17503_10_gram1411.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1410_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1411_run (by decide +kernel)

private def box17503_10_gram1412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1410_right.bind (run row17503Orientation.signs 5 0x518353a8a381a0818031))).map Grid.toRows)
private def box17503_10_gram1412_run0 : Option (Grid 11) := box17503_10_gram1412_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1412_run0_eq : (box17503_10_gram1410_right.bind (run row17503Orientation.signs 5 0x518353a8a381a0818031)) = box17503_10_gram1412_run0 := by decide +kernel

private theorem box17503_10_gram1412_run : box17503_10_gram1410_right.bind (run row17503Orientation.signs 5 0x518353a8a381a0818031) = box17503_10_gram1412_run0 :=
  box17503_10_gram1412_run0_eq

private def box17503_10_gram1412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1412_run0 0 0 1 10 (111268983051703) false).map Grid.toRows)
private def box17503_10_gram1412_left : Option (Grid 11) := box17503_10_gram1412_leftRows.map Grid.ofRows
private theorem box17503_10_gram1412_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1412_run0 0 0 1 10 (111268983051703) false = box17503_10_gram1412_left := by decide +kernel

private def box17503_10_gram1412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1412_run0 0 0 1 10 (111268983051703) true).map Grid.toRows)
private def box17503_10_gram1412_right : Option (Grid 11) := box17503_10_gram1412_rightRows.map Grid.ofRows
private theorem box17503_10_gram1412_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1412_run0 0 0 1 10 (111268983051703) true = box17503_10_gram1412_right := by decide +kernel

private def box17503_10_gram1413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1412_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381))).map Grid.toRows)
private def box17503_10_gram1413_run0 : Option (Grid 11) := box17503_10_gram1413_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1413_run0_eq : (box17503_10_gram1412_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381)) = box17503_10_gram1413_run0 := by decide +kernel

private theorem box17503_10_gram1413_run : box17503_10_gram1412_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381) = box17503_10_gram1413_run0 :=
  box17503_10_gram1413_run0_eq

def box17503_10_gram1413 : Tree 11 := .close 4 0x817387a187a3a381
private theorem box17503_10_gram1413_checked : box17503_10_gram1413.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1412_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1413_run (by decide +kernel)

private def box17503_10_gram1414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1412_right.bind (run row17503Orientation.signs 8 0x312021a99276a28572859184a97475a174a19781748184a082a0a0879184718387a1a25175a851a887a384a140a1a381))).map Grid.toRows)
private def box17503_10_gram1414_run0 : Option (Grid 11) := box17503_10_gram1414_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1414_run0_eq : (box17503_10_gram1412_right.bind (run row17503Orientation.signs 8 0x312021a99276a28572859184a97475a174a19781748184a082a0a0879184718387a1a25175a851a887a384a140a1a381)) = box17503_10_gram1414_run0 := by decide +kernel

private def box17503_10_gram1414_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1414_run0.bind (run row17503Orientation.signs 8 0x312021a99276a28572859184a97475a174a19781748184a082a0a08791847183))).map Grid.toRows)
private def box17503_10_gram1414_run8 : Option (Grid 11) := box17503_10_gram1414_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1414_run8_eq : (box17503_10_gram1414_run0.bind (run row17503Orientation.signs 8 0x312021a99276a28572859184a97475a174a19781748184a082a0a08791847183)) = box17503_10_gram1414_run8 := by decide +kernel

private def box17503_10_gram1414_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1414_run8.bind (run row17503Orientation.signs 8 0x312021a99276a28572859184a97475a1))).map Grid.toRows)
private def box17503_10_gram1414_run16 : Option (Grid 11) := box17503_10_gram1414_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1414_run16_eq : (box17503_10_gram1414_run8.bind (run row17503Orientation.signs 8 0x312021a99276a28572859184a97475a1)) = box17503_10_gram1414_run16 := by decide +kernel

private theorem box17503_10_gram1414_run : box17503_10_gram1412_right.bind (run row17503Orientation.signs 24 0x312021a99276a28572859184a97475a174a19781748184a082a0a0879184718387a1a25175a851a887a384a140a1a381) = box17503_10_gram1414_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x312021a99276a28572859184a97475a174a19781748184a082a0a0879184718387a1a25175a851a887a384a140a1a381 box17503_10_gram1414_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x312021a99276a28572859184a97475a174a19781748184a082a0a08791847183 box17503_10_gram1414_run8_eq (box17503_10_gram1414_run16_eq))

def box17503_10_gram1414 : Tree 11 := .close 24 0x312021a99276a28572859184a97475a174a19781748184a082a0a0879184718387a1a25175a851a887a384a140a1a381
private theorem box17503_10_gram1414_checked : box17503_10_gram1414.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1412_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1414_run (by decide +kernel)

def box17503_10_gram1412 : Tree 11 := .split 5 0x518353a8a381a0818031 1 10 (111268983051703) box17503_10_gram1413 box17503_10_gram1414
private theorem box17503_10_gram1412_checked : box17503_10_gram1412.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1410_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1412_run box17503_10_gram1412_left_eq box17503_10_gram1412_right_eq box17503_10_gram1413_checked box17503_10_gram1414_checked

def box17503_10_gram1410 : Tree 11 := .split 2 0xa083a381 1 8 (126034387028458) box17503_10_gram1411 box17503_10_gram1412
private theorem box17503_10_gram1410_checked : box17503_10_gram1410.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1409_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1410_run box17503_10_gram1410_left_eq box17503_10_gram1410_right_eq box17503_10_gram1411_checked box17503_10_gram1412_checked

private def box17503_10_gram1415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1409_right.bind (run row17503Orientation.signs 2 0x51a4a041))).map Grid.toRows)
private def box17503_10_gram1415_run0 : Option (Grid 11) := box17503_10_gram1415_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1415_run0_eq : (box17503_10_gram1409_right.bind (run row17503Orientation.signs 2 0x51a4a041)) = box17503_10_gram1415_run0 := by decide +kernel

private theorem box17503_10_gram1415_run : box17503_10_gram1409_right.bind (run row17503Orientation.signs 2 0x51a4a041) = box17503_10_gram1415_run0 :=
  box17503_10_gram1415_run0_eq

private def box17503_10_gram1415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1415_run0 0 0 1 8 (126034387028458) false).map Grid.toRows)
private def box17503_10_gram1415_left : Option (Grid 11) := box17503_10_gram1415_leftRows.map Grid.ofRows
private theorem box17503_10_gram1415_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1415_run0 0 0 1 8 (126034387028458) false = box17503_10_gram1415_left := by decide +kernel

private def box17503_10_gram1415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1415_run0 0 0 1 8 (126034387028458) true).map Grid.toRows)
private def box17503_10_gram1415_right : Option (Grid 11) := box17503_10_gram1415_rightRows.map Grid.ofRows
private theorem box17503_10_gram1415_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1415_run0 0 0 1 8 (126034387028458) true = box17503_10_gram1415_right := by decide +kernel

private def box17503_10_gram1416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1415_left.bind (run row17503Orientation.signs 8 0x9432329192319321432142a021303210a28521a49184429393819231403184a082a03240213043104298a285918443819231403184a082a042a032a032804310a285a341403182a04310a28593814381403184a082a04310a2854381403184a082a0a251431051a891844381408184a021a0518050a840a1a0818031))).map Grid.toRows)
private def box17503_10_gram1416_run0 : Option (Grid 11) := box17503_10_gram1416_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1416_run0_eq : (box17503_10_gram1415_left.bind (run row17503Orientation.signs 8 0x9432329192319321432142a021303210a28521a49184429393819231403184a082a03240213043104298a285918443819231403184a082a042a032a032804310a285a341403182a04310a28593814381403184a082a04310a2854381403184a082a0a251431051a891844381408184a021a0518050a840a1a0818031)) = box17503_10_gram1416_run0 := by decide +kernel

private def box17503_10_gram1416_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1416_run0.bind (run row17503Orientation.signs 8 0x9432329192319321432142a021303210a28521a49184429393819231403184a082a03240213043104298a285918443819231403184a082a042a032a032804310a285a341403182a04310a28593814381403184a082a04310a2854381403184a082a0a251431051a891844381))).map Grid.toRows)
private def box17503_10_gram1416_run8 : Option (Grid 11) := box17503_10_gram1416_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1416_run8_eq : (box17503_10_gram1416_run0.bind (run row17503Orientation.signs 8 0x9432329192319321432142a021303210a28521a49184429393819231403184a082a03240213043104298a285918443819231403184a082a042a032a032804310a285a341403182a04310a28593814381403184a082a04310a2854381403184a082a0a251431051a891844381)) = box17503_10_gram1416_run8 := by decide +kernel

private def box17503_10_gram1416_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1416_run8.bind (run row17503Orientation.signs 8 0x9432329192319321432142a021303210a28521a49184429393819231403184a082a03240213043104298a285918443819231403184a082a042a032a032804310a285a341403182a04310a28593814381403184a082a04310a2854381))).map Grid.toRows)
private def box17503_10_gram1416_run16 : Option (Grid 11) := box17503_10_gram1416_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1416_run16_eq : (box17503_10_gram1416_run8.bind (run row17503Orientation.signs 8 0x9432329192319321432142a021303210a28521a49184429393819231403184a082a03240213043104298a285918443819231403184a082a042a032a032804310a285a341403182a04310a28593814381403184a082a04310a2854381)) = box17503_10_gram1416_run16 := by decide +kernel

private def box17503_10_gram1416_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1416_run16.bind (run row17503Orientation.signs 8 0x9432329192319321432142a021303210a28521a49184429393819231403184a082a03240213043104298a285918443819231403184a082a042a032a032804310a285a341403182a04310a285))).map Grid.toRows)
private def box17503_10_gram1416_run24 : Option (Grid 11) := box17503_10_gram1416_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1416_run24_eq : (box17503_10_gram1416_run16.bind (run row17503Orientation.signs 8 0x9432329192319321432142a021303210a28521a49184429393819231403184a082a03240213043104298a285918443819231403184a082a042a032a032804310a285a341403182a04310a285)) = box17503_10_gram1416_run24 := by decide +kernel

private def box17503_10_gram1416_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1416_run24.bind (run row17503Orientation.signs 8 0x9432329192319321432142a021303210a28521a49184429393819231403184a082a03240213043104298a285918443819231403184a082a042a032a0))).map Grid.toRows)
private def box17503_10_gram1416_run32 : Option (Grid 11) := box17503_10_gram1416_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1416_run32_eq : (box17503_10_gram1416_run24.bind (run row17503Orientation.signs 8 0x9432329192319321432142a021303210a28521a49184429393819231403184a082a03240213043104298a285918443819231403184a082a042a032a0)) = box17503_10_gram1416_run32 := by decide +kernel

private def box17503_10_gram1416_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1416_run32.bind (run row17503Orientation.signs 8 0x9432329192319321432142a021303210a28521a49184429393819231403184a082a03240213043104298a285))).map Grid.toRows)
private def box17503_10_gram1416_run40 : Option (Grid 11) := box17503_10_gram1416_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1416_run40_eq : (box17503_10_gram1416_run32.bind (run row17503Orientation.signs 8 0x9432329192319321432142a021303210a28521a49184429393819231403184a082a03240213043104298a285)) = box17503_10_gram1416_run40 := by decide +kernel

private def box17503_10_gram1416_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1416_run40.bind (run row17503Orientation.signs 8 0x9432329192319321432142a021303210a28521a49184429393819231))).map Grid.toRows)
private def box17503_10_gram1416_run48 : Option (Grid 11) := box17503_10_gram1416_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1416_run48_eq : (box17503_10_gram1416_run40.bind (run row17503Orientation.signs 8 0x9432329192319321432142a021303210a28521a49184429393819231)) = box17503_10_gram1416_run48 := by decide +kernel

private def box17503_10_gram1416_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1416_run48.bind (run row17503Orientation.signs 6 0x9432329192319321432142a0))).map Grid.toRows)
private def box17503_10_gram1416_run56 : Option (Grid 11) := box17503_10_gram1416_run56Rows.map Grid.ofRows
private theorem box17503_10_gram1416_run56_eq : (box17503_10_gram1416_run48.bind (run row17503Orientation.signs 6 0x9432329192319321432142a0)) = box17503_10_gram1416_run56 := by decide +kernel

private theorem box17503_10_gram1416_run : box17503_10_gram1415_left.bind (run row17503Orientation.signs 62 0x9432329192319321432142a021303210a28521a49184429393819231403184a082a03240213043104298a285918443819231403184a082a042a032a032804310a285a341403182a04310a28593814381403184a082a04310a2854381403184a082a0a251431051a891844381408184a021a0518050a840a1a0818031) = box17503_10_gram1416_run56 :=
  run_from_eq row17503Orientation.signs 8 54 0x9432329192319321432142a021303210a28521a49184429393819231403184a082a03240213043104298a285918443819231403184a082a042a032a032804310a285a341403182a04310a28593814381403184a082a04310a2854381403184a082a0a251431051a891844381408184a021a0518050a840a1a0818031 box17503_10_gram1416_run0_eq (run_from_eq row17503Orientation.signs 8 46 0x9432329192319321432142a021303210a28521a49184429393819231403184a082a03240213043104298a285918443819231403184a082a042a032a032804310a285a341403182a04310a28593814381403184a082a04310a2854381403184a082a0a251431051a891844381 box17503_10_gram1416_run8_eq (run_from_eq row17503Orientation.signs 8 38 0x9432329192319321432142a021303210a28521a49184429393819231403184a082a03240213043104298a285918443819231403184a082a042a032a032804310a285a341403182a04310a28593814381403184a082a04310a2854381 box17503_10_gram1416_run16_eq (run_from_eq row17503Orientation.signs 8 30 0x9432329192319321432142a021303210a28521a49184429393819231403184a082a03240213043104298a285918443819231403184a082a042a032a032804310a285a341403182a04310a285 box17503_10_gram1416_run24_eq (run_from_eq row17503Orientation.signs 8 22 0x9432329192319321432142a021303210a28521a49184429393819231403184a082a03240213043104298a285918443819231403184a082a042a032a0 box17503_10_gram1416_run32_eq (run_from_eq row17503Orientation.signs 8 14 0x9432329192319321432142a021303210a28521a49184429393819231403184a082a03240213043104298a285 box17503_10_gram1416_run40_eq (run_from_eq row17503Orientation.signs 8 6 0x9432329192319321432142a021303210a28521a49184429393819231 box17503_10_gram1416_run48_eq (box17503_10_gram1416_run56_eq)))))))

def box17503_10_gram1416 : Tree 11 := .close 62 0x9432329192319321432142a021303210a28521a49184429393819231403184a082a03240213043104298a285918443819231403184a082a042a032a032804310a285a341403182a04310a28593814381403184a082a04310a2854381403184a082a0a251431051a891844381408184a021a0518050a840a1a0818031
private theorem box17503_10_gram1416_checked : box17503_10_gram1416.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1415_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1416_run (by decide +kernel)

private def box17503_10_gram1417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1415_right.bind (run row17503Orientation.signs 2 0xa0818031))).map Grid.toRows)
private def box17503_10_gram1417_run0 : Option (Grid 11) := box17503_10_gram1417_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1417_run0_eq : (box17503_10_gram1415_right.bind (run row17503Orientation.signs 2 0xa0818031)) = box17503_10_gram1417_run0 := by decide +kernel

private theorem box17503_10_gram1417_run : box17503_10_gram1415_right.bind (run row17503Orientation.signs 2 0xa0818031) = box17503_10_gram1417_run0 :=
  box17503_10_gram1417_run0_eq

private def box17503_10_gram1417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1417_run0 0 0 1 10 (136319630653016) false).map Grid.toRows)
private def box17503_10_gram1417_left : Option (Grid 11) := box17503_10_gram1417_leftRows.map Grid.ofRows
private theorem box17503_10_gram1417_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1417_run0 0 0 1 10 (136319630653016) false = box17503_10_gram1417_left := by decide +kernel

private def box17503_10_gram1417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1417_run0 0 0 1 10 (136319630653016) true).map Grid.toRows)
private def box17503_10_gram1417_right : Option (Grid 11) := box17503_10_gram1417_rightRows.map Grid.ofRows
private theorem box17503_10_gram1417_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1417_run0 0 0 1 10 (136319630653016) true = box17503_10_gram1417_right := by decide +kernel

private def box17503_10_gram1418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1417_left.bind (run row17503Orientation.signs 8 0xa285923182a021a032a8a28582a0a28582a0a28582a0a28582a0a28582a0a285938182a09184a25184a051a840a1a381a081))).map Grid.toRows)
private def box17503_10_gram1418_run0 : Option (Grid 11) := box17503_10_gram1418_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1418_run0_eq : (box17503_10_gram1417_left.bind (run row17503Orientation.signs 8 0xa285923182a021a032a8a28582a0a28582a0a28582a0a28582a0a28582a0a285938182a09184a25184a051a840a1a381a081)) = box17503_10_gram1418_run0 := by decide +kernel

private def box17503_10_gram1418_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1418_run0.bind (run row17503Orientation.signs 8 0xa285923182a021a032a8a28582a0a28582a0a28582a0a28582a0a28582a0a2859381))).map Grid.toRows)
private def box17503_10_gram1418_run8 : Option (Grid 11) := box17503_10_gram1418_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1418_run8_eq : (box17503_10_gram1418_run0.bind (run row17503Orientation.signs 8 0xa285923182a021a032a8a28582a0a28582a0a28582a0a28582a0a28582a0a2859381)) = box17503_10_gram1418_run8 := by decide +kernel

private def box17503_10_gram1418_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1418_run8.bind (run row17503Orientation.signs 8 0xa285923182a021a032a8a28582a0a28582a0))).map Grid.toRows)
private def box17503_10_gram1418_run16 : Option (Grid 11) := box17503_10_gram1418_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1418_run16_eq : (box17503_10_gram1418_run8.bind (run row17503Orientation.signs 8 0xa285923182a021a032a8a28582a0a28582a0)) = box17503_10_gram1418_run16 := by decide +kernel

private def box17503_10_gram1418_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1418_run16.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_10_gram1418_run24 : Option (Grid 11) := box17503_10_gram1418_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1418_run24_eq : (box17503_10_gram1418_run16.bind (run row17503Orientation.signs 1 0xa285)) = box17503_10_gram1418_run24 := by decide +kernel

private theorem box17503_10_gram1418_run : box17503_10_gram1417_left.bind (run row17503Orientation.signs 25 0xa285923182a021a032a8a28582a0a28582a0a28582a0a28582a0a28582a0a285938182a09184a25184a051a840a1a381a081) = box17503_10_gram1418_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa285923182a021a032a8a28582a0a28582a0a28582a0a28582a0a28582a0a285938182a09184a25184a051a840a1a381a081 box17503_10_gram1418_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa285923182a021a032a8a28582a0a28582a0a28582a0a28582a0a28582a0a2859381 box17503_10_gram1418_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa285923182a021a032a8a28582a0a28582a0 box17503_10_gram1418_run16_eq (box17503_10_gram1418_run24_eq)))

private def box17503_10_gram1418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1418_run24 0 0 8 10 (-36117040247765) false).map Grid.toRows)
private def box17503_10_gram1418_left : Option (Grid 11) := box17503_10_gram1418_leftRows.map Grid.ofRows
private theorem box17503_10_gram1418_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1418_run24 0 0 8 10 (-36117040247765) false = box17503_10_gram1418_left := by decide +kernel

private def box17503_10_gram1418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1418_run24 0 0 8 10 (-36117040247765) true).map Grid.toRows)
private def box17503_10_gram1418_right : Option (Grid 11) := box17503_10_gram1418_rightRows.map Grid.ofRows
private theorem box17503_10_gram1418_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1418_run24 0 0 8 10 (-36117040247765) true = box17503_10_gram1418_right := by decide +kernel

private def box17503_10_gram1419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1418_left.bind (run row17503Orientation.signs 8 0x809490626052603240a1657192319031321075a850a86198a08791a421a47183a9828652615287a192a1a98182a042a021a051a870a84298a285918487a3a38184a082a0))).map Grid.toRows)
private def box17503_10_gram1419_run0 : Option (Grid 11) := box17503_10_gram1419_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1419_run0_eq : (box17503_10_gram1418_left.bind (run row17503Orientation.signs 8 0x809490626052603240a1657192319031321075a850a86198a08791a421a47183a9828652615287a192a1a98182a042a021a051a870a84298a285918487a3a38184a082a0)) = box17503_10_gram1419_run0 := by decide +kernel

private def box17503_10_gram1419_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1419_run0.bind (run row17503Orientation.signs 8 0x809490626052603240a1657192319031321075a850a86198a08791a421a47183a9828652615287a192a1a98182a042a021a051a8))).map Grid.toRows)
private def box17503_10_gram1419_run8 : Option (Grid 11) := box17503_10_gram1419_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1419_run8_eq : (box17503_10_gram1419_run0.bind (run row17503Orientation.signs 8 0x809490626052603240a1657192319031321075a850a86198a08791a421a47183a9828652615287a192a1a98182a042a021a051a8)) = box17503_10_gram1419_run8 := by decide +kernel

private def box17503_10_gram1419_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1419_run8.bind (run row17503Orientation.signs 8 0x809490626052603240a1657192319031321075a850a86198a08791a421a47183a9828652))).map Grid.toRows)
private def box17503_10_gram1419_run16 : Option (Grid 11) := box17503_10_gram1419_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1419_run16_eq : (box17503_10_gram1419_run8.bind (run row17503Orientation.signs 8 0x809490626052603240a1657192319031321075a850a86198a08791a421a47183a9828652)) = box17503_10_gram1419_run16 := by decide +kernel

private def box17503_10_gram1419_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1419_run16.bind (run row17503Orientation.signs 8 0x809490626052603240a1657192319031321075a8))).map Grid.toRows)
private def box17503_10_gram1419_run24 : Option (Grid 11) := box17503_10_gram1419_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1419_run24_eq : (box17503_10_gram1419_run16.bind (run row17503Orientation.signs 8 0x809490626052603240a1657192319031321075a8)) = box17503_10_gram1419_run24 := by decide +kernel

private def box17503_10_gram1419_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1419_run24.bind (run row17503Orientation.signs 2 0x80949062))).map Grid.toRows)
private def box17503_10_gram1419_run32 : Option (Grid 11) := box17503_10_gram1419_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1419_run32_eq : (box17503_10_gram1419_run24.bind (run row17503Orientation.signs 2 0x80949062)) = box17503_10_gram1419_run32 := by decide +kernel

private theorem box17503_10_gram1419_run : box17503_10_gram1418_left.bind (run row17503Orientation.signs 34 0x809490626052603240a1657192319031321075a850a86198a08791a421a47183a9828652615287a192a1a98182a042a021a051a870a84298a285918487a3a38184a082a0) = box17503_10_gram1419_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x809490626052603240a1657192319031321075a850a86198a08791a421a47183a9828652615287a192a1a98182a042a021a051a870a84298a285918487a3a38184a082a0 box17503_10_gram1419_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x809490626052603240a1657192319031321075a850a86198a08791a421a47183a9828652615287a192a1a98182a042a021a051a8 box17503_10_gram1419_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x809490626052603240a1657192319031321075a850a86198a08791a421a47183a9828652 box17503_10_gram1419_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x809490626052603240a1657192319031321075a8 box17503_10_gram1419_run24_eq (box17503_10_gram1419_run32_eq))))

def box17503_10_gram1419 : Tree 11 := .close 34 0x809490626052603240a1657192319031321075a850a86198a08791a421a47183a9828652615287a192a1a98182a042a021a051a870a84298a285918487a3a38184a082a0
private theorem box17503_10_gram1419_checked : box17503_10_gram1419.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1418_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1419_run (by decide +kernel)

private def box17503_10_gram1420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1418_right.bind (run row17503Orientation.signs 8 0x97629231972121a0324072a84298a08772969276a285728591a421a497839243a98287a175a193814381923184a082a042a075a832a851a84298a285918487a340a1a381a08184a082a0))).map Grid.toRows)
private def box17503_10_gram1420_run0 : Option (Grid 11) := box17503_10_gram1420_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1420_run0_eq : (box17503_10_gram1418_right.bind (run row17503Orientation.signs 8 0x97629231972121a0324072a84298a08772969276a285728591a421a497839243a98287a175a193814381923184a082a042a075a832a851a84298a285918487a340a1a381a08184a082a0)) = box17503_10_gram1420_run0 := by decide +kernel

private def box17503_10_gram1420_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1420_run0.bind (run row17503Orientation.signs 8 0x97629231972121a0324072a84298a08772969276a285728591a421a497839243a98287a175a193814381923184a082a042a075a832a851a84298))).map Grid.toRows)
private def box17503_10_gram1420_run8 : Option (Grid 11) := box17503_10_gram1420_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1420_run8_eq : (box17503_10_gram1420_run0.bind (run row17503Orientation.signs 8 0x97629231972121a0324072a84298a08772969276a285728591a421a497839243a98287a175a193814381923184a082a042a075a832a851a84298)) = box17503_10_gram1420_run8 := by decide +kernel

private def box17503_10_gram1420_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1420_run8.bind (run row17503Orientation.signs 8 0x97629231972121a0324072a84298a08772969276a285728591a421a497839243a98287a175a193814381))).map Grid.toRows)
private def box17503_10_gram1420_run16 : Option (Grid 11) := box17503_10_gram1420_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1420_run16_eq : (box17503_10_gram1420_run8.bind (run row17503Orientation.signs 8 0x97629231972121a0324072a84298a08772969276a285728591a421a497839243a98287a175a193814381)) = box17503_10_gram1420_run16 := by decide +kernel

private def box17503_10_gram1420_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1420_run16.bind (run row17503Orientation.signs 8 0x97629231972121a0324072a84298a08772969276a285728591a4))).map Grid.toRows)
private def box17503_10_gram1420_run24 : Option (Grid 11) := box17503_10_gram1420_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1420_run24_eq : (box17503_10_gram1420_run16.bind (run row17503Orientation.signs 8 0x97629231972121a0324072a84298a08772969276a285728591a4)) = box17503_10_gram1420_run24 := by decide +kernel

private def box17503_10_gram1420_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1420_run24.bind (run row17503Orientation.signs 5 0x97629231972121a03240))).map Grid.toRows)
private def box17503_10_gram1420_run32 : Option (Grid 11) := box17503_10_gram1420_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1420_run32_eq : (box17503_10_gram1420_run24.bind (run row17503Orientation.signs 5 0x97629231972121a03240)) = box17503_10_gram1420_run32 := by decide +kernel

private theorem box17503_10_gram1420_run : box17503_10_gram1418_right.bind (run row17503Orientation.signs 37 0x97629231972121a0324072a84298a08772969276a285728591a421a497839243a98287a175a193814381923184a082a042a075a832a851a84298a285918487a340a1a381a08184a082a0) = box17503_10_gram1420_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x97629231972121a0324072a84298a08772969276a285728591a421a497839243a98287a175a193814381923184a082a042a075a832a851a84298a285918487a340a1a381a08184a082a0 box17503_10_gram1420_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x97629231972121a0324072a84298a08772969276a285728591a421a497839243a98287a175a193814381923184a082a042a075a832a851a84298 box17503_10_gram1420_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x97629231972121a0324072a84298a08772969276a285728591a421a497839243a98287a175a193814381 box17503_10_gram1420_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x97629231972121a0324072a84298a08772969276a285728591a4 box17503_10_gram1420_run24_eq (box17503_10_gram1420_run32_eq))))

def box17503_10_gram1420 : Tree 11 := .close 37 0x97629231972121a0324072a84298a08772969276a285728591a421a497839243a98287a175a193814381923184a082a042a075a832a851a84298a285918487a340a1a381a08184a082a0
private theorem box17503_10_gram1420_checked : box17503_10_gram1420.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1418_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1420_run (by decide +kernel)

def box17503_10_gram1418 : Tree 11 := .split 25 0xa285923182a021a032a8a28582a0a28582a0a28582a0a28582a0a28582a0a285938182a09184a25184a051a840a1a381a081 8 10 (-36117040247765) box17503_10_gram1419 box17503_10_gram1420
private theorem box17503_10_gram1418_checked : box17503_10_gram1418.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1417_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1418_run box17503_10_gram1418_left_eq box17503_10_gram1418_right_eq box17503_10_gram1419_checked box17503_10_gram1420_checked

private def box17503_10_gram1421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1417_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a09381a25151a851a4918484a140a1a041))).map Grid.toRows)
private def box17503_10_gram1421_run0 : Option (Grid 11) := box17503_10_gram1421_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1421_run0_eq : (box17503_10_gram1417_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a09381a25151a851a4918484a140a1a041)) = box17503_10_gram1421_run0 := by decide +kernel

private def box17503_10_gram1421_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1421_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_10_gram1421_run8 : Option (Grid 11) := box17503_10_gram1421_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1421_run8_eq : (box17503_10_gram1421_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0)) = box17503_10_gram1421_run8 := by decide +kernel

private def box17503_10_gram1421_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1421_run8.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0))).map Grid.toRows)
private def box17503_10_gram1421_run16 : Option (Grid 11) := box17503_10_gram1421_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1421_run16_eq : (box17503_10_gram1421_run8.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0)) = box17503_10_gram1421_run16 := by decide +kernel

private theorem box17503_10_gram1421_run : box17503_10_gram1417_right.bind (run row17503Orientation.signs 20 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a09381a25151a851a4918484a140a1a041) = box17503_10_gram1421_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a09381a25151a851a4918484a140a1a041 box17503_10_gram1421_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0 box17503_10_gram1421_run8_eq (box17503_10_gram1421_run16_eq))

private def box17503_10_gram1421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1421_run16 0 0 8 10 (-36117040247765) false).map Grid.toRows)
private def box17503_10_gram1421_left : Option (Grid 11) := box17503_10_gram1421_leftRows.map Grid.ofRows
private theorem box17503_10_gram1421_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1421_run16 0 0 8 10 (-36117040247765) false = box17503_10_gram1421_left := by decide +kernel

private def box17503_10_gram1421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1421_run16 0 0 8 10 (-36117040247765) true).map Grid.toRows)
private def box17503_10_gram1421_right : Option (Grid 11) := box17503_10_gram1421_rightRows.map Grid.ofRows
private theorem box17503_10_gram1421_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1421_run16 0 0 8 10 (-36117040247765) true = box17503_10_gram1421_right := by decide +kernel

private def box17503_10_gram1422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1421_left.bind (run row17503Orientation.signs 8 0x4210409821a490a442939062603293819231321091a421a4a98292a1938182a042a021a04298a28591a4a98292a1a98182a021a0a2859184438184a0))).map Grid.toRows)
private def box17503_10_gram1422_run0 : Option (Grid 11) := box17503_10_gram1422_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1422_run0_eq : (box17503_10_gram1421_left.bind (run row17503Orientation.signs 8 0x4210409821a490a442939062603293819231321091a421a4a98292a1938182a042a021a04298a28591a4a98292a1a98182a021a0a2859184438184a0)) = box17503_10_gram1422_run0 := by decide +kernel

private def box17503_10_gram1422_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1422_run0.bind (run row17503Orientation.signs 8 0x4210409821a490a442939062603293819231321091a421a4a98292a1938182a042a021a04298a28591a4a982))).map Grid.toRows)
private def box17503_10_gram1422_run8 : Option (Grid 11) := box17503_10_gram1422_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1422_run8_eq : (box17503_10_gram1422_run0.bind (run row17503Orientation.signs 8 0x4210409821a490a442939062603293819231321091a421a4a98292a1938182a042a021a04298a28591a4a982)) = box17503_10_gram1422_run8 := by decide +kernel

private def box17503_10_gram1422_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1422_run8.bind (run row17503Orientation.signs 8 0x4210409821a490a442939062603293819231321091a421a4a98292a1))).map Grid.toRows)
private def box17503_10_gram1422_run16 : Option (Grid 11) := box17503_10_gram1422_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1422_run16_eq : (box17503_10_gram1422_run8.bind (run row17503Orientation.signs 8 0x4210409821a490a442939062603293819231321091a421a4a98292a1)) = box17503_10_gram1422_run16 := by decide +kernel

private def box17503_10_gram1422_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1422_run16.bind (run row17503Orientation.signs 6 0x4210409821a490a442939062))).map Grid.toRows)
private def box17503_10_gram1422_run24 : Option (Grid 11) := box17503_10_gram1422_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1422_run24_eq : (box17503_10_gram1422_run16.bind (run row17503Orientation.signs 6 0x4210409821a490a442939062)) = box17503_10_gram1422_run24 := by decide +kernel

private theorem box17503_10_gram1422_run : box17503_10_gram1421_left.bind (run row17503Orientation.signs 30 0x4210409821a490a442939062603293819231321091a421a4a98292a1938182a042a021a04298a28591a4a98292a1a98182a021a0a2859184438184a0) = box17503_10_gram1422_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x4210409821a490a442939062603293819231321091a421a4a98292a1938182a042a021a04298a28591a4a98292a1a98182a021a0a2859184438184a0 box17503_10_gram1422_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x4210409821a490a442939062603293819231321091a421a4a98292a1938182a042a021a04298a28591a4a982 box17503_10_gram1422_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x4210409821a490a442939062603293819231321091a421a4a98292a1 box17503_10_gram1422_run16_eq (box17503_10_gram1422_run24_eq)))

def box17503_10_gram1422 : Tree 11 := .close 30 0x4210409821a490a442939062603293819231321091a421a4a98292a1938182a042a021a04298a28591a4a98292a1a98182a021a0a2859184438184a0
private theorem box17503_10_gram1422_checked : box17503_10_gram1422.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1421_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1422_run (by decide +kernel)

private def box17503_10_gram1423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1421_right.bind (run row17503Orientation.signs 8 0x809490626032923121a03210a28591a421a4a9829381923182a021a032404298a28591844381923184a082a0431032a8a285918440a1a08184a082a042a021a0a380))).map Grid.toRows)
private def box17503_10_gram1423_run0 : Option (Grid 11) := box17503_10_gram1423_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1423_run0_eq : (box17503_10_gram1421_right.bind (run row17503Orientation.signs 8 0x809490626032923121a03210a28591a421a4a9829381923182a021a032404298a28591844381923184a082a0431032a8a285918440a1a08184a082a042a021a0a380)) = box17503_10_gram1423_run0 := by decide +kernel

private def box17503_10_gram1423_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1423_run0.bind (run row17503Orientation.signs 8 0x809490626032923121a03210a28591a421a4a9829381923182a021a032404298a28591844381923184a082a0431032a8a285))).map Grid.toRows)
private def box17503_10_gram1423_run8 : Option (Grid 11) := box17503_10_gram1423_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1423_run8_eq : (box17503_10_gram1423_run0.bind (run row17503Orientation.signs 8 0x809490626032923121a03210a28591a421a4a9829381923182a021a032404298a28591844381923184a082a0431032a8a285)) = box17503_10_gram1423_run8 := by decide +kernel

private def box17503_10_gram1423_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1423_run8.bind (run row17503Orientation.signs 8 0x809490626032923121a03210a28591a421a4a9829381923182a021a032404298a285))).map Grid.toRows)
private def box17503_10_gram1423_run16 : Option (Grid 11) := box17503_10_gram1423_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1423_run16_eq : (box17503_10_gram1423_run8.bind (run row17503Orientation.signs 8 0x809490626032923121a03210a28591a421a4a9829381923182a021a032404298a285)) = box17503_10_gram1423_run16 := by decide +kernel

private def box17503_10_gram1423_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1423_run16.bind (run row17503Orientation.signs 8 0x809490626032923121a03210a28591a421a4))).map Grid.toRows)
private def box17503_10_gram1423_run24 : Option (Grid 11) := box17503_10_gram1423_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1423_run24_eq : (box17503_10_gram1423_run16.bind (run row17503Orientation.signs 8 0x809490626032923121a03210a28591a421a4)) = box17503_10_gram1423_run24 := by decide +kernel

private def box17503_10_gram1423_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1423_run24.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_10_gram1423_run32 : Option (Grid 11) := box17503_10_gram1423_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1423_run32_eq : (box17503_10_gram1423_run24.bind (run row17503Orientation.signs 1 0x8094)) = box17503_10_gram1423_run32 := by decide +kernel

private theorem box17503_10_gram1423_run : box17503_10_gram1421_right.bind (run row17503Orientation.signs 33 0x809490626032923121a03210a28591a421a4a9829381923182a021a032404298a28591844381923184a082a0431032a8a285918440a1a08184a082a042a021a0a380) = box17503_10_gram1423_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x809490626032923121a03210a28591a421a4a9829381923182a021a032404298a28591844381923184a082a0431032a8a285918440a1a08184a082a042a021a0a380 box17503_10_gram1423_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x809490626032923121a03210a28591a421a4a9829381923182a021a032404298a28591844381923184a082a0431032a8a285 box17503_10_gram1423_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x809490626032923121a03210a28591a421a4a9829381923182a021a032404298a285 box17503_10_gram1423_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x809490626032923121a03210a28591a421a4 box17503_10_gram1423_run24_eq (box17503_10_gram1423_run32_eq))))

def box17503_10_gram1423 : Tree 11 := .close 33 0x809490626032923121a03210a28591a421a4a9829381923182a021a032404298a28591844381923184a082a0431032a8a285918440a1a08184a082a042a021a0a380
private theorem box17503_10_gram1423_checked : box17503_10_gram1423.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1421_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1423_run (by decide +kernel)

def box17503_10_gram1421 : Tree 11 := .split 20 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a09381a25151a851a4918484a140a1a041 8 10 (-36117040247765) box17503_10_gram1422 box17503_10_gram1423
private theorem box17503_10_gram1421_checked : box17503_10_gram1421.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1417_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1421_run box17503_10_gram1421_left_eq box17503_10_gram1421_right_eq box17503_10_gram1422_checked box17503_10_gram1423_checked

def box17503_10_gram1417 : Tree 11 := .split 2 0xa0818031 1 10 (136319630653016) box17503_10_gram1418 box17503_10_gram1421
private theorem box17503_10_gram1417_checked : box17503_10_gram1417.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1415_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1417_run box17503_10_gram1417_left_eq box17503_10_gram1417_right_eq box17503_10_gram1418_checked box17503_10_gram1421_checked

def box17503_10_gram1415 : Tree 11 := .split 2 0x51a4a041 1 8 (126034387028458) box17503_10_gram1416 box17503_10_gram1417
private theorem box17503_10_gram1415_checked : box17503_10_gram1415.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1409_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1415_run box17503_10_gram1415_left_eq box17503_10_gram1415_right_eq box17503_10_gram1416_checked box17503_10_gram1417_checked

def box17503_10_gram1409 : Tree 11 := .split 0 0x0 1 10 (123794306852360) box17503_10_gram1410 box17503_10_gram1415
private theorem box17503_10_gram1409_checked : box17503_10_gram1409.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1408_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1409_run box17503_10_gram1409_left_eq box17503_10_gram1409_right_eq box17503_10_gram1410_checked box17503_10_gram1415_checked

private def box17503_10_gram1424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1408_right.bind (run row17503Orientation.signs 1 0xa083))).map Grid.toRows)
private def box17503_10_gram1424_run0 : Option (Grid 11) := box17503_10_gram1424_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1424_run0_eq : (box17503_10_gram1408_right.bind (run row17503Orientation.signs 1 0xa083)) = box17503_10_gram1424_run0 := by decide +kernel

private theorem box17503_10_gram1424_run : box17503_10_gram1408_right.bind (run row17503Orientation.signs 1 0xa083) = box17503_10_gram1424_run0 :=
  box17503_10_gram1424_run0_eq

private def box17503_10_gram1424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1424_run0 0 0 1 10 (123794306852360) false).map Grid.toRows)
private def box17503_10_gram1424_left : Option (Grid 11) := box17503_10_gram1424_leftRows.map Grid.ofRows
private theorem box17503_10_gram1424_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1424_run0 0 0 1 10 (123794306852360) false = box17503_10_gram1424_left := by decide +kernel

private def box17503_10_gram1424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1424_run0 0 0 1 10 (123794306852360) true).map Grid.toRows)
private def box17503_10_gram1424_right : Option (Grid 11) := box17503_10_gram1424_rightRows.map Grid.ofRows
private theorem box17503_10_gram1424_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1424_run0 0 0 1 10 (123794306852360) true = box17503_10_gram1424_right := by decide +kernel

private theorem box17503_10_gram1425_run : box17503_10_gram1424_left.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram1424_left :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram1424_left

private def box17503_10_gram1425_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1424_left 0 0 1 8 (126034387028458) false).map Grid.toRows)
private def box17503_10_gram1425_left : Option (Grid 11) := box17503_10_gram1425_leftRows.map Grid.ofRows
private theorem box17503_10_gram1425_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1424_left 0 0 1 8 (126034387028458) false = box17503_10_gram1425_left := by decide +kernel

private def box17503_10_gram1425_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1424_left 0 0 1 8 (126034387028458) true).map Grid.toRows)
private def box17503_10_gram1425_right : Option (Grid 11) := box17503_10_gram1425_rightRows.map Grid.ofRows
private theorem box17503_10_gram1425_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1424_left 0 0 1 8 (126034387028458) true = box17503_10_gram1425_right := by decide +kernel

private def box17503_10_gram1426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1425_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_10_gram1426_run0 : Option (Grid 11) := box17503_10_gram1426_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1426_run0_eq : (box17503_10_gram1425_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_10_gram1426_run0 := by decide +kernel

private theorem box17503_10_gram1426_run : box17503_10_gram1425_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_10_gram1426_run0 :=
  box17503_10_gram1426_run0_eq

def box17503_10_gram1426 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_10_gram1426_checked : box17503_10_gram1426.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1425_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1426_run (by decide +kernel)

private def box17503_10_gram1427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1425_right.bind (run row17503Orientation.signs 6 0x71a887a3a380a381a0818031))).map Grid.toRows)
private def box17503_10_gram1427_run0 : Option (Grid 11) := box17503_10_gram1427_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1427_run0_eq : (box17503_10_gram1425_right.bind (run row17503Orientation.signs 6 0x71a887a3a380a381a0818031)) = box17503_10_gram1427_run0 := by decide +kernel

private theorem box17503_10_gram1427_run : box17503_10_gram1425_right.bind (run row17503Orientation.signs 6 0x71a887a3a380a381a0818031) = box17503_10_gram1427_run0 :=
  box17503_10_gram1427_run0_eq

private def box17503_10_gram1427_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1427_run0 0 0 8 10 (-11066392646451) false).map Grid.toRows)
private def box17503_10_gram1427_left : Option (Grid 11) := box17503_10_gram1427_leftRows.map Grid.ofRows
private theorem box17503_10_gram1427_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1427_run0 0 0 8 10 (-11066392646451) false = box17503_10_gram1427_left := by decide +kernel

private def box17503_10_gram1427_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1427_run0 0 0 8 10 (-11066392646451) true).map Grid.toRows)
private def box17503_10_gram1427_right : Option (Grid 11) := box17503_10_gram1427_rightRows.map Grid.ofRows
private theorem box17503_10_gram1427_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1427_run0 0 0 8 10 (-11066392646451) true = box17503_10_gram1427_right := by decide +kernel

private def box17503_10_gram1428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1427_left.bind (run row17503Orientation.signs 3 0x817387a171a8))).map Grid.toRows)
private def box17503_10_gram1428_run0 : Option (Grid 11) := box17503_10_gram1428_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1428_run0_eq : (box17503_10_gram1427_left.bind (run row17503Orientation.signs 3 0x817387a171a8)) = box17503_10_gram1428_run0 := by decide +kernel

private theorem box17503_10_gram1428_run : box17503_10_gram1427_left.bind (run row17503Orientation.signs 3 0x817387a171a8) = box17503_10_gram1428_run0 :=
  box17503_10_gram1428_run0_eq

def box17503_10_gram1428 : Tree 11 := .close 3 0x817387a171a8
private theorem box17503_10_gram1428_checked : box17503_10_gram1428.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1427_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1428_run (by decide +kernel)

private def box17503_10_gram1429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1427_right.bind (run row17503Orientation.signs 2 0x817387a1))).map Grid.toRows)
private def box17503_10_gram1429_run0 : Option (Grid 11) := box17503_10_gram1429_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1429_run0_eq : (box17503_10_gram1427_right.bind (run row17503Orientation.signs 2 0x817387a1)) = box17503_10_gram1429_run0 := by decide +kernel

private theorem box17503_10_gram1429_run : box17503_10_gram1427_right.bind (run row17503Orientation.signs 2 0x817387a1) = box17503_10_gram1429_run0 :=
  box17503_10_gram1429_run0_eq

def box17503_10_gram1429 : Tree 11 := .close 2 0x817387a1
private theorem box17503_10_gram1429_checked : box17503_10_gram1429.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1427_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1429_run (by decide +kernel)

def box17503_10_gram1427 : Tree 11 := .split 6 0x71a887a3a380a381a0818031 8 10 (-11066392646451) box17503_10_gram1428 box17503_10_gram1429
private theorem box17503_10_gram1427_checked : box17503_10_gram1427.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1425_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1427_run box17503_10_gram1427_left_eq box17503_10_gram1427_right_eq box17503_10_gram1428_checked box17503_10_gram1429_checked

def box17503_10_gram1425 : Tree 11 := .split 0 0x0 1 8 (126034387028458) box17503_10_gram1426 box17503_10_gram1427
private theorem box17503_10_gram1425_checked : box17503_10_gram1425.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1424_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1425_run box17503_10_gram1425_left_eq box17503_10_gram1425_right_eq box17503_10_gram1426_checked box17503_10_gram1427_checked

private def box17503_10_gram1430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1424_right.bind (run row17503Orientation.signs 2 0x91a4a041))).map Grid.toRows)
private def box17503_10_gram1430_run0 : Option (Grid 11) := box17503_10_gram1430_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1430_run0_eq : (box17503_10_gram1424_right.bind (run row17503Orientation.signs 2 0x91a4a041)) = box17503_10_gram1430_run0 := by decide +kernel

private theorem box17503_10_gram1430_run : box17503_10_gram1424_right.bind (run row17503Orientation.signs 2 0x91a4a041) = box17503_10_gram1430_run0 :=
  box17503_10_gram1430_run0_eq

private def box17503_10_gram1430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1430_run0 0 0 1 8 (126034387028458) false).map Grid.toRows)
private def box17503_10_gram1430_left : Option (Grid 11) := box17503_10_gram1430_leftRows.map Grid.ofRows
private theorem box17503_10_gram1430_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1430_run0 0 0 1 8 (126034387028458) false = box17503_10_gram1430_left := by decide +kernel

private def box17503_10_gram1430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1430_run0 0 0 1 8 (126034387028458) true).map Grid.toRows)
private def box17503_10_gram1430_right : Option (Grid 11) := box17503_10_gram1430_rightRows.map Grid.ofRows
private theorem box17503_10_gram1430_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1430_run0 0 0 1 8 (126034387028458) true = box17503_10_gram1430_right := by decide +kernel

private def box17503_10_gram1431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1430_left.bind (run row17503Orientation.signs 8 0x93212130321021933210938121a091a4a981a081))).map Grid.toRows)
private def box17503_10_gram1431_run0 : Option (Grid 11) := box17503_10_gram1431_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1431_run0_eq : (box17503_10_gram1430_left.bind (run row17503Orientation.signs 8 0x93212130321021933210938121a091a4a981a081)) = box17503_10_gram1431_run0 := by decide +kernel

private def box17503_10_gram1431_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1431_run0.bind (run row17503Orientation.signs 2 0x93212130))).map Grid.toRows)
private def box17503_10_gram1431_run8 : Option (Grid 11) := box17503_10_gram1431_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1431_run8_eq : (box17503_10_gram1431_run0.bind (run row17503Orientation.signs 2 0x93212130)) = box17503_10_gram1431_run8 := by decide +kernel

private theorem box17503_10_gram1431_run : box17503_10_gram1430_left.bind (run row17503Orientation.signs 10 0x93212130321021933210938121a091a4a981a081) = box17503_10_gram1431_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x93212130321021933210938121a091a4a981a081 box17503_10_gram1431_run0_eq (box17503_10_gram1431_run8_eq)

def box17503_10_gram1431 : Tree 11 := .close 10 0x93212130321021933210938121a091a4a981a081
private theorem box17503_10_gram1431_checked : box17503_10_gram1431.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1430_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1431_run (by decide +kernel)

private def box17503_10_gram1432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1430_right.bind (run row17503Orientation.signs 8 0x4031438184a04031438184a04031438184a04031438184a040314381a0818031))).map Grid.toRows)
private def box17503_10_gram1432_run0 : Option (Grid 11) := box17503_10_gram1432_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1432_run0_eq : (box17503_10_gram1430_right.bind (run row17503Orientation.signs 8 0x4031438184a04031438184a04031438184a04031438184a040314381a0818031)) = box17503_10_gram1432_run0 := by decide +kernel

private def box17503_10_gram1432_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1432_run0.bind (run row17503Orientation.signs 8 0x4031438184a04031438184a040314381))).map Grid.toRows)
private def box17503_10_gram1432_run8 : Option (Grid 11) := box17503_10_gram1432_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1432_run8_eq : (box17503_10_gram1432_run0.bind (run row17503Orientation.signs 8 0x4031438184a04031438184a040314381)) = box17503_10_gram1432_run8 := by decide +kernel

private theorem box17503_10_gram1432_run : box17503_10_gram1430_right.bind (run row17503Orientation.signs 16 0x4031438184a04031438184a04031438184a04031438184a040314381a0818031) = box17503_10_gram1432_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x4031438184a04031438184a04031438184a04031438184a040314381a0818031 box17503_10_gram1432_run0_eq (box17503_10_gram1432_run8_eq)

private def box17503_10_gram1432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1432_run8 0 0 8 10 (-11066392646451) false).map Grid.toRows)
private def box17503_10_gram1432_left : Option (Grid 11) := box17503_10_gram1432_leftRows.map Grid.ofRows
private theorem box17503_10_gram1432_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1432_run8 0 0 8 10 (-11066392646451) false = box17503_10_gram1432_left := by decide +kernel

private def box17503_10_gram1432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1432_run8 0 0 8 10 (-11066392646451) true).map Grid.toRows)
private def box17503_10_gram1432_right : Option (Grid 11) := box17503_10_gram1432_rightRows.map Grid.ofRows
private theorem box17503_10_gram1432_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1432_run8 0 0 8 10 (-11066392646451) true = box17503_10_gram1432_right := by decide +kernel

private def box17503_10_gram1433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1432_left.bind (run row17503Orientation.signs 4 0x518353a8a285a381))).map Grid.toRows)
private def box17503_10_gram1433_run0 : Option (Grid 11) := box17503_10_gram1433_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1433_run0_eq : (box17503_10_gram1432_left.bind (run row17503Orientation.signs 4 0x518353a8a285a381)) = box17503_10_gram1433_run0 := by decide +kernel

private theorem box17503_10_gram1433_run : box17503_10_gram1432_left.bind (run row17503Orientation.signs 4 0x518353a8a285a381) = box17503_10_gram1433_run0 :=
  box17503_10_gram1433_run0_eq

private def box17503_10_gram1433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1433_run0 0 0 1 10 (136319630653016) false).map Grid.toRows)
private def box17503_10_gram1433_left : Option (Grid 11) := box17503_10_gram1433_leftRows.map Grid.ofRows
private theorem box17503_10_gram1433_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1433_run0 0 0 1 10 (136319630653016) false = box17503_10_gram1433_left := by decide +kernel

private def box17503_10_gram1433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1433_run0 0 0 1 10 (136319630653016) true).map Grid.toRows)
private def box17503_10_gram1433_right : Option (Grid 11) := box17503_10_gram1433_rightRows.map Grid.ofRows
private theorem box17503_10_gram1433_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1433_run0 0 0 1 10 (136319630653016) true = box17503_10_gram1433_right := by decide +kernel

private def box17503_10_gram1434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1433_left.bind (run row17503Orientation.signs 8 0x9276728597818731923182a032a02130321075a8a0879184718387a19381a25184a021a051a8918487a340a1a381a081))).map Grid.toRows)
private def box17503_10_gram1434_run0 : Option (Grid 11) := box17503_10_gram1434_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1434_run0_eq : (box17503_10_gram1433_left.bind (run row17503Orientation.signs 8 0x9276728597818731923182a032a02130321075a8a0879184718387a19381a25184a021a051a8918487a340a1a381a081)) = box17503_10_gram1434_run0 := by decide +kernel

private def box17503_10_gram1434_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1434_run0.bind (run row17503Orientation.signs 8 0x9276728597818731923182a032a02130321075a8a0879184718387a19381a251))).map Grid.toRows)
private def box17503_10_gram1434_run8 : Option (Grid 11) := box17503_10_gram1434_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1434_run8_eq : (box17503_10_gram1434_run0.bind (run row17503Orientation.signs 8 0x9276728597818731923182a032a02130321075a8a0879184718387a19381a251)) = box17503_10_gram1434_run8 := by decide +kernel

private def box17503_10_gram1434_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1434_run8.bind (run row17503Orientation.signs 8 0x9276728597818731923182a032a02130))).map Grid.toRows)
private def box17503_10_gram1434_run16 : Option (Grid 11) := box17503_10_gram1434_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1434_run16_eq : (box17503_10_gram1434_run8.bind (run row17503Orientation.signs 8 0x9276728597818731923182a032a02130)) = box17503_10_gram1434_run16 := by decide +kernel

private theorem box17503_10_gram1434_run : box17503_10_gram1433_left.bind (run row17503Orientation.signs 24 0x9276728597818731923182a032a02130321075a8a0879184718387a19381a25184a021a051a8918487a340a1a381a081) = box17503_10_gram1434_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x9276728597818731923182a032a02130321075a8a0879184718387a19381a25184a021a051a8918487a340a1a381a081 box17503_10_gram1434_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x9276728597818731923182a032a02130321075a8a0879184718387a19381a251 box17503_10_gram1434_run8_eq (box17503_10_gram1434_run16_eq))

def box17503_10_gram1434 : Tree 11 := .close 24 0x9276728597818731923182a032a02130321075a8a0879184718387a19381a25184a021a051a8918487a340a1a381a081
private theorem box17503_10_gram1434_checked : box17503_10_gram1434.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1433_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1434_run (by decide +kernel)

private def box17503_10_gram1435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1433_right.bind (run row17503Orientation.signs 8 0x843084104310409890626032923184a032402130431042989381403182a042a0324043104298a285918443819231403184a082a042a032a04310a285403182a0431032a8a285938182a04381a25184a051a851a4918440a1a381a041))).map Grid.toRows)
private def box17503_10_gram1435_run0 : Option (Grid 11) := box17503_10_gram1435_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1435_run0_eq : (box17503_10_gram1433_right.bind (run row17503Orientation.signs 8 0x843084104310409890626032923184a032402130431042989381403182a042a0324043104298a285918443819231403184a082a042a032a04310a285403182a0431032a8a285938182a04381a25184a051a851a4918440a1a381a041)) = box17503_10_gram1435_run0 := by decide +kernel

private def box17503_10_gram1435_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1435_run0.bind (run row17503Orientation.signs 8 0x843084104310409890626032923184a032402130431042989381403182a042a0324043104298a285918443819231403184a082a042a032a04310a285403182a0431032a8a285938182a04381))).map Grid.toRows)
private def box17503_10_gram1435_run8 : Option (Grid 11) := box17503_10_gram1435_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1435_run8_eq : (box17503_10_gram1435_run0.bind (run row17503Orientation.signs 8 0x843084104310409890626032923184a032402130431042989381403182a042a0324043104298a285918443819231403184a082a042a032a04310a285403182a0431032a8a285938182a04381)) = box17503_10_gram1435_run8 := by decide +kernel

private def box17503_10_gram1435_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1435_run8.bind (run row17503Orientation.signs 8 0x843084104310409890626032923184a032402130431042989381403182a042a0324043104298a285918443819231403184a082a042a032a04310a285))).map Grid.toRows)
private def box17503_10_gram1435_run16 : Option (Grid 11) := box17503_10_gram1435_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1435_run16_eq : (box17503_10_gram1435_run8.bind (run row17503Orientation.signs 8 0x843084104310409890626032923184a032402130431042989381403182a042a0324043104298a285918443819231403184a082a042a032a04310a285)) = box17503_10_gram1435_run16 := by decide +kernel

private def box17503_10_gram1435_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1435_run16.bind (run row17503Orientation.signs 8 0x843084104310409890626032923184a032402130431042989381403182a042a0324043104298a28591844381))).map Grid.toRows)
private def box17503_10_gram1435_run24 : Option (Grid 11) := box17503_10_gram1435_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1435_run24_eq : (box17503_10_gram1435_run16.bind (run row17503Orientation.signs 8 0x843084104310409890626032923184a032402130431042989381403182a042a0324043104298a28591844381)) = box17503_10_gram1435_run24 := by decide +kernel

private def box17503_10_gram1435_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1435_run24.bind (run row17503Orientation.signs 8 0x843084104310409890626032923184a0324021304310429893814031))).map Grid.toRows)
private def box17503_10_gram1435_run32 : Option (Grid 11) := box17503_10_gram1435_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1435_run32_eq : (box17503_10_gram1435_run24.bind (run row17503Orientation.signs 8 0x843084104310409890626032923184a0324021304310429893814031)) = box17503_10_gram1435_run32 := by decide +kernel

private def box17503_10_gram1435_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1435_run32.bind (run row17503Orientation.signs 6 0x843084104310409890626032))).map Grid.toRows)
private def box17503_10_gram1435_run40 : Option (Grid 11) := box17503_10_gram1435_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1435_run40_eq : (box17503_10_gram1435_run32.bind (run row17503Orientation.signs 6 0x843084104310409890626032)) = box17503_10_gram1435_run40 := by decide +kernel

private theorem box17503_10_gram1435_run : box17503_10_gram1433_right.bind (run row17503Orientation.signs 46 0x843084104310409890626032923184a032402130431042989381403182a042a0324043104298a285918443819231403184a082a042a032a04310a285403182a0431032a8a285938182a04381a25184a051a851a4918440a1a381a041) = box17503_10_gram1435_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x843084104310409890626032923184a032402130431042989381403182a042a0324043104298a285918443819231403184a082a042a032a04310a285403182a0431032a8a285938182a04381a25184a051a851a4918440a1a381a041 box17503_10_gram1435_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x843084104310409890626032923184a032402130431042989381403182a042a0324043104298a285918443819231403184a082a042a032a04310a285403182a0431032a8a285938182a04381 box17503_10_gram1435_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x843084104310409890626032923184a032402130431042989381403182a042a0324043104298a285918443819231403184a082a042a032a04310a285 box17503_10_gram1435_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x843084104310409890626032923184a032402130431042989381403182a042a0324043104298a28591844381 box17503_10_gram1435_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x843084104310409890626032923184a0324021304310429893814031 box17503_10_gram1435_run32_eq (box17503_10_gram1435_run40_eq)))))

def box17503_10_gram1435 : Tree 11 := .close 46 0x843084104310409890626032923184a032402130431042989381403182a042a0324043104298a285918443819231403184a082a042a032a04310a285403182a0431032a8a285938182a04381a25184a051a851a4918440a1a381a041
private theorem box17503_10_gram1435_checked : box17503_10_gram1435.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1433_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1435_run (by decide +kernel)

def box17503_10_gram1433 : Tree 11 := .split 4 0x518353a8a285a381 1 10 (136319630653016) box17503_10_gram1434 box17503_10_gram1435
private theorem box17503_10_gram1433_checked : box17503_10_gram1433.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1432_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1433_run box17503_10_gram1433_left_eq box17503_10_gram1433_right_eq box17503_10_gram1434_checked box17503_10_gram1435_checked

private def box17503_10_gram1436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1432_right.bind (run row17503Orientation.signs 8 0x809490629231321060a8869484a0645054a86571403184a06120431043819031403184a0213043103210518393814381403184a021a075a853a851a850a8a285918487a3a3814381a08184a0))).map Grid.toRows)
private def box17503_10_gram1436_run0 : Option (Grid 11) := box17503_10_gram1436_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1436_run0_eq : (box17503_10_gram1432_right.bind (run row17503Orientation.signs 8 0x809490629231321060a8869484a0645054a86571403184a06120431043819031403184a0213043103210518393814381403184a021a075a853a851a850a8a285918487a3a3814381a08184a0)) = box17503_10_gram1436_run0 := by decide +kernel

private def box17503_10_gram1436_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1436_run0.bind (run row17503Orientation.signs 8 0x809490629231321060a8869484a0645054a86571403184a06120431043819031403184a0213043103210518393814381403184a021a075a853a851a8))).map Grid.toRows)
private def box17503_10_gram1436_run8 : Option (Grid 11) := box17503_10_gram1436_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1436_run8_eq : (box17503_10_gram1436_run0.bind (run row17503Orientation.signs 8 0x809490629231321060a8869484a0645054a86571403184a06120431043819031403184a0213043103210518393814381403184a021a075a853a851a8)) = box17503_10_gram1436_run8 := by decide +kernel

private def box17503_10_gram1436_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1436_run8.bind (run row17503Orientation.signs 8 0x809490629231321060a8869484a0645054a86571403184a06120431043819031403184a02130431032105183))).map Grid.toRows)
private def box17503_10_gram1436_run16 : Option (Grid 11) := box17503_10_gram1436_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1436_run16_eq : (box17503_10_gram1436_run8.bind (run row17503Orientation.signs 8 0x809490629231321060a8869484a0645054a86571403184a06120431043819031403184a02130431032105183)) = box17503_10_gram1436_run16 := by decide +kernel

private def box17503_10_gram1436_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1436_run16.bind (run row17503Orientation.signs 8 0x809490629231321060a8869484a0645054a86571403184a061204310))).map Grid.toRows)
private def box17503_10_gram1436_run24 : Option (Grid 11) := box17503_10_gram1436_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1436_run24_eq : (box17503_10_gram1436_run16.bind (run row17503Orientation.signs 8 0x809490629231321060a8869484a0645054a86571403184a061204310)) = box17503_10_gram1436_run24 := by decide +kernel

private def box17503_10_gram1436_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1436_run24.bind (run row17503Orientation.signs 6 0x809490629231321060a88694))).map Grid.toRows)
private def box17503_10_gram1436_run32 : Option (Grid 11) := box17503_10_gram1436_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1436_run32_eq : (box17503_10_gram1436_run24.bind (run row17503Orientation.signs 6 0x809490629231321060a88694)) = box17503_10_gram1436_run32 := by decide +kernel

private theorem box17503_10_gram1436_run : box17503_10_gram1432_right.bind (run row17503Orientation.signs 38 0x809490629231321060a8869484a0645054a86571403184a06120431043819031403184a0213043103210518393814381403184a021a075a853a851a850a8a285918487a3a3814381a08184a0) = box17503_10_gram1436_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x809490629231321060a8869484a0645054a86571403184a06120431043819031403184a0213043103210518393814381403184a021a075a853a851a850a8a285918487a3a3814381a08184a0 box17503_10_gram1436_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x809490629231321060a8869484a0645054a86571403184a06120431043819031403184a0213043103210518393814381403184a021a075a853a851a8 box17503_10_gram1436_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x809490629231321060a8869484a0645054a86571403184a06120431043819031403184a02130431032105183 box17503_10_gram1436_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x809490629231321060a8869484a0645054a86571403184a061204310 box17503_10_gram1436_run24_eq (box17503_10_gram1436_run32_eq))))

def box17503_10_gram1436 : Tree 11 := .close 38 0x809490629231321060a8869484a0645054a86571403184a06120431043819031403184a0213043103210518393814381403184a021a075a853a851a850a8a285918487a3a3814381a08184a0
private theorem box17503_10_gram1436_checked : box17503_10_gram1436.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1432_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1436_run (by decide +kernel)

def box17503_10_gram1432 : Tree 11 := .split 16 0x4031438184a04031438184a04031438184a04031438184a040314381a0818031 8 10 (-11066392646451) box17503_10_gram1433 box17503_10_gram1436
private theorem box17503_10_gram1432_checked : box17503_10_gram1432.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1430_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1432_run box17503_10_gram1432_left_eq box17503_10_gram1432_right_eq box17503_10_gram1433_checked box17503_10_gram1436_checked

def box17503_10_gram1430 : Tree 11 := .split 2 0x91a4a041 1 8 (126034387028458) box17503_10_gram1431 box17503_10_gram1432
private theorem box17503_10_gram1430_checked : box17503_10_gram1430.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1424_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1430_run box17503_10_gram1430_left_eq box17503_10_gram1430_right_eq box17503_10_gram1431_checked box17503_10_gram1432_checked

def box17503_10_gram1424 : Tree 11 := .split 1 0xa083 1 10 (123794306852360) box17503_10_gram1425 box17503_10_gram1430
private theorem box17503_10_gram1424_checked : box17503_10_gram1424.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1408_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1424_run box17503_10_gram1424_left_eq box17503_10_gram1424_right_eq box17503_10_gram1425_checked box17503_10_gram1430_checked

def box17503_10_gram1408 : Tree 11 := .split 0 0x0 8 10 (-23591716447108) box17503_10_gram1409 box17503_10_gram1424
theorem box17503_10_gram1408_checked : box17503_10_gram1408.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1407_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1408_run box17503_10_gram1408_left_eq box17503_10_gram1408_right_eq box17503_10_gram1409_checked box17503_10_gram1424_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
