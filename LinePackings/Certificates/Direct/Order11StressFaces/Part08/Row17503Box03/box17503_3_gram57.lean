module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.Bounds

/-! # Gram checks for row 17503 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_3_gram57_run : box17503_3_gram25_right.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram25_right :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram25_right

private def box17503_3_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram25_right 0 0 1 8 (146150007504197) false).map Grid.toRows)
private def box17503_3_gram57_left : Option (Grid 11) := box17503_3_gram57_leftRows.map Grid.ofRows
private theorem box17503_3_gram57_left_eq : splitChild? row17503Orientation.signs box17503_3_gram25_right 0 0 1 8 (146150007504197) false = box17503_3_gram57_left := by decide +kernel

private def box17503_3_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram25_right 0 0 1 8 (146150007504197) true).map Grid.toRows)
private def box17503_3_gram57_right : Option (Grid 11) := box17503_3_gram57_rightRows.map Grid.ofRows
private theorem box17503_3_gram57_right_eq : splitChild? row17503Orientation.signs box17503_3_gram25_right 0 0 1 8 (146150007504197) true = box17503_3_gram57_right := by decide +kernel

private theorem box17503_3_gram58_run : box17503_3_gram57_left.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram57_left :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram57_left

private def box17503_3_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram57_left 0 0 1 10 (15844170408247) false).map Grid.toRows)
private def box17503_3_gram58_left : Option (Grid 11) := box17503_3_gram58_leftRows.map Grid.ofRows
private theorem box17503_3_gram58_left_eq : splitChild? row17503Orientation.signs box17503_3_gram57_left 0 0 1 10 (15844170408247) false = box17503_3_gram58_left := by decide +kernel

private def box17503_3_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram57_left 0 0 1 10 (15844170408247) true).map Grid.toRows)
private def box17503_3_gram58_right : Option (Grid 11) := box17503_3_gram58_rightRows.map Grid.ofRows
private theorem box17503_3_gram58_right_eq : splitChild? row17503Orientation.signs box17503_3_gram57_left 0 0 1 10 (15844170408247) true = box17503_3_gram58_right := by decide +kernel

private def box17503_3_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram58_left.bind (run row17503Orientation.signs 7 0xa871873171a881a787a3a381a371))).map Grid.toRows)
private def box17503_3_gram59_run0 : Option (Grid 11) := box17503_3_gram59_run0Rows.map Grid.ofRows
private theorem box17503_3_gram59_run0_eq : (box17503_3_gram58_left.bind (run row17503Orientation.signs 7 0xa871873171a881a787a3a381a371)) = box17503_3_gram59_run0 := by decide +kernel

private theorem box17503_3_gram59_run : box17503_3_gram58_left.bind (run row17503Orientation.signs 7 0xa871873171a881a787a3a381a371) = box17503_3_gram59_run0 :=
  box17503_3_gram59_run0_eq

def box17503_3_gram59 : Tree 11 := .close 7 0xa871873171a881a787a3a381a371
private theorem box17503_3_gram59_checked : box17503_3_gram59.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram58_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram59_run (by decide +kernel)

private def box17503_3_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram58_right.bind (run row17503Orientation.signs 8 0x2087729682a5728575a182a19781a871a25187318031703151a851879183718351837083817387a175a887a3a381a371))).map Grid.toRows)
private def box17503_3_gram60_run0 : Option (Grid 11) := box17503_3_gram60_run0Rows.map Grid.ofRows
private theorem box17503_3_gram60_run0_eq : (box17503_3_gram58_right.bind (run row17503Orientation.signs 8 0x2087729682a5728575a182a19781a871a25187318031703151a851879183718351837083817387a175a887a3a381a371)) = box17503_3_gram60_run0 := by decide +kernel

private def box17503_3_gram60_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram60_run0.bind (run row17503Orientation.signs 8 0x2087729682a5728575a182a19781a871a25187318031703151a8518791837183))).map Grid.toRows)
private def box17503_3_gram60_run8 : Option (Grid 11) := box17503_3_gram60_run8Rows.map Grid.ofRows
private theorem box17503_3_gram60_run8_eq : (box17503_3_gram60_run0.bind (run row17503Orientation.signs 8 0x2087729682a5728575a182a19781a871a25187318031703151a8518791837183)) = box17503_3_gram60_run8 := by decide +kernel

private def box17503_3_gram60_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram60_run8.bind (run row17503Orientation.signs 8 0x2087729682a5728575a182a19781a871))).map Grid.toRows)
private def box17503_3_gram60_run16 : Option (Grid 11) := box17503_3_gram60_run16Rows.map Grid.ofRows
private theorem box17503_3_gram60_run16_eq : (box17503_3_gram60_run8.bind (run row17503Orientation.signs 8 0x2087729682a5728575a182a19781a871)) = box17503_3_gram60_run16 := by decide +kernel

private theorem box17503_3_gram60_run : box17503_3_gram58_right.bind (run row17503Orientation.signs 24 0x2087729682a5728575a182a19781a871a25187318031703151a851879183718351837083817387a175a887a3a381a371) = box17503_3_gram60_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x2087729682a5728575a182a19781a871a25187318031703151a851879183718351837083817387a175a887a3a381a371 box17503_3_gram60_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x2087729682a5728575a182a19781a871a25187318031703151a8518791837183 box17503_3_gram60_run8_eq (box17503_3_gram60_run16_eq))

def box17503_3_gram60 : Tree 11 := .close 24 0x2087729682a5728575a182a19781a871a25187318031703151a851879183718351837083817387a175a887a3a381a371
private theorem box17503_3_gram60_checked : box17503_3_gram60.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram58_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram60_run (by decide +kernel)

def box17503_3_gram58 : Tree 11 := .split 0 0x0 1 10 (15844170408247) box17503_3_gram59 box17503_3_gram60
private theorem box17503_3_gram58_checked : box17503_3_gram58.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram57_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram58_run box17503_3_gram58_left_eq box17503_3_gram58_right_eq box17503_3_gram59_checked box17503_3_gram60_checked

private def box17503_3_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram57_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_3_gram61_run0 : Option (Grid 11) := box17503_3_gram61_run0Rows.map Grid.ofRows
private theorem box17503_3_gram61_run0_eq : (box17503_3_gram57_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_3_gram61_run0 := by decide +kernel

private theorem box17503_3_gram61_run : box17503_3_gram57_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_3_gram61_run0 :=
  box17503_3_gram61_run0_eq

private def box17503_3_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram61_run0 0 0 1 10 (15844170408247) false).map Grid.toRows)
private def box17503_3_gram61_left : Option (Grid 11) := box17503_3_gram61_leftRows.map Grid.ofRows
private theorem box17503_3_gram61_left_eq : splitChild? row17503Orientation.signs box17503_3_gram61_run0 0 0 1 10 (15844170408247) false = box17503_3_gram61_left := by decide +kernel

private def box17503_3_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram61_run0 0 0 1 10 (15844170408247) true).map Grid.toRows)
private def box17503_3_gram61_right : Option (Grid 11) := box17503_3_gram61_rightRows.map Grid.ofRows
private theorem box17503_3_gram61_right_eq : splitChild? row17503Orientation.signs box17503_3_gram61_run0 0 0 1 10 (15844170408247) true = box17503_3_gram61_right := by decide +kernel

private def box17503_3_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram61_left.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_3_gram62_run0 : Option (Grid 11) := box17503_3_gram62_run0Rows.map Grid.ofRows
private theorem box17503_3_gram62_run0_eq : (box17503_3_gram61_left.bind (run row17503Orientation.signs 1 0xa371)) = box17503_3_gram62_run0 := by decide +kernel

private theorem box17503_3_gram62_run : box17503_3_gram61_left.bind (run row17503Orientation.signs 1 0xa371) = box17503_3_gram62_run0 :=
  box17503_3_gram62_run0_eq

private def box17503_3_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram62_run0 0 0 8 10 (-118754469714583) false).map Grid.toRows)
private def box17503_3_gram62_left : Option (Grid 11) := box17503_3_gram62_leftRows.map Grid.ofRows
private theorem box17503_3_gram62_left_eq : splitChild? row17503Orientation.signs box17503_3_gram62_run0 0 0 8 10 (-118754469714583) false = box17503_3_gram62_left := by decide +kernel

private def box17503_3_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram62_run0 0 0 8 10 (-118754469714583) true).map Grid.toRows)
private def box17503_3_gram62_right : Option (Grid 11) := box17503_3_gram62_rightRows.map Grid.ofRows
private theorem box17503_3_gram62_right_eq : splitChild? row17503Orientation.signs box17503_3_gram62_run0 0 0 8 10 (-118754469714583) true = box17503_3_gram62_right := by decide +kernel

private def box17503_3_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram62_left.bind (run row17503Orientation.signs 8 0xa041403172a1438175a853a882a5a28587a3a381))).map Grid.toRows)
private def box17503_3_gram63_run0 : Option (Grid 11) := box17503_3_gram63_run0Rows.map Grid.ofRows
private theorem box17503_3_gram63_run0_eq : (box17503_3_gram62_left.bind (run row17503Orientation.signs 8 0xa041403172a1438175a853a882a5a28587a3a381)) = box17503_3_gram63_run0 := by decide +kernel

private def box17503_3_gram63_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram63_run0.bind (run row17503Orientation.signs 2 0xa0414031))).map Grid.toRows)
private def box17503_3_gram63_run8 : Option (Grid 11) := box17503_3_gram63_run8Rows.map Grid.ofRows
private theorem box17503_3_gram63_run8_eq : (box17503_3_gram63_run0.bind (run row17503Orientation.signs 2 0xa0414031)) = box17503_3_gram63_run8 := by decide +kernel

private theorem box17503_3_gram63_run : box17503_3_gram62_left.bind (run row17503Orientation.signs 10 0xa041403172a1438175a853a882a5a28587a3a381) = box17503_3_gram63_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa041403172a1438175a853a882a5a28587a3a381 box17503_3_gram63_run0_eq (box17503_3_gram63_run8_eq)

private def box17503_3_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram63_run8 0 0 1 8 (171043600849265) false).map Grid.toRows)
private def box17503_3_gram63_left : Option (Grid 11) := box17503_3_gram63_leftRows.map Grid.ofRows
private theorem box17503_3_gram63_left_eq : splitChild? row17503Orientation.signs box17503_3_gram63_run8 0 0 1 8 (171043600849265) false = box17503_3_gram63_left := by decide +kernel

private def box17503_3_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram63_run8 0 0 1 8 (171043600849265) true).map Grid.toRows)
private def box17503_3_gram63_right : Option (Grid 11) := box17503_3_gram63_rightRows.map Grid.ofRows
private theorem box17503_3_gram63_right_eq : splitChild? row17503Orientation.signs box17503_3_gram63_run8 0 0 1 8 (171043600849265) true = box17503_3_gram63_right := by decide +kernel

private def box17503_3_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram63_left.bind (run row17503Orientation.signs 8 0xa152a27121a0a280827072a85187a087a2857583708387a182a1a0818031))).map Grid.toRows)
private def box17503_3_gram64_run0 : Option (Grid 11) := box17503_3_gram64_run0Rows.map Grid.ofRows
private theorem box17503_3_gram64_run0_eq : (box17503_3_gram63_left.bind (run row17503Orientation.signs 8 0xa152a27121a0a280827072a85187a087a2857583708387a182a1a0818031)) = box17503_3_gram64_run0 := by decide +kernel

private def box17503_3_gram64_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram64_run0.bind (run row17503Orientation.signs 7 0xa152a27121a0a280827072a85187))).map Grid.toRows)
private def box17503_3_gram64_run8 : Option (Grid 11) := box17503_3_gram64_run8Rows.map Grid.ofRows
private theorem box17503_3_gram64_run8_eq : (box17503_3_gram64_run0.bind (run row17503Orientation.signs 7 0xa152a27121a0a280827072a85187)) = box17503_3_gram64_run8 := by decide +kernel

private theorem box17503_3_gram64_run : box17503_3_gram63_left.bind (run row17503Orientation.signs 15 0xa152a27121a0a280827072a85187a087a2857583708387a182a1a0818031) = box17503_3_gram64_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa152a27121a0a280827072a85187a087a2857583708387a182a1a0818031 box17503_3_gram64_run0_eq (box17503_3_gram64_run8_eq)

def box17503_3_gram64 : Tree 11 := .close 15 0xa152a27121a0a280827072a85187a087a2857583708387a182a1a0818031
private theorem box17503_3_gram64_checked : box17503_3_gram64.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram63_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram64_run (by decide +kernel)

private def box17503_3_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram63_right.bind (run row17503Orientation.signs 8 0x92a1a25121a0a98051879276a285a073904375a172a140a19781a251a0419041403182705187a087708387a175a14381512051a850a8918487a384a1a381a08184318031))).map Grid.toRows)
private def box17503_3_gram65_run0 : Option (Grid 11) := box17503_3_gram65_run0Rows.map Grid.ofRows
private theorem box17503_3_gram65_run0_eq : (box17503_3_gram63_right.bind (run row17503Orientation.signs 8 0x92a1a25121a0a98051879276a285a073904375a172a140a19781a251a0419041403182705187a087708387a175a14381512051a850a8918487a384a1a381a08184318031)) = box17503_3_gram65_run0 := by decide +kernel

private def box17503_3_gram65_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram65_run0.bind (run row17503Orientation.signs 8 0x92a1a25121a0a98051879276a285a073904375a172a140a19781a251a0419041403182705187a087708387a175a14381512051a8))).map Grid.toRows)
private def box17503_3_gram65_run8 : Option (Grid 11) := box17503_3_gram65_run8Rows.map Grid.ofRows
private theorem box17503_3_gram65_run8_eq : (box17503_3_gram65_run0.bind (run row17503Orientation.signs 8 0x92a1a25121a0a98051879276a285a073904375a172a140a19781a251a0419041403182705187a087708387a175a14381512051a8)) = box17503_3_gram65_run8 := by decide +kernel

private def box17503_3_gram65_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram65_run8.bind (run row17503Orientation.signs 8 0x92a1a25121a0a98051879276a285a073904375a172a140a19781a251a041904140318270))).map Grid.toRows)
private def box17503_3_gram65_run16 : Option (Grid 11) := box17503_3_gram65_run16Rows.map Grid.ofRows
private theorem box17503_3_gram65_run16_eq : (box17503_3_gram65_run8.bind (run row17503Orientation.signs 8 0x92a1a25121a0a98051879276a285a073904375a172a140a19781a251a041904140318270)) = box17503_3_gram65_run16 := by decide +kernel

private def box17503_3_gram65_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram65_run16.bind (run row17503Orientation.signs 8 0x92a1a25121a0a98051879276a285a073904375a1))).map Grid.toRows)
private def box17503_3_gram65_run24 : Option (Grid 11) := box17503_3_gram65_run24Rows.map Grid.ofRows
private theorem box17503_3_gram65_run24_eq : (box17503_3_gram65_run16.bind (run row17503Orientation.signs 8 0x92a1a25121a0a98051879276a285a073904375a1)) = box17503_3_gram65_run24 := by decide +kernel

private def box17503_3_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram65_run24.bind (run row17503Orientation.signs 2 0x92a1a251))).map Grid.toRows)
private def box17503_3_gram65_run32 : Option (Grid 11) := box17503_3_gram65_run32Rows.map Grid.ofRows
private theorem box17503_3_gram65_run32_eq : (box17503_3_gram65_run24.bind (run row17503Orientation.signs 2 0x92a1a251)) = box17503_3_gram65_run32 := by decide +kernel

private theorem box17503_3_gram65_run : box17503_3_gram63_right.bind (run row17503Orientation.signs 34 0x92a1a25121a0a98051879276a285a073904375a172a140a19781a251a0419041403182705187a087708387a175a14381512051a850a8918487a384a1a381a08184318031) = box17503_3_gram65_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x92a1a25121a0a98051879276a285a073904375a172a140a19781a251a0419041403182705187a087708387a175a14381512051a850a8918487a384a1a381a08184318031 box17503_3_gram65_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x92a1a25121a0a98051879276a285a073904375a172a140a19781a251a0419041403182705187a087708387a175a14381512051a8 box17503_3_gram65_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x92a1a25121a0a98051879276a285a073904375a172a140a19781a251a041904140318270 box17503_3_gram65_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x92a1a25121a0a98051879276a285a073904375a1 box17503_3_gram65_run24_eq (box17503_3_gram65_run32_eq))))

def box17503_3_gram65 : Tree 11 := .close 34 0x92a1a25121a0a98051879276a285a073904375a172a140a19781a251a0419041403182705187a087708387a175a14381512051a850a8918487a384a1a381a08184318031
private theorem box17503_3_gram65_checked : box17503_3_gram65.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram63_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram65_run (by decide +kernel)

def box17503_3_gram63 : Tree 11 := .split 10 0xa041403172a1438175a853a882a5a28587a3a381 1 8 (171043600849265) box17503_3_gram64 box17503_3_gram65
private theorem box17503_3_gram63_checked : box17503_3_gram63.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram62_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram63_run box17503_3_gram63_left_eq box17503_3_gram63_right_eq box17503_3_gram64_checked box17503_3_gram65_checked

private def box17503_3_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram62_right.bind (run row17503Orientation.signs 8 0x92769784976284a174a192a172a197817481a2518431a980215051a850a881a7a1875187a0879184a083708387a184a1a871a3718731803175a871a881a787a3a381))).map Grid.toRows)
private def box17503_3_gram66_run0 : Option (Grid 11) := box17503_3_gram66_run0Rows.map Grid.ofRows
private theorem box17503_3_gram66_run0_eq : (box17503_3_gram62_right.bind (run row17503Orientation.signs 8 0x92769784976284a174a192a172a197817481a2518431a980215051a850a881a7a1875187a0879184a083708387a184a1a871a3718731803175a871a881a787a3a381)) = box17503_3_gram66_run0 := by decide +kernel

private def box17503_3_gram66_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram66_run0.bind (run row17503Orientation.signs 8 0x92769784976284a174a192a172a197817481a2518431a980215051a850a881a7a1875187a0879184a083708387a184a1a871))).map Grid.toRows)
private def box17503_3_gram66_run8 : Option (Grid 11) := box17503_3_gram66_run8Rows.map Grid.ofRows
private theorem box17503_3_gram66_run8_eq : (box17503_3_gram66_run0.bind (run row17503Orientation.signs 8 0x92769784976284a174a192a172a197817481a2518431a980215051a850a881a7a1875187a0879184a083708387a184a1a871)) = box17503_3_gram66_run8 := by decide +kernel

private def box17503_3_gram66_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram66_run8.bind (run row17503Orientation.signs 8 0x92769784976284a174a192a172a197817481a2518431a980215051a850a881a7a187))).map Grid.toRows)
private def box17503_3_gram66_run16 : Option (Grid 11) := box17503_3_gram66_run16Rows.map Grid.ofRows
private theorem box17503_3_gram66_run16_eq : (box17503_3_gram66_run8.bind (run row17503Orientation.signs 8 0x92769784976284a174a192a172a197817481a2518431a980215051a850a881a7a187)) = box17503_3_gram66_run16 := by decide +kernel

private def box17503_3_gram66_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram66_run16.bind (run row17503Orientation.signs 8 0x92769784976284a174a192a172a197817481))).map Grid.toRows)
private def box17503_3_gram66_run24 : Option (Grid 11) := box17503_3_gram66_run24Rows.map Grid.ofRows
private theorem box17503_3_gram66_run24_eq : (box17503_3_gram66_run16.bind (run row17503Orientation.signs 8 0x92769784976284a174a192a172a197817481)) = box17503_3_gram66_run24 := by decide +kernel

private def box17503_3_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram66_run24.bind (run row17503Orientation.signs 1 0x9276))).map Grid.toRows)
private def box17503_3_gram66_run32 : Option (Grid 11) := box17503_3_gram66_run32Rows.map Grid.ofRows
private theorem box17503_3_gram66_run32_eq : (box17503_3_gram66_run24.bind (run row17503Orientation.signs 1 0x9276)) = box17503_3_gram66_run32 := by decide +kernel

private theorem box17503_3_gram66_run : box17503_3_gram62_right.bind (run row17503Orientation.signs 33 0x92769784976284a174a192a172a197817481a2518431a980215051a850a881a7a1875187a0879184a083708387a184a1a871a3718731803175a871a881a787a3a381) = box17503_3_gram66_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x92769784976284a174a192a172a197817481a2518431a980215051a850a881a7a1875187a0879184a083708387a184a1a871a3718731803175a871a881a787a3a381 box17503_3_gram66_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x92769784976284a174a192a172a197817481a2518431a980215051a850a881a7a1875187a0879184a083708387a184a1a871 box17503_3_gram66_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x92769784976284a174a192a172a197817481a2518431a980215051a850a881a7a187 box17503_3_gram66_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x92769784976284a174a192a172a197817481 box17503_3_gram66_run24_eq (box17503_3_gram66_run32_eq))))

def box17503_3_gram66 : Tree 11 := .close 33 0x92769784976284a174a192a172a197817481a2518431a980215051a850a881a7a1875187a0879184a083708387a184a1a871a3718731803175a871a881a787a3a381
private theorem box17503_3_gram66_checked : box17503_3_gram66.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram62_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram66_run (by decide +kernel)

def box17503_3_gram62 : Tree 11 := .split 1 0xa371 8 10 (-118754469714583) box17503_3_gram63 box17503_3_gram66
private theorem box17503_3_gram62_checked : box17503_3_gram62.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram61_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram62_run box17503_3_gram62_left_eq box17503_3_gram62_right_eq box17503_3_gram63_checked box17503_3_gram66_checked

private theorem box17503_3_gram67_run : box17503_3_gram61_right.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram61_right :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram61_right

private def box17503_3_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram61_right 0 0 8 10 (-118754469714583) false).map Grid.toRows)
private def box17503_3_gram67_left : Option (Grid 11) := box17503_3_gram67_leftRows.map Grid.ofRows
private theorem box17503_3_gram67_left_eq : splitChild? row17503Orientation.signs box17503_3_gram61_right 0 0 8 10 (-118754469714583) false = box17503_3_gram67_left := by decide +kernel

private def box17503_3_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram61_right 0 0 8 10 (-118754469714583) true).map Grid.toRows)
private def box17503_3_gram67_right : Option (Grid 11) := box17503_3_gram67_rightRows.map Grid.ofRows
private theorem box17503_3_gram67_right_eq : splitChild? row17503Orientation.signs box17503_3_gram61_right 0 0 8 10 (-118754469714583) true = box17503_3_gram67_right := by decide +kernel

private theorem box17503_3_gram68_run : box17503_3_gram67_left.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram67_left :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram67_left

private def box17503_3_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram67_left 0 0 1 8 (171043600849265) false).map Grid.toRows)
private def box17503_3_gram68_left : Option (Grid 11) := box17503_3_gram68_leftRows.map Grid.ofRows
private theorem box17503_3_gram68_left_eq : splitChild? row17503Orientation.signs box17503_3_gram67_left 0 0 1 8 (171043600849265) false = box17503_3_gram68_left := by decide +kernel

private def box17503_3_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram67_left 0 0 1 8 (171043600849265) true).map Grid.toRows)
private def box17503_3_gram68_right : Option (Grid 11) := box17503_3_gram68_rightRows.map Grid.ofRows
private theorem box17503_3_gram68_right_eq : splitChild? row17503Orientation.signs box17503_3_gram67_left 0 0 1 8 (171043600849265) true = box17503_3_gram68_right := by decide +kernel

private def box17503_3_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram68_left.bind (run row17503Orientation.signs 8 0x512021a9518750879276a285a97475a174a182a172a197817481a251518787a175a8918487a384a1a381))).map Grid.toRows)
private def box17503_3_gram69_run0 : Option (Grid 11) := box17503_3_gram69_run0Rows.map Grid.ofRows
private theorem box17503_3_gram69_run0_eq : (box17503_3_gram68_left.bind (run row17503Orientation.signs 8 0x512021a9518750879276a285a97475a174a182a172a197817481a251518787a175a8918487a384a1a381)) = box17503_3_gram69_run0 := by decide +kernel

private def box17503_3_gram69_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram69_run0.bind (run row17503Orientation.signs 8 0x512021a9518750879276a285a97475a174a182a172a197817481))).map Grid.toRows)
private def box17503_3_gram69_run8 : Option (Grid 11) := box17503_3_gram69_run8Rows.map Grid.ofRows
private theorem box17503_3_gram69_run8_eq : (box17503_3_gram69_run0.bind (run row17503Orientation.signs 8 0x512021a9518750879276a285a97475a174a182a172a197817481)) = box17503_3_gram69_run8 := by decide +kernel

private def box17503_3_gram69_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram69_run8.bind (run row17503Orientation.signs 5 0x512021a9518750879276))).map Grid.toRows)
private def box17503_3_gram69_run16 : Option (Grid 11) := box17503_3_gram69_run16Rows.map Grid.ofRows
private theorem box17503_3_gram69_run16_eq : (box17503_3_gram69_run8.bind (run row17503Orientation.signs 5 0x512021a9518750879276)) = box17503_3_gram69_run16 := by decide +kernel

private theorem box17503_3_gram69_run : box17503_3_gram68_left.bind (run row17503Orientation.signs 21 0x512021a9518750879276a285a97475a174a182a172a197817481a251518787a175a8918487a384a1a381) = box17503_3_gram69_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x512021a9518750879276a285a97475a174a182a172a197817481a251518787a175a8918487a384a1a381 box17503_3_gram69_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x512021a9518750879276a285a97475a174a182a172a197817481 box17503_3_gram69_run8_eq (box17503_3_gram69_run16_eq))

def box17503_3_gram69 : Tree 11 := .close 21 0x512021a9518750879276a285a97475a174a182a172a197817481a251518787a175a8918487a384a1a381
private theorem box17503_3_gram69_checked : box17503_3_gram69.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram68_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram69_run (by decide +kernel)

private def box17503_3_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram68_right.bind (run row17503Orientation.signs 8 0x512050a8a041403175a851a84381a08184318031))).map Grid.toRows)
private def box17503_3_gram70_run0 : Option (Grid 11) := box17503_3_gram70_run0Rows.map Grid.ofRows
private theorem box17503_3_gram70_run0_eq : (box17503_3_gram68_right.bind (run row17503Orientation.signs 8 0x512050a8a041403175a851a84381a08184318031)) = box17503_3_gram70_run0 := by decide +kernel

private def box17503_3_gram70_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram70_run0.bind (run row17503Orientation.signs 2 0x512050a8))).map Grid.toRows)
private def box17503_3_gram70_run8 : Option (Grid 11) := box17503_3_gram70_run8Rows.map Grid.ofRows
private theorem box17503_3_gram70_run8_eq : (box17503_3_gram70_run0.bind (run row17503Orientation.signs 2 0x512050a8)) = box17503_3_gram70_run8 := by decide +kernel

private theorem box17503_3_gram70_run : box17503_3_gram68_right.bind (run row17503Orientation.signs 10 0x512050a8a041403175a851a84381a08184318031) = box17503_3_gram70_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x512050a8a041403175a851a84381a08184318031 box17503_3_gram70_run0_eq (box17503_3_gram70_run8_eq)

private def box17503_3_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram70_run8 0 0 1 10 (28707957821539) false).map Grid.toRows)
private def box17503_3_gram70_left : Option (Grid 11) := box17503_3_gram70_leftRows.map Grid.ofRows
private theorem box17503_3_gram70_left_eq : splitChild? row17503Orientation.signs box17503_3_gram70_run8 0 0 1 10 (28707957821539) false = box17503_3_gram70_left := by decide +kernel

private def box17503_3_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram70_run8 0 0 1 10 (28707957821539) true).map Grid.toRows)
private def box17503_3_gram70_right : Option (Grid 11) := box17503_3_gram70_rightRows.map Grid.ofRows
private theorem box17503_3_gram70_right_eq : splitChild? row17503Orientation.signs box17503_3_gram70_run8 0 0 1 10 (28707957821539) true = box17503_3_gram70_right := by decide +kernel

private def box17503_3_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram70_left.bind (run row17503Orientation.signs 8 0xa291a25121a0a980512021a9508792769076a073607275a172a19781a251a0419041403121a05187a087708387a175a14381a25151a85187a984918487a375a184a1a381a041))).map Grid.toRows)
private def box17503_3_gram71_run0 : Option (Grid 11) := box17503_3_gram71_run0Rows.map Grid.ofRows
private theorem box17503_3_gram71_run0_eq : (box17503_3_gram70_left.bind (run row17503Orientation.signs 8 0xa291a25121a0a980512021a9508792769076a073607275a172a19781a251a0419041403121a05187a087708387a175a14381a25151a85187a984918487a375a184a1a381a041)) = box17503_3_gram71_run0 := by decide +kernel

private def box17503_3_gram71_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram71_run0.bind (run row17503Orientation.signs 8 0xa291a25121a0a980512021a9508792769076a073607275a172a19781a251a0419041403121a05187a087708387a175a14381a25151a8))).map Grid.toRows)
private def box17503_3_gram71_run8 : Option (Grid 11) := box17503_3_gram71_run8Rows.map Grid.ofRows
private theorem box17503_3_gram71_run8_eq : (box17503_3_gram71_run0.bind (run row17503Orientation.signs 8 0xa291a25121a0a980512021a9508792769076a073607275a172a19781a251a0419041403121a05187a087708387a175a14381a25151a8)) = box17503_3_gram71_run8 := by decide +kernel

private def box17503_3_gram71_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram71_run8.bind (run row17503Orientation.signs 8 0xa291a25121a0a980512021a9508792769076a073607275a172a19781a251a0419041403121a0))).map Grid.toRows)
private def box17503_3_gram71_run16 : Option (Grid 11) := box17503_3_gram71_run16Rows.map Grid.ofRows
private theorem box17503_3_gram71_run16_eq : (box17503_3_gram71_run8.bind (run row17503Orientation.signs 8 0xa291a25121a0a980512021a9508792769076a073607275a172a19781a251a0419041403121a0)) = box17503_3_gram71_run16 := by decide +kernel

private def box17503_3_gram71_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram71_run16.bind (run row17503Orientation.signs 8 0xa291a25121a0a980512021a9508792769076a0736072))).map Grid.toRows)
private def box17503_3_gram71_run24 : Option (Grid 11) := box17503_3_gram71_run24Rows.map Grid.ofRows
private theorem box17503_3_gram71_run24_eq : (box17503_3_gram71_run16.bind (run row17503Orientation.signs 8 0xa291a25121a0a980512021a9508792769076a0736072)) = box17503_3_gram71_run24 := by decide +kernel

private def box17503_3_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram71_run24.bind (run row17503Orientation.signs 3 0xa291a25121a0))).map Grid.toRows)
private def box17503_3_gram71_run32 : Option (Grid 11) := box17503_3_gram71_run32Rows.map Grid.ofRows
private theorem box17503_3_gram71_run32_eq : (box17503_3_gram71_run24.bind (run row17503Orientation.signs 3 0xa291a25121a0)) = box17503_3_gram71_run32 := by decide +kernel

private theorem box17503_3_gram71_run : box17503_3_gram70_left.bind (run row17503Orientation.signs 35 0xa291a25121a0a980512021a9508792769076a073607275a172a19781a251a0419041403121a05187a087708387a175a14381a25151a85187a984918487a375a184a1a381a041) = box17503_3_gram71_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0xa291a25121a0a980512021a9508792769076a073607275a172a19781a251a0419041403121a05187a087708387a175a14381a25151a85187a984918487a375a184a1a381a041 box17503_3_gram71_run0_eq (run_from_eq row17503Orientation.signs 8 19 0xa291a25121a0a980512021a9508792769076a073607275a172a19781a251a0419041403121a05187a087708387a175a14381a25151a8 box17503_3_gram71_run8_eq (run_from_eq row17503Orientation.signs 8 11 0xa291a25121a0a980512021a9508792769076a073607275a172a19781a251a0419041403121a0 box17503_3_gram71_run16_eq (run_from_eq row17503Orientation.signs 8 3 0xa291a25121a0a980512021a9508792769076a0736072 box17503_3_gram71_run24_eq (box17503_3_gram71_run32_eq))))

def box17503_3_gram71 : Tree 11 := .close 35 0xa291a25121a0a980512021a9508792769076a073607275a172a19781a251a0419041403121a05187a087708387a175a14381a25151a85187a984918487a375a184a1a381a041
private theorem box17503_3_gram71_checked : box17503_3_gram71.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram70_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram71_run (by decide +kernel)

private def box17503_3_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram70_right.bind (run row17503Orientation.signs 7 0x75a1512050a8a0414031438184a1))).map Grid.toRows)
private def box17503_3_gram72_run0 : Option (Grid 11) := box17503_3_gram72_run0Rows.map Grid.ofRows
private theorem box17503_3_gram72_run0_eq : (box17503_3_gram70_right.bind (run row17503Orientation.signs 7 0x75a1512050a8a0414031438184a1)) = box17503_3_gram72_run0 := by decide +kernel

private theorem box17503_3_gram72_run : box17503_3_gram70_right.bind (run row17503Orientation.signs 7 0x75a1512050a8a0414031438184a1) = box17503_3_gram72_run0 :=
  box17503_3_gram72_run0_eq

private def box17503_3_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram72_run0 0 0 8 10 (-131618257127875) false).map Grid.toRows)
private def box17503_3_gram72_left : Option (Grid 11) := box17503_3_gram72_leftRows.map Grid.ofRows
private theorem box17503_3_gram72_left_eq : splitChild? row17503Orientation.signs box17503_3_gram72_run0 0 0 8 10 (-131618257127875) false = box17503_3_gram72_left := by decide +kernel

private def box17503_3_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram72_run0 0 0 8 10 (-131618257127875) true).map Grid.toRows)
private def box17503_3_gram72_right : Option (Grid 11) := box17503_3_gram72_rightRows.map Grid.ofRows
private theorem box17503_3_gram72_right_eq : splitChild? row17503Orientation.signs box17503_3_gram72_run0 0 0 8 10 (-131618257127875) true = box17503_3_gram72_right := by decide +kernel

private def box17503_3_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram72_left.bind (run row17503Orientation.signs 8 0x729697a192a1a251725121a097a475a174a17451a25151a875a154a1a941512051a850a8918484a1a081))).map Grid.toRows)
private def box17503_3_gram73_run0 : Option (Grid 11) := box17503_3_gram73_run0Rows.map Grid.ofRows
private theorem box17503_3_gram73_run0_eq : (box17503_3_gram72_left.bind (run row17503Orientation.signs 8 0x729697a192a1a251725121a097a475a174a17451a25151a875a154a1a941512051a850a8918484a1a081)) = box17503_3_gram73_run0 := by decide +kernel

private def box17503_3_gram73_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram73_run0.bind (run row17503Orientation.signs 8 0x729697a192a1a251725121a097a475a174a17451a25151a875a1))).map Grid.toRows)
private def box17503_3_gram73_run8 : Option (Grid 11) := box17503_3_gram73_run8Rows.map Grid.ofRows
private theorem box17503_3_gram73_run8_eq : (box17503_3_gram73_run0.bind (run row17503Orientation.signs 8 0x729697a192a1a251725121a097a475a174a17451a25151a875a1)) = box17503_3_gram73_run8 := by decide +kernel

private def box17503_3_gram73_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram73_run8.bind (run row17503Orientation.signs 5 0x729697a192a1a2517251))).map Grid.toRows)
private def box17503_3_gram73_run16 : Option (Grid 11) := box17503_3_gram73_run16Rows.map Grid.ofRows
private theorem box17503_3_gram73_run16_eq : (box17503_3_gram73_run8.bind (run row17503Orientation.signs 5 0x729697a192a1a2517251)) = box17503_3_gram73_run16 := by decide +kernel

private theorem box17503_3_gram73_run : box17503_3_gram72_left.bind (run row17503Orientation.signs 21 0x729697a192a1a251725121a097a475a174a17451a25151a875a154a1a941512051a850a8918484a1a081) = box17503_3_gram73_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x729697a192a1a251725121a097a475a174a17451a25151a875a154a1a941512051a850a8918484a1a081 box17503_3_gram73_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x729697a192a1a251725121a097a475a174a17451a25151a875a1 box17503_3_gram73_run8_eq (box17503_3_gram73_run16_eq))

def box17503_3_gram73 : Tree 11 := .close 21 0x729697a192a1a251725121a097a475a174a17451a25151a875a154a1a941512051a850a8918484a1a081
private theorem box17503_3_gram73_checked : box17503_3_gram73.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram72_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram73_run (by decide +kernel)

private def box17503_3_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram72_right.bind (run row17503Orientation.signs 8 0x9276976297a192a19781a251725121a05187a087927687a175a172a1a25151a85187a984918487a384a1a381a081))).map Grid.toRows)
private def box17503_3_gram74_run0 : Option (Grid 11) := box17503_3_gram74_run0Rows.map Grid.ofRows
private theorem box17503_3_gram74_run0_eq : (box17503_3_gram72_right.bind (run row17503Orientation.signs 8 0x9276976297a192a19781a251725121a05187a087927687a175a172a1a25151a85187a984918487a384a1a381a081)) = box17503_3_gram74_run0 := by decide +kernel

private def box17503_3_gram74_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram74_run0.bind (run row17503Orientation.signs 8 0x9276976297a192a19781a251725121a05187a087927687a175a172a1a251))).map Grid.toRows)
private def box17503_3_gram74_run8 : Option (Grid 11) := box17503_3_gram74_run8Rows.map Grid.ofRows
private theorem box17503_3_gram74_run8_eq : (box17503_3_gram74_run0.bind (run row17503Orientation.signs 8 0x9276976297a192a19781a251725121a05187a087927687a175a172a1a251)) = box17503_3_gram74_run8 := by decide +kernel

private def box17503_3_gram74_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram74_run8.bind (run row17503Orientation.signs 7 0x9276976297a192a19781a2517251))).map Grid.toRows)
private def box17503_3_gram74_run16 : Option (Grid 11) := box17503_3_gram74_run16Rows.map Grid.ofRows
private theorem box17503_3_gram74_run16_eq : (box17503_3_gram74_run8.bind (run row17503Orientation.signs 7 0x9276976297a192a19781a2517251)) = box17503_3_gram74_run16 := by decide +kernel

private theorem box17503_3_gram74_run : box17503_3_gram72_right.bind (run row17503Orientation.signs 23 0x9276976297a192a19781a251725121a05187a087927687a175a172a1a25151a85187a984918487a384a1a381a081) = box17503_3_gram74_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x9276976297a192a19781a251725121a05187a087927687a175a172a1a25151a85187a984918487a384a1a381a081 box17503_3_gram74_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x9276976297a192a19781a251725121a05187a087927687a175a172a1a251 box17503_3_gram74_run8_eq (box17503_3_gram74_run16_eq))

def box17503_3_gram74 : Tree 11 := .close 23 0x9276976297a192a19781a251725121a05187a087927687a175a172a1a25151a85187a984918487a384a1a381a081
private theorem box17503_3_gram74_checked : box17503_3_gram74.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram72_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram74_run (by decide +kernel)

def box17503_3_gram72 : Tree 11 := .split 7 0x75a1512050a8a0414031438184a1 8 10 (-131618257127875) box17503_3_gram73 box17503_3_gram74
private theorem box17503_3_gram72_checked : box17503_3_gram72.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram70_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram72_run box17503_3_gram72_left_eq box17503_3_gram72_right_eq box17503_3_gram73_checked box17503_3_gram74_checked

def box17503_3_gram70 : Tree 11 := .split 10 0x512050a8a041403175a851a84381a08184318031 1 10 (28707957821539) box17503_3_gram71 box17503_3_gram72
private theorem box17503_3_gram70_checked : box17503_3_gram70.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram68_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram70_run box17503_3_gram70_left_eq box17503_3_gram70_right_eq box17503_3_gram71_checked box17503_3_gram72_checked

def box17503_3_gram68 : Tree 11 := .split 0 0x0 1 8 (171043600849265) box17503_3_gram69 box17503_3_gram70
private theorem box17503_3_gram68_checked : box17503_3_gram68.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram67_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram68_run box17503_3_gram68_left_eq box17503_3_gram68_right_eq box17503_3_gram69_checked box17503_3_gram70_checked

private def box17503_3_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram67_right.bind (run row17503Orientation.signs 5 0x75a1518375a853a8a381))).map Grid.toRows)
private def box17503_3_gram75_run0 : Option (Grid 11) := box17503_3_gram75_run0Rows.map Grid.ofRows
private theorem box17503_3_gram75_run0_eq : (box17503_3_gram67_right.bind (run row17503Orientation.signs 5 0x75a1518375a853a8a381)) = box17503_3_gram75_run0 := by decide +kernel

private theorem box17503_3_gram75_run : box17503_3_gram67_right.bind (run row17503Orientation.signs 5 0x75a1518375a853a8a381) = box17503_3_gram75_run0 :=
  box17503_3_gram75_run0_eq

private def box17503_3_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram75_run0 0 0 1 8 (171043600849265) false).map Grid.toRows)
private def box17503_3_gram75_left : Option (Grid 11) := box17503_3_gram75_leftRows.map Grid.ofRows
private theorem box17503_3_gram75_left_eq : splitChild? row17503Orientation.signs box17503_3_gram75_run0 0 0 1 8 (171043600849265) false = box17503_3_gram75_left := by decide +kernel

private def box17503_3_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram75_run0 0 0 1 8 (171043600849265) true).map Grid.toRows)
private def box17503_3_gram75_right : Option (Grid 11) := box17503_3_gram75_rightRows.map Grid.ofRows
private theorem box17503_3_gram75_right_eq : splitChild? row17503Orientation.signs box17503_3_gram75_run0 0 0 1 8 (171043600849265) true = box17503_3_gram75_right := by decide +kernel

private def box17503_3_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram75_left.bind (run row17503Orientation.signs 8 0xa21021a9a187a0879276a2857285a974708387a175a174a182a197817481a251873171a851a887a3918384a1a381))).map Grid.toRows)
private def box17503_3_gram76_run0 : Option (Grid 11) := box17503_3_gram76_run0Rows.map Grid.ofRows
private theorem box17503_3_gram76_run0_eq : (box17503_3_gram75_left.bind (run row17503Orientation.signs 8 0xa21021a9a187a0879276a2857285a974708387a175a174a182a197817481a251873171a851a887a3918384a1a381)) = box17503_3_gram76_run0 := by decide +kernel

private def box17503_3_gram76_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram76_run0.bind (run row17503Orientation.signs 8 0xa21021a9a187a0879276a2857285a974708387a175a174a182a197817481))).map Grid.toRows)
private def box17503_3_gram76_run8 : Option (Grid 11) := box17503_3_gram76_run8Rows.map Grid.ofRows
private theorem box17503_3_gram76_run8_eq : (box17503_3_gram76_run0.bind (run row17503Orientation.signs 8 0xa21021a9a187a0879276a2857285a974708387a175a174a182a197817481)) = box17503_3_gram76_run8 := by decide +kernel

private def box17503_3_gram76_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram76_run8.bind (run row17503Orientation.signs 7 0xa21021a9a187a0879276a2857285))).map Grid.toRows)
private def box17503_3_gram76_run16 : Option (Grid 11) := box17503_3_gram76_run16Rows.map Grid.ofRows
private theorem box17503_3_gram76_run16_eq : (box17503_3_gram76_run8.bind (run row17503Orientation.signs 7 0xa21021a9a187a0879276a2857285)) = box17503_3_gram76_run16 := by decide +kernel

private theorem box17503_3_gram76_run : box17503_3_gram75_left.bind (run row17503Orientation.signs 23 0xa21021a9a187a0879276a2857285a974708387a175a174a182a197817481a251873171a851a887a3918384a1a381) = box17503_3_gram76_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa21021a9a187a0879276a2857285a974708387a175a174a182a197817481a251873171a851a887a3918384a1a381 box17503_3_gram76_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa21021a9a187a0879276a2857285a974708387a175a174a182a197817481 box17503_3_gram76_run8_eq (box17503_3_gram76_run16_eq))

def box17503_3_gram76 : Tree 11 := .close 23 0xa21021a9a187a0879276a2857285a974708387a175a174a182a197817481a251873171a851a887a3918384a1a381
private theorem box17503_3_gram76_checked : box17503_3_gram76.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram75_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram76_run (by decide +kernel)

private def box17503_3_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram75_right.bind (run row17503Orientation.signs 8 0x94a2a94292a142a1a2514251a92121a0a980927697a474a172a1a0817451a25121a05187a0877083a07387a175a154a1a2519041403151a8518787a3a381438184318031))).map Grid.toRows)
private def box17503_3_gram77_run0 : Option (Grid 11) := box17503_3_gram77_run0Rows.map Grid.ofRows
private theorem box17503_3_gram77_run0_eq : (box17503_3_gram75_right.bind (run row17503Orientation.signs 8 0x94a2a94292a142a1a2514251a92121a0a980927697a474a172a1a0817451a25121a05187a0877083a07387a175a154a1a2519041403151a8518787a3a381438184318031)) = box17503_3_gram77_run0 := by decide +kernel

private def box17503_3_gram77_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram77_run0.bind (run row17503Orientation.signs 8 0x94a2a94292a142a1a2514251a92121a0a980927697a474a172a1a0817451a25121a05187a0877083a07387a175a154a1a2519041))).map Grid.toRows)
private def box17503_3_gram77_run8 : Option (Grid 11) := box17503_3_gram77_run8Rows.map Grid.ofRows
private theorem box17503_3_gram77_run8_eq : (box17503_3_gram77_run0.bind (run row17503Orientation.signs 8 0x94a2a94292a142a1a2514251a92121a0a980927697a474a172a1a0817451a25121a05187a0877083a07387a175a154a1a2519041)) = box17503_3_gram77_run8 := by decide +kernel

private def box17503_3_gram77_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram77_run8.bind (run row17503Orientation.signs 8 0x94a2a94292a142a1a2514251a92121a0a980927697a474a172a1a0817451a25121a05187))).map Grid.toRows)
private def box17503_3_gram77_run16 : Option (Grid 11) := box17503_3_gram77_run16Rows.map Grid.ofRows
private theorem box17503_3_gram77_run16_eq : (box17503_3_gram77_run8.bind (run row17503Orientation.signs 8 0x94a2a94292a142a1a2514251a92121a0a980927697a474a172a1a0817451a25121a05187)) = box17503_3_gram77_run16 := by decide +kernel

private def box17503_3_gram77_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram77_run16.bind (run row17503Orientation.signs 8 0x94a2a94292a142a1a2514251a92121a0a9809276))).map Grid.toRows)
private def box17503_3_gram77_run24 : Option (Grid 11) := box17503_3_gram77_run24Rows.map Grid.ofRows
private theorem box17503_3_gram77_run24_eq : (box17503_3_gram77_run16.bind (run row17503Orientation.signs 8 0x94a2a94292a142a1a2514251a92121a0a9809276)) = box17503_3_gram77_run24 := by decide +kernel

private def box17503_3_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram77_run24.bind (run row17503Orientation.signs 2 0x94a2a942))).map Grid.toRows)
private def box17503_3_gram77_run32 : Option (Grid 11) := box17503_3_gram77_run32Rows.map Grid.ofRows
private theorem box17503_3_gram77_run32_eq : (box17503_3_gram77_run24.bind (run row17503Orientation.signs 2 0x94a2a942)) = box17503_3_gram77_run32 := by decide +kernel

private theorem box17503_3_gram77_run : box17503_3_gram75_right.bind (run row17503Orientation.signs 34 0x94a2a94292a142a1a2514251a92121a0a980927697a474a172a1a0817451a25121a05187a0877083a07387a175a154a1a2519041403151a8518787a3a381438184318031) = box17503_3_gram77_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x94a2a94292a142a1a2514251a92121a0a980927697a474a172a1a0817451a25121a05187a0877083a07387a175a154a1a2519041403151a8518787a3a381438184318031 box17503_3_gram77_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x94a2a94292a142a1a2514251a92121a0a980927697a474a172a1a0817451a25121a05187a0877083a07387a175a154a1a2519041 box17503_3_gram77_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x94a2a94292a142a1a2514251a92121a0a980927697a474a172a1a0817451a25121a05187 box17503_3_gram77_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x94a2a94292a142a1a2514251a92121a0a9809276 box17503_3_gram77_run24_eq (box17503_3_gram77_run32_eq))))

def box17503_3_gram77 : Tree 11 := .close 34 0x94a2a94292a142a1a2514251a92121a0a980927697a474a172a1a0817451a25121a05187a0877083a07387a175a154a1a2519041403151a8518787a3a381438184318031
private theorem box17503_3_gram77_checked : box17503_3_gram77.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram75_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram77_run (by decide +kernel)

def box17503_3_gram75 : Tree 11 := .split 5 0x75a1518375a853a8a381 1 8 (171043600849265) box17503_3_gram76 box17503_3_gram77
private theorem box17503_3_gram75_checked : box17503_3_gram75.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram67_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram75_run box17503_3_gram75_left_eq box17503_3_gram75_right_eq box17503_3_gram76_checked box17503_3_gram77_checked

def box17503_3_gram67 : Tree 11 := .split 0 0x0 8 10 (-118754469714583) box17503_3_gram68 box17503_3_gram75
private theorem box17503_3_gram67_checked : box17503_3_gram67.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram61_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram67_run box17503_3_gram67_left_eq box17503_3_gram67_right_eq box17503_3_gram68_checked box17503_3_gram75_checked

def box17503_3_gram61 : Tree 11 := .split 1 0x8431 1 10 (15844170408247) box17503_3_gram62 box17503_3_gram67
private theorem box17503_3_gram61_checked : box17503_3_gram61.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram57_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram61_run box17503_3_gram61_left_eq box17503_3_gram61_right_eq box17503_3_gram62_checked box17503_3_gram67_checked

def box17503_3_gram57 : Tree 11 := .split 0 0x0 1 8 (146150007504197) box17503_3_gram58 box17503_3_gram61
theorem box17503_3_gram57_checked : box17503_3_gram57.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram25_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram57_run box17503_3_gram57_left_eq box17503_3_gram57_right_eq box17503_3_gram58_checked box17503_3_gram61_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
