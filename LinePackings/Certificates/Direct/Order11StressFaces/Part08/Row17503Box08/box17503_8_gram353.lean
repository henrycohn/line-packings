module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

/-! # Gram checks for row 17503 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_8_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram352_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_8_gram353_run0 : Option (Grid 11) := box17503_8_gram353_run0Rows.map Grid.ofRows
private theorem box17503_8_gram353_run0_eq : (box17503_8_gram352_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_8_gram353_run0 := by decide +kernel

private theorem box17503_8_gram353_run : box17503_8_gram352_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_8_gram353_run0 :=
  box17503_8_gram353_run0_eq

private def box17503_8_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram353_run0 0 0 1 10 (71858036567557) false).map Grid.toRows)
private def box17503_8_gram353_left : Option (Grid 11) := box17503_8_gram353_leftRows.map Grid.ofRows
private theorem box17503_8_gram353_left_eq : splitChild? row17503Orientation.signs box17503_8_gram353_run0 0 0 1 10 (71858036567557) false = box17503_8_gram353_left := by decide +kernel

private def box17503_8_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram353_run0 0 0 1 10 (71858036567557) true).map Grid.toRows)
private def box17503_8_gram353_right : Option (Grid 11) := box17503_8_gram353_rightRows.map Grid.ofRows
private theorem box17503_8_gram353_right_eq : splitChild? row17503Orientation.signs box17503_8_gram353_run0 0 0 1 10 (71858036567557) true = box17503_8_gram353_right := by decide +kernel

private theorem box17503_8_gram354_run : box17503_8_gram353_left.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram353_left :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram353_left

private def box17503_8_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram353_left 0 0 8 10 (-71858036567558) false).map Grid.toRows)
private def box17503_8_gram354_left : Option (Grid 11) := box17503_8_gram354_leftRows.map Grid.ofRows
private theorem box17503_8_gram354_left_eq : splitChild? row17503Orientation.signs box17503_8_gram353_left 0 0 8 10 (-71858036567558) false = box17503_8_gram354_left := by decide +kernel

private def box17503_8_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram353_left 0 0 8 10 (-71858036567558) true).map Grid.toRows)
private def box17503_8_gram354_right : Option (Grid 11) := box17503_8_gram354_rightRows.map Grid.ofRows
private theorem box17503_8_gram354_right_eq : splitChild? row17503Orientation.signs box17503_8_gram353_left 0 0 8 10 (-71858036567558) true = box17503_8_gram354_right := by decide +kernel

private theorem box17503_8_gram355_run : box17503_8_gram354_left.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram354_left :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram354_left

private def box17503_8_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram354_left 0 0 1 8 (124662301298082) false).map Grid.toRows)
private def box17503_8_gram355_left : Option (Grid 11) := box17503_8_gram355_leftRows.map Grid.ofRows
private theorem box17503_8_gram355_left_eq : splitChild? row17503Orientation.signs box17503_8_gram354_left 0 0 1 8 (124662301298082) false = box17503_8_gram355_left := by decide +kernel

private def box17503_8_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram354_left 0 0 1 8 (124662301298082) true).map Grid.toRows)
private def box17503_8_gram355_right : Option (Grid 11) := box17503_8_gram355_rightRows.map Grid.ofRows
private theorem box17503_8_gram355_right_eq : splitChild? row17503Orientation.signs box17503_8_gram354_left 0 0 1 8 (124662301298082) true = box17503_8_gram355_right := by decide +kernel

private def box17503_8_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram355_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_8_gram356_run0 : Option (Grid 11) := box17503_8_gram356_run0Rows.map Grid.ofRows
private theorem box17503_8_gram356_run0_eq : (box17503_8_gram355_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_8_gram356_run0 := by decide +kernel

private theorem box17503_8_gram356_run : box17503_8_gram355_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_8_gram356_run0 :=
  box17503_8_gram356_run0_eq

def box17503_8_gram356 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_8_gram356_checked : box17503_8_gram356.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram355_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram356_run (by decide +kernel)

private def box17503_8_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram355_right.bind (run row17503Orientation.signs 4 0x817387a187a3a381))).map Grid.toRows)
private def box17503_8_gram357_run0 : Option (Grid 11) := box17503_8_gram357_run0Rows.map Grid.ofRows
private theorem box17503_8_gram357_run0_eq : (box17503_8_gram355_right.bind (run row17503Orientation.signs 4 0x817387a187a3a381)) = box17503_8_gram357_run0 := by decide +kernel

private theorem box17503_8_gram357_run : box17503_8_gram355_right.bind (run row17503Orientation.signs 4 0x817387a187a3a381) = box17503_8_gram357_run0 :=
  box17503_8_gram357_run0_eq

def box17503_8_gram357 : Tree 11 := .close 4 0x817387a187a3a381
private theorem box17503_8_gram357_checked : box17503_8_gram357.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram355_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram357_run (by decide +kernel)

def box17503_8_gram355 : Tree 11 := .split 0 0x0 1 8 (124662301298082) box17503_8_gram356 box17503_8_gram357
private theorem box17503_8_gram355_checked : box17503_8_gram355.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram354_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram355_run box17503_8_gram355_left_eq box17503_8_gram355_right_eq box17503_8_gram356_checked box17503_8_gram357_checked

private def box17503_8_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram354_right.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_8_gram358_run0 : Option (Grid 11) := box17503_8_gram358_run0Rows.map Grid.ofRows
private theorem box17503_8_gram358_run0_eq : (box17503_8_gram354_right.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_8_gram358_run0 := by decide +kernel

private theorem box17503_8_gram358_run : box17503_8_gram354_right.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_8_gram358_run0 :=
  box17503_8_gram358_run0_eq

def box17503_8_gram358 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_8_gram358_checked : box17503_8_gram358.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram354_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram358_run (by decide +kernel)

def box17503_8_gram354 : Tree 11 := .split 0 0x0 8 10 (-71858036567558) box17503_8_gram355 box17503_8_gram358
private theorem box17503_8_gram354_checked : box17503_8_gram354.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram353_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram354_run box17503_8_gram354_left_eq box17503_8_gram354_right_eq box17503_8_gram355_checked box17503_8_gram358_checked

private def box17503_8_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram353_right.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_8_gram359_run0 : Option (Grid 11) := box17503_8_gram359_run0Rows.map Grid.ofRows
private theorem box17503_8_gram359_run0_eq : (box17503_8_gram353_right.bind (run row17503Orientation.signs 1 0xa371)) = box17503_8_gram359_run0 := by decide +kernel

private theorem box17503_8_gram359_run : box17503_8_gram353_right.bind (run row17503Orientation.signs 1 0xa371) = box17503_8_gram359_run0 :=
  box17503_8_gram359_run0_eq

private def box17503_8_gram359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram359_run0 0 0 8 10 (-71858036567558) false).map Grid.toRows)
private def box17503_8_gram359_left : Option (Grid 11) := box17503_8_gram359_leftRows.map Grid.ofRows
private theorem box17503_8_gram359_left_eq : splitChild? row17503Orientation.signs box17503_8_gram359_run0 0 0 8 10 (-71858036567558) false = box17503_8_gram359_left := by decide +kernel

private def box17503_8_gram359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram359_run0 0 0 8 10 (-71858036567558) true).map Grid.toRows)
private def box17503_8_gram359_right : Option (Grid 11) := box17503_8_gram359_rightRows.map Grid.ofRows
private theorem box17503_8_gram359_right_eq : splitChild? row17503Orientation.signs box17503_8_gram359_run0 0 0 8 10 (-71858036567558) true = box17503_8_gram359_right := by decide +kernel

private def box17503_8_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram359_left.bind (run row17503Orientation.signs 3 0x53a8a083a381))).map Grid.toRows)
private def box17503_8_gram360_run0 : Option (Grid 11) := box17503_8_gram360_run0Rows.map Grid.ofRows
private theorem box17503_8_gram360_run0_eq : (box17503_8_gram359_left.bind (run row17503Orientation.signs 3 0x53a8a083a381)) = box17503_8_gram360_run0 := by decide +kernel

private theorem box17503_8_gram360_run : box17503_8_gram359_left.bind (run row17503Orientation.signs 3 0x53a8a083a381) = box17503_8_gram360_run0 :=
  box17503_8_gram360_run0_eq

private def box17503_8_gram360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram360_run0 0 0 1 8 (124662301298082) false).map Grid.toRows)
private def box17503_8_gram360_left : Option (Grid 11) := box17503_8_gram360_leftRows.map Grid.ofRows
private theorem box17503_8_gram360_left_eq : splitChild? row17503Orientation.signs box17503_8_gram360_run0 0 0 1 8 (124662301298082) false = box17503_8_gram360_left := by decide +kernel

private def box17503_8_gram360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram360_run0 0 0 1 8 (124662301298082) true).map Grid.toRows)
private def box17503_8_gram360_right : Option (Grid 11) := box17503_8_gram360_rightRows.map Grid.ofRows
private theorem box17503_8_gram360_right_eq : splitChild? row17503Orientation.signs box17503_8_gram360_run0 0 0 1 8 (124662301298082) true = box17503_8_gram360_right := by decide +kernel

private def box17503_8_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram360_left.bind (run row17503Orientation.signs 6 0x87a1873171a887a3a3818731))).map Grid.toRows)
private def box17503_8_gram361_run0 : Option (Grid 11) := box17503_8_gram361_run0Rows.map Grid.ofRows
private theorem box17503_8_gram361_run0_eq : (box17503_8_gram360_left.bind (run row17503Orientation.signs 6 0x87a1873171a887a3a3818731)) = box17503_8_gram361_run0 := by decide +kernel

private theorem box17503_8_gram361_run : box17503_8_gram360_left.bind (run row17503Orientation.signs 6 0x87a1873171a887a3a3818731) = box17503_8_gram361_run0 :=
  box17503_8_gram361_run0_eq

def box17503_8_gram361 : Tree 11 := .close 6 0x87a1873171a887a3a3818731
private theorem box17503_8_gram361_checked : box17503_8_gram361.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram360_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram361_run (by decide +kernel)

private def box17503_8_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram360_right.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a174a19781748184a082a0a08787a14081a25175a851a870a887a3518384a1a381a081))).map Grid.toRows)
private def box17503_8_gram362_run0 : Option (Grid 11) := box17503_8_gram362_run0Rows.map Grid.ofRows
private theorem box17503_8_gram362_run0_eq : (box17503_8_gram360_right.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a174a19781748184a082a0a08787a14081a25175a851a870a887a3518384a1a381a081)) = box17503_8_gram362_run0 := by decide +kernel

private def box17503_8_gram362_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram362_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a174a19781748184a082a0a08787a14081a251))).map Grid.toRows)
private def box17503_8_gram362_run8 : Option (Grid 11) := box17503_8_gram362_run8Rows.map Grid.ofRows
private theorem box17503_8_gram362_run8_eq : (box17503_8_gram362_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a174a19781748184a082a0a08787a14081a251)) = box17503_8_gram362_run8 := by decide +kernel

private def box17503_8_gram362_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram362_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a174a1))).map Grid.toRows)
private def box17503_8_gram362_run16 : Option (Grid 11) := box17503_8_gram362_run16Rows.map Grid.ofRows
private theorem box17503_8_gram362_run16_eq : (box17503_8_gram362_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a174a1)) = box17503_8_gram362_run16 := by decide +kernel

private def box17503_8_gram362_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram362_run16.bind (run row17503Orientation.signs 1 0xa210))).map Grid.toRows)
private def box17503_8_gram362_run24 : Option (Grid 11) := box17503_8_gram362_run24Rows.map Grid.ofRows
private theorem box17503_8_gram362_run24_eq : (box17503_8_gram362_run16.bind (run row17503Orientation.signs 1 0xa210)) = box17503_8_gram362_run24 := by decide +kernel

private theorem box17503_8_gram362_run : box17503_8_gram360_right.bind (run row17503Orientation.signs 25 0xa21021a99276a28572859184a97475a174a19781748184a082a0a08787a14081a25175a851a870a887a3518384a1a381a081) = box17503_8_gram362_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa21021a99276a28572859184a97475a174a19781748184a082a0a08787a14081a25175a851a870a887a3518384a1a381a081 box17503_8_gram362_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa21021a99276a28572859184a97475a174a19781748184a082a0a08787a14081a251 box17503_8_gram362_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa21021a99276a28572859184a97475a174a1 box17503_8_gram362_run16_eq (box17503_8_gram362_run24_eq)))

def box17503_8_gram362 : Tree 11 := .close 25 0xa21021a99276a28572859184a97475a174a19781748184a082a0a08787a14081a25175a851a870a887a3518384a1a381a081
private theorem box17503_8_gram362_checked : box17503_8_gram362.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram360_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram362_run (by decide +kernel)

def box17503_8_gram360 : Tree 11 := .split 3 0x53a8a083a381 1 8 (124662301298082) box17503_8_gram361 box17503_8_gram362
private theorem box17503_8_gram360_checked : box17503_8_gram360.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram359_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram360_run box17503_8_gram360_left_eq box17503_8_gram360_right_eq box17503_8_gram361_checked box17503_8_gram362_checked

private theorem box17503_8_gram363_run : box17503_8_gram359_right.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram359_right :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram359_right

private def box17503_8_gram363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram359_right 0 0 1 8 (124662301298082) false).map Grid.toRows)
private def box17503_8_gram363_left : Option (Grid 11) := box17503_8_gram363_leftRows.map Grid.ofRows
private theorem box17503_8_gram363_left_eq : splitChild? row17503Orientation.signs box17503_8_gram359_right 0 0 1 8 (124662301298082) false = box17503_8_gram363_left := by decide +kernel

private def box17503_8_gram363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram359_right 0 0 1 8 (124662301298082) true).map Grid.toRows)
private def box17503_8_gram363_right : Option (Grid 11) := box17503_8_gram363_rightRows.map Grid.ofRows
private theorem box17503_8_gram363_right_eq : splitChild? row17503Orientation.signs box17503_8_gram359_right 0 0 1 8 (124662301298082) true = box17503_8_gram363_right := by decide +kernel

private def box17503_8_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram363_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_8_gram364_run0 : Option (Grid 11) := box17503_8_gram364_run0Rows.map Grid.ofRows
private theorem box17503_8_gram364_run0_eq : (box17503_8_gram363_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_8_gram364_run0 := by decide +kernel

private theorem box17503_8_gram364_run : box17503_8_gram363_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_8_gram364_run0 :=
  box17503_8_gram364_run0_eq

def box17503_8_gram364 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_8_gram364_checked : box17503_8_gram364.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram363_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram364_run (by decide +kernel)

private def box17503_8_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram363_right.bind (run row17503Orientation.signs 4 0x817387a187a3a381))).map Grid.toRows)
private def box17503_8_gram365_run0 : Option (Grid 11) := box17503_8_gram365_run0Rows.map Grid.ofRows
private theorem box17503_8_gram365_run0_eq : (box17503_8_gram363_right.bind (run row17503Orientation.signs 4 0x817387a187a3a381)) = box17503_8_gram365_run0 := by decide +kernel

private theorem box17503_8_gram365_run : box17503_8_gram363_right.bind (run row17503Orientation.signs 4 0x817387a187a3a381) = box17503_8_gram365_run0 :=
  box17503_8_gram365_run0_eq

def box17503_8_gram365 : Tree 11 := .close 4 0x817387a187a3a381
private theorem box17503_8_gram365_checked : box17503_8_gram365.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram363_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram365_run (by decide +kernel)

def box17503_8_gram363 : Tree 11 := .split 0 0x0 1 8 (124662301298082) box17503_8_gram364 box17503_8_gram365
private theorem box17503_8_gram363_checked : box17503_8_gram363.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram359_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram363_run box17503_8_gram363_left_eq box17503_8_gram363_right_eq box17503_8_gram364_checked box17503_8_gram365_checked

def box17503_8_gram359 : Tree 11 := .split 1 0xa371 8 10 (-71858036567558) box17503_8_gram360 box17503_8_gram363
private theorem box17503_8_gram359_checked : box17503_8_gram359.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram353_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram359_run box17503_8_gram359_left_eq box17503_8_gram359_right_eq box17503_8_gram360_checked box17503_8_gram363_checked

def box17503_8_gram353 : Tree 11 := .split 1 0x8031 1 10 (71858036567557) box17503_8_gram354 box17503_8_gram359
theorem box17503_8_gram353_checked : box17503_8_gram353.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram352_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram353_run box17503_8_gram353_left_eq box17503_8_gram353_right_eq box17503_8_gram354_checked box17503_8_gram359_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
