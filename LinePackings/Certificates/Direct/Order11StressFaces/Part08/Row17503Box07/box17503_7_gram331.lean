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
private theorem box17503_7_gram331_run : box17503_7_gram330_left.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram330_left :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram330_left

private def box17503_7_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram330_left 0 0 1 10 (70943010843551) false).map Grid.toRows)
private def box17503_7_gram331_left : Option (Grid 11) := box17503_7_gram331_leftRows.map Grid.ofRows
private theorem box17503_7_gram331_left_eq : splitChild? row17503Orientation.signs box17503_7_gram330_left 0 0 1 10 (70943010843551) false = box17503_7_gram331_left := by decide +kernel

private def box17503_7_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram330_left 0 0 1 10 (70943010843551) true).map Grid.toRows)
private def box17503_7_gram331_right : Option (Grid 11) := box17503_7_gram331_rightRows.map Grid.ofRows
private theorem box17503_7_gram331_right_eq : splitChild? row17503Orientation.signs box17503_7_gram330_left 0 0 1 10 (70943010843551) true = box17503_7_gram331_right := by decide +kernel

private theorem box17503_7_gram332_run : box17503_7_gram331_left.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram331_left :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram331_left

private def box17503_7_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram331_left 0 0 8 10 (-70943010843553) false).map Grid.toRows)
private def box17503_7_gram332_left : Option (Grid 11) := box17503_7_gram332_leftRows.map Grid.ofRows
private theorem box17503_7_gram332_left_eq : splitChild? row17503Orientation.signs box17503_7_gram331_left 0 0 8 10 (-70943010843553) false = box17503_7_gram332_left := by decide +kernel

private def box17503_7_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram331_left 0 0 8 10 (-70943010843553) true).map Grid.toRows)
private def box17503_7_gram332_right : Option (Grid 11) := box17503_7_gram332_rightRows.map Grid.ofRows
private theorem box17503_7_gram332_right_eq : splitChild? row17503Orientation.signs box17503_7_gram331_left 0 0 8 10 (-70943010843553) true = box17503_7_gram332_right := by decide +kernel

private def box17503_7_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram332_left.bind (run row17503Orientation.signs 3 0x71a887a3a381))).map Grid.toRows)
private def box17503_7_gram333_run0 : Option (Grid 11) := box17503_7_gram333_run0Rows.map Grid.ofRows
private theorem box17503_7_gram333_run0_eq : (box17503_7_gram332_left.bind (run row17503Orientation.signs 3 0x71a887a3a381)) = box17503_7_gram333_run0 := by decide +kernel

private theorem box17503_7_gram333_run : box17503_7_gram332_left.bind (run row17503Orientation.signs 3 0x71a887a3a381) = box17503_7_gram333_run0 :=
  box17503_7_gram333_run0_eq

private def box17503_7_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram333_run0 0 0 1 8 (123978338667382) false).map Grid.toRows)
private def box17503_7_gram333_left : Option (Grid 11) := box17503_7_gram333_leftRows.map Grid.ofRows
private theorem box17503_7_gram333_left_eq : splitChild? row17503Orientation.signs box17503_7_gram333_run0 0 0 1 8 (123978338667382) false = box17503_7_gram333_left := by decide +kernel

private def box17503_7_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram333_run0 0 0 1 8 (123978338667382) true).map Grid.toRows)
private def box17503_7_gram333_right : Option (Grid 11) := box17503_7_gram333_rightRows.map Grid.ofRows
private theorem box17503_7_gram333_right_eq : splitChild? row17503Orientation.signs box17503_7_gram333_run0 0 0 1 8 (123978338667382) true = box17503_7_gram333_right := by decide +kernel

private def box17503_7_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram333_left.bind (run row17503Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box17503_7_gram334_run0 : Option (Grid 11) := box17503_7_gram334_run0Rows.map Grid.ofRows
private theorem box17503_7_gram334_run0_eq : (box17503_7_gram333_left.bind (run row17503Orientation.signs 1 0x87a1)) = box17503_7_gram334_run0 := by decide +kernel

private theorem box17503_7_gram334_run : box17503_7_gram333_left.bind (run row17503Orientation.signs 1 0x87a1) = box17503_7_gram334_run0 :=
  box17503_7_gram334_run0_eq

def box17503_7_gram334 : Tree 11 := .close 1 0x87a1
private theorem box17503_7_gram334_checked : box17503_7_gram334.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram333_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram334_run (by decide +kernel)

private def box17503_7_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram333_right.bind (run row17503Orientation.signs 6 0xa871873171a881a787a3a381))).map Grid.toRows)
private def box17503_7_gram335_run0 : Option (Grid 11) := box17503_7_gram335_run0Rows.map Grid.ofRows
private theorem box17503_7_gram335_run0_eq : (box17503_7_gram333_right.bind (run row17503Orientation.signs 6 0xa871873171a881a787a3a381)) = box17503_7_gram335_run0 := by decide +kernel

private theorem box17503_7_gram335_run : box17503_7_gram333_right.bind (run row17503Orientation.signs 6 0xa871873171a881a787a3a381) = box17503_7_gram335_run0 :=
  box17503_7_gram335_run0_eq

def box17503_7_gram335 : Tree 11 := .close 6 0xa871873171a881a787a3a381
private theorem box17503_7_gram335_checked : box17503_7_gram335.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram333_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram335_run (by decide +kernel)

def box17503_7_gram333 : Tree 11 := .split 3 0x71a887a3a381 1 8 (123978338667382) box17503_7_gram334 box17503_7_gram335
private theorem box17503_7_gram333_checked : box17503_7_gram333.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram332_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram333_run box17503_7_gram333_left_eq box17503_7_gram333_right_eq box17503_7_gram334_checked box17503_7_gram335_checked

private def box17503_7_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram332_right.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_7_gram336_run0 : Option (Grid 11) := box17503_7_gram336_run0Rows.map Grid.ofRows
private theorem box17503_7_gram336_run0_eq : (box17503_7_gram332_right.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_7_gram336_run0 := by decide +kernel

private theorem box17503_7_gram336_run : box17503_7_gram332_right.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_7_gram336_run0 :=
  box17503_7_gram336_run0_eq

def box17503_7_gram336 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_7_gram336_checked : box17503_7_gram336.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram332_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram336_run (by decide +kernel)

def box17503_7_gram332 : Tree 11 := .split 0 0x0 8 10 (-70943010843553) box17503_7_gram333 box17503_7_gram336
private theorem box17503_7_gram332_checked : box17503_7_gram332.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram331_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram332_run box17503_7_gram332_left_eq box17503_7_gram332_right_eq box17503_7_gram333_checked box17503_7_gram336_checked

private def box17503_7_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram331_right.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_7_gram337_run0 : Option (Grid 11) := box17503_7_gram337_run0Rows.map Grid.ofRows
private theorem box17503_7_gram337_run0_eq : (box17503_7_gram331_right.bind (run row17503Orientation.signs 1 0xa371)) = box17503_7_gram337_run0 := by decide +kernel

private theorem box17503_7_gram337_run : box17503_7_gram331_right.bind (run row17503Orientation.signs 1 0xa371) = box17503_7_gram337_run0 :=
  box17503_7_gram337_run0_eq

private def box17503_7_gram337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram337_run0 0 0 8 10 (-70943010843553) false).map Grid.toRows)
private def box17503_7_gram337_left : Option (Grid 11) := box17503_7_gram337_leftRows.map Grid.ofRows
private theorem box17503_7_gram337_left_eq : splitChild? row17503Orientation.signs box17503_7_gram337_run0 0 0 8 10 (-70943010843553) false = box17503_7_gram337_left := by decide +kernel

private def box17503_7_gram337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram337_run0 0 0 8 10 (-70943010843553) true).map Grid.toRows)
private def box17503_7_gram337_right : Option (Grid 11) := box17503_7_gram337_rightRows.map Grid.ofRows
private theorem box17503_7_gram337_right_eq : splitChild? row17503Orientation.signs box17503_7_gram337_run0 0 0 8 10 (-70943010843553) true = box17503_7_gram337_right := by decide +kernel

private def box17503_7_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram337_left.bind (run row17503Orientation.signs 7 0xa04140814031438153a884a1a381))).map Grid.toRows)
private def box17503_7_gram338_run0 : Option (Grid 11) := box17503_7_gram338_run0Rows.map Grid.ofRows
private theorem box17503_7_gram338_run0_eq : (box17503_7_gram337_left.bind (run row17503Orientation.signs 7 0xa04140814031438153a884a1a381)) = box17503_7_gram338_run0 := by decide +kernel

private theorem box17503_7_gram338_run : box17503_7_gram337_left.bind (run row17503Orientation.signs 7 0xa04140814031438153a884a1a381) = box17503_7_gram338_run0 :=
  box17503_7_gram338_run0_eq

private def box17503_7_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram338_run0 0 0 1 8 (123978338667382) false).map Grid.toRows)
private def box17503_7_gram338_left : Option (Grid 11) := box17503_7_gram338_leftRows.map Grid.ofRows
private theorem box17503_7_gram338_left_eq : splitChild? row17503Orientation.signs box17503_7_gram338_run0 0 0 1 8 (123978338667382) false = box17503_7_gram338_left := by decide +kernel

private def box17503_7_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram338_run0 0 0 1 8 (123978338667382) true).map Grid.toRows)
private def box17503_7_gram338_right : Option (Grid 11) := box17503_7_gram338_rightRows.map Grid.ofRows
private theorem box17503_7_gram338_right_eq : splitChild? row17503Orientation.signs box17503_7_gram338_run0 0 0 1 8 (123978338667382) true = box17503_7_gram338_right := by decide +kernel

private def box17503_7_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram338_left.bind (run row17503Orientation.signs 5 0x87a1873171a887a3a381))).map Grid.toRows)
private def box17503_7_gram339_run0 : Option (Grid 11) := box17503_7_gram339_run0Rows.map Grid.ofRows
private theorem box17503_7_gram339_run0_eq : (box17503_7_gram338_left.bind (run row17503Orientation.signs 5 0x87a1873171a887a3a381)) = box17503_7_gram339_run0 := by decide +kernel

private theorem box17503_7_gram339_run : box17503_7_gram338_left.bind (run row17503Orientation.signs 5 0x87a1873171a887a3a381) = box17503_7_gram339_run0 :=
  box17503_7_gram339_run0_eq

def box17503_7_gram339 : Tree 11 := .close 5 0x87a1873171a887a3a381
private theorem box17503_7_gram339_checked : box17503_7_gram339.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram338_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram339_run (by decide +kernel)

private def box17503_7_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram338_right.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97475a174a19781748184a082a021a05187a087a285718387a182a14081a25151a887a3518384a1a381a0818031))).map Grid.toRows)
private def box17503_7_gram340_run0 : Option (Grid 11) := box17503_7_gram340_run0Rows.map Grid.ofRows
private theorem box17503_7_gram340_run0_eq : (box17503_7_gram338_right.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97475a174a19781748184a082a021a05187a087a285718387a182a14081a25151a887a3518384a1a381a0818031)) = box17503_7_gram340_run0 := by decide +kernel

private def box17503_7_gram340_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram340_run0.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97475a174a19781748184a082a021a05187a087a285718387a182a14081))).map Grid.toRows)
private def box17503_7_gram340_run8 : Option (Grid 11) := box17503_7_gram340_run8Rows.map Grid.ofRows
private theorem box17503_7_gram340_run8_eq : (box17503_7_gram340_run0.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97475a174a19781748184a082a021a05187a087a285718387a182a14081)) = box17503_7_gram340_run8 := by decide +kernel

private def box17503_7_gram340_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram340_run8.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97475a174a19781748184a082a0))).map Grid.toRows)
private def box17503_7_gram340_run16 : Option (Grid 11) := box17503_7_gram340_run16Rows.map Grid.ofRows
private theorem box17503_7_gram340_run16_eq : (box17503_7_gram340_run8.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97475a174a19781748184a082a0)) = box17503_7_gram340_run16 := by decide +kernel

private def box17503_7_gram340_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram340_run16.bind (run row17503Orientation.signs 4 0x21a99276a2857285))).map Grid.toRows)
private def box17503_7_gram340_run24 : Option (Grid 11) := box17503_7_gram340_run24Rows.map Grid.ofRows
private theorem box17503_7_gram340_run24_eq : (box17503_7_gram340_run16.bind (run row17503Orientation.signs 4 0x21a99276a2857285)) = box17503_7_gram340_run24 := by decide +kernel

private theorem box17503_7_gram340_run : box17503_7_gram338_right.bind (run row17503Orientation.signs 28 0x21a99276a28572859184a97475a174a19781748184a082a021a05187a087a285718387a182a14081a25151a887a3518384a1a381a0818031) = box17503_7_gram340_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x21a99276a28572859184a97475a174a19781748184a082a021a05187a087a285718387a182a14081a25151a887a3518384a1a381a0818031 box17503_7_gram340_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x21a99276a28572859184a97475a174a19781748184a082a021a05187a087a285718387a182a14081 box17503_7_gram340_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x21a99276a28572859184a97475a174a19781748184a082a0 box17503_7_gram340_run16_eq (box17503_7_gram340_run24_eq)))

def box17503_7_gram340 : Tree 11 := .close 28 0x21a99276a28572859184a97475a174a19781748184a082a021a05187a087a285718387a182a14081a25151a887a3518384a1a381a0818031
private theorem box17503_7_gram340_checked : box17503_7_gram340.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram338_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram340_run (by decide +kernel)

def box17503_7_gram338 : Tree 11 := .split 7 0xa04140814031438153a884a1a381 1 8 (123978338667382) box17503_7_gram339 box17503_7_gram340
private theorem box17503_7_gram338_checked : box17503_7_gram338.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram337_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram338_run box17503_7_gram338_left_eq box17503_7_gram338_right_eq box17503_7_gram339_checked box17503_7_gram340_checked

private theorem box17503_7_gram341_run : box17503_7_gram337_right.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram337_right :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram337_right

private def box17503_7_gram341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram337_right 0 0 1 8 (123978338667382) false).map Grid.toRows)
private def box17503_7_gram341_left : Option (Grid 11) := box17503_7_gram341_leftRows.map Grid.ofRows
private theorem box17503_7_gram341_left_eq : splitChild? row17503Orientation.signs box17503_7_gram337_right 0 0 1 8 (123978338667382) false = box17503_7_gram341_left := by decide +kernel

private def box17503_7_gram341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram337_right 0 0 1 8 (123978338667382) true).map Grid.toRows)
private def box17503_7_gram341_right : Option (Grid 11) := box17503_7_gram341_rightRows.map Grid.ofRows
private theorem box17503_7_gram341_right_eq : splitChild? row17503Orientation.signs box17503_7_gram337_right 0 0 1 8 (123978338667382) true = box17503_7_gram341_right := by decide +kernel

private def box17503_7_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram341_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_7_gram342_run0 : Option (Grid 11) := box17503_7_gram342_run0Rows.map Grid.ofRows
private theorem box17503_7_gram342_run0_eq : (box17503_7_gram341_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_7_gram342_run0 := by decide +kernel

private theorem box17503_7_gram342_run : box17503_7_gram341_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_7_gram342_run0 :=
  box17503_7_gram342_run0_eq

def box17503_7_gram342 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_7_gram342_checked : box17503_7_gram342.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram341_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram342_run (by decide +kernel)

private def box17503_7_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram341_right.bind (run row17503Orientation.signs 4 0x817387a187a3a381))).map Grid.toRows)
private def box17503_7_gram343_run0 : Option (Grid 11) := box17503_7_gram343_run0Rows.map Grid.ofRows
private theorem box17503_7_gram343_run0_eq : (box17503_7_gram341_right.bind (run row17503Orientation.signs 4 0x817387a187a3a381)) = box17503_7_gram343_run0 := by decide +kernel

private theorem box17503_7_gram343_run : box17503_7_gram341_right.bind (run row17503Orientation.signs 4 0x817387a187a3a381) = box17503_7_gram343_run0 :=
  box17503_7_gram343_run0_eq

def box17503_7_gram343 : Tree 11 := .close 4 0x817387a187a3a381
private theorem box17503_7_gram343_checked : box17503_7_gram343.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram341_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram343_run (by decide +kernel)

def box17503_7_gram341 : Tree 11 := .split 0 0x0 1 8 (123978338667382) box17503_7_gram342 box17503_7_gram343
private theorem box17503_7_gram341_checked : box17503_7_gram341.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram337_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram341_run box17503_7_gram341_left_eq box17503_7_gram341_right_eq box17503_7_gram342_checked box17503_7_gram343_checked

def box17503_7_gram337 : Tree 11 := .split 1 0xa371 8 10 (-70943010843553) box17503_7_gram338 box17503_7_gram341
private theorem box17503_7_gram337_checked : box17503_7_gram337.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram331_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram337_run box17503_7_gram337_left_eq box17503_7_gram337_right_eq box17503_7_gram338_checked box17503_7_gram341_checked

def box17503_7_gram331 : Tree 11 := .split 0 0x0 1 10 (70943010843551) box17503_7_gram332 box17503_7_gram337
theorem box17503_7_gram331_checked : box17503_7_gram331.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram330_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram331_run box17503_7_gram331_left_eq box17503_7_gram331_right_eq box17503_7_gram332_checked box17503_7_gram337_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
