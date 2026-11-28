module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

/-! # Gram checks for row 17503 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_6_gram972_run : box17503_6_gram971_left.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram971_left :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram971_left

private def box17503_6_gram972_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram971_left 0 0 1 10 (120908491555488) false).map Grid.toRows)
private def box17503_6_gram972_left : Option (Grid 11) := box17503_6_gram972_leftRows.map Grid.ofRows
private theorem box17503_6_gram972_left_eq : splitChild? row17503Orientation.signs box17503_6_gram971_left 0 0 1 10 (120908491555488) false = box17503_6_gram972_left := by decide +kernel

private def box17503_6_gram972_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram971_left 0 0 1 10 (120908491555488) true).map Grid.toRows)
private def box17503_6_gram972_right : Option (Grid 11) := box17503_6_gram972_rightRows.map Grid.ofRows
private theorem box17503_6_gram972_right_eq : splitChild? row17503Orientation.signs box17503_6_gram971_left 0 0 1 10 (120908491555488) true = box17503_6_gram972_right := by decide +kernel

private theorem box17503_6_gram973_run : box17503_6_gram972_left.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram972_left :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram972_left

private def box17503_6_gram973_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram972_left 0 0 8 10 (-19150761106381) false).map Grid.toRows)
private def box17503_6_gram973_left : Option (Grid 11) := box17503_6_gram973_leftRows.map Grid.ofRows
private theorem box17503_6_gram973_left_eq : splitChild? row17503Orientation.signs box17503_6_gram972_left 0 0 8 10 (-19150761106381) false = box17503_6_gram973_left := by decide +kernel

private def box17503_6_gram973_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram972_left 0 0 8 10 (-19150761106381) true).map Grid.toRows)
private def box17503_6_gram973_right : Option (Grid 11) := box17503_6_gram973_rightRows.map Grid.ofRows
private theorem box17503_6_gram973_right_eq : splitChild? row17503Orientation.signs box17503_6_gram972_left 0 0 8 10 (-19150761106381) true = box17503_6_gram973_right := by decide +kernel

private theorem box17503_6_gram974_run : box17503_6_gram973_left.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram973_left :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram973_left

private def box17503_6_gram974_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram973_left 0 0 1 8 (123295766157314) false).map Grid.toRows)
private def box17503_6_gram974_left : Option (Grid 11) := box17503_6_gram974_leftRows.map Grid.ofRows
private theorem box17503_6_gram974_left_eq : splitChild? row17503Orientation.signs box17503_6_gram973_left 0 0 1 8 (123295766157314) false = box17503_6_gram974_left := by decide +kernel

private def box17503_6_gram974_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram973_left 0 0 1 8 (123295766157314) true).map Grid.toRows)
private def box17503_6_gram974_right : Option (Grid 11) := box17503_6_gram974_rightRows.map Grid.ofRows
private theorem box17503_6_gram974_right_eq : splitChild? row17503Orientation.signs box17503_6_gram973_left 0 0 1 8 (123295766157314) true = box17503_6_gram974_right := by decide +kernel

private def box17503_6_gram975_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram974_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_6_gram975_run0 : Option (Grid 11) := box17503_6_gram975_run0Rows.map Grid.ofRows
private theorem box17503_6_gram975_run0_eq : (box17503_6_gram974_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_6_gram975_run0 := by decide +kernel

private theorem box17503_6_gram975_run : box17503_6_gram974_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_6_gram975_run0 :=
  box17503_6_gram975_run0_eq

def box17503_6_gram975 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_6_gram975_checked : box17503_6_gram975.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram974_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram975_run (by decide +kernel)

private def box17503_6_gram976_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram974_right.bind (run row17503Orientation.signs 2 0x87a3a381))).map Grid.toRows)
private def box17503_6_gram976_run0 : Option (Grid 11) := box17503_6_gram976_run0Rows.map Grid.ofRows
private theorem box17503_6_gram976_run0_eq : (box17503_6_gram974_right.bind (run row17503Orientation.signs 2 0x87a3a381)) = box17503_6_gram976_run0 := by decide +kernel

private theorem box17503_6_gram976_run : box17503_6_gram974_right.bind (run row17503Orientation.signs 2 0x87a3a381) = box17503_6_gram976_run0 :=
  box17503_6_gram976_run0_eq

private def box17503_6_gram976_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram976_run0 0 0 1 10 (108188775249349) false).map Grid.toRows)
private def box17503_6_gram976_left : Option (Grid 11) := box17503_6_gram976_leftRows.map Grid.ofRows
private theorem box17503_6_gram976_left_eq : splitChild? row17503Orientation.signs box17503_6_gram976_run0 0 0 1 10 (108188775249349) false = box17503_6_gram976_left := by decide +kernel

private def box17503_6_gram976_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram976_run0 0 0 1 10 (108188775249349) true).map Grid.toRows)
private def box17503_6_gram976_right : Option (Grid 11) := box17503_6_gram976_rightRows.map Grid.ofRows
private theorem box17503_6_gram976_right_eq : splitChild? row17503Orientation.signs box17503_6_gram976_run0 0 0 1 10 (108188775249349) true = box17503_6_gram976_right := by decide +kernel

private def box17503_6_gram977_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram976_left.bind (run row17503Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box17503_6_gram977_run0 : Option (Grid 11) := box17503_6_gram977_run0Rows.map Grid.ofRows
private theorem box17503_6_gram977_run0_eq : (box17503_6_gram976_left.bind (run row17503Orientation.signs 1 0x87a1)) = box17503_6_gram977_run0 := by decide +kernel

private theorem box17503_6_gram977_run : box17503_6_gram976_left.bind (run row17503Orientation.signs 1 0x87a1) = box17503_6_gram977_run0 :=
  box17503_6_gram977_run0_eq

def box17503_6_gram977 : Tree 11 := .close 1 0x87a1
private theorem box17503_6_gram977_checked : box17503_6_gram977.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram976_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram977_run (by decide +kernel)

private def box17503_6_gram978_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram976_right.bind (run row17503Orientation.signs 2 0x817387a1))).map Grid.toRows)
private def box17503_6_gram978_run0 : Option (Grid 11) := box17503_6_gram978_run0Rows.map Grid.ofRows
private theorem box17503_6_gram978_run0_eq : (box17503_6_gram976_right.bind (run row17503Orientation.signs 2 0x817387a1)) = box17503_6_gram978_run0 := by decide +kernel

private theorem box17503_6_gram978_run : box17503_6_gram976_right.bind (run row17503Orientation.signs 2 0x817387a1) = box17503_6_gram978_run0 :=
  box17503_6_gram978_run0_eq

def box17503_6_gram978 : Tree 11 := .close 2 0x817387a1
private theorem box17503_6_gram978_checked : box17503_6_gram978.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram976_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram978_run (by decide +kernel)

def box17503_6_gram976 : Tree 11 := .split 2 0x87a3a381 1 10 (108188775249349) box17503_6_gram977 box17503_6_gram978
private theorem box17503_6_gram976_checked : box17503_6_gram976.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram974_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram976_run box17503_6_gram976_left_eq box17503_6_gram976_right_eq box17503_6_gram977_checked box17503_6_gram978_checked

def box17503_6_gram974 : Tree 11 := .split 0 0x0 1 8 (123295766157314) box17503_6_gram975 box17503_6_gram976
private theorem box17503_6_gram974_checked : box17503_6_gram974.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram973_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram974_run box17503_6_gram974_left_eq box17503_6_gram974_right_eq box17503_6_gram975_checked box17503_6_gram976_checked

private def box17503_6_gram979_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram973_right.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_6_gram979_run0 : Option (Grid 11) := box17503_6_gram979_run0Rows.map Grid.ofRows
private theorem box17503_6_gram979_run0_eq : (box17503_6_gram973_right.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_6_gram979_run0 := by decide +kernel

private theorem box17503_6_gram979_run : box17503_6_gram973_right.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_6_gram979_run0 :=
  box17503_6_gram979_run0_eq

def box17503_6_gram979 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_6_gram979_checked : box17503_6_gram979.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram973_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram979_run (by decide +kernel)

def box17503_6_gram973 : Tree 11 := .split 0 0x0 8 10 (-19150761106381) box17503_6_gram974 box17503_6_gram979
private theorem box17503_6_gram973_checked : box17503_6_gram973.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram972_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram973_run box17503_6_gram973_left_eq box17503_6_gram973_right_eq box17503_6_gram974_checked box17503_6_gram979_checked

private def box17503_6_gram980_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram972_right.bind (run row17503Orientation.signs 2 0x51a4a041))).map Grid.toRows)
private def box17503_6_gram980_run0 : Option (Grid 11) := box17503_6_gram980_run0Rows.map Grid.ofRows
private theorem box17503_6_gram980_run0_eq : (box17503_6_gram972_right.bind (run row17503Orientation.signs 2 0x51a4a041)) = box17503_6_gram980_run0 := by decide +kernel

private theorem box17503_6_gram980_run : box17503_6_gram972_right.bind (run row17503Orientation.signs 2 0x51a4a041) = box17503_6_gram980_run0 :=
  box17503_6_gram980_run0_eq

private def box17503_6_gram980_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram980_run0 0 0 8 10 (-19150761106381) false).map Grid.toRows)
private def box17503_6_gram980_left : Option (Grid 11) := box17503_6_gram980_leftRows.map Grid.ofRows
private theorem box17503_6_gram980_left_eq : splitChild? row17503Orientation.signs box17503_6_gram980_run0 0 0 8 10 (-19150761106381) false = box17503_6_gram980_left := by decide +kernel

private def box17503_6_gram980_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram980_run0 0 0 8 10 (-19150761106381) true).map Grid.toRows)
private def box17503_6_gram980_right : Option (Grid 11) := box17503_6_gram980_rightRows.map Grid.ofRows
private theorem box17503_6_gram980_right_eq : splitChild? row17503Orientation.signs box17503_6_gram980_run0 0 0 8 10 (-19150761106381) true = box17503_6_gram980_right := by decide +kernel

private def box17503_6_gram981_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram980_left.bind (run row17503Orientation.signs 2 0x918484a1))).map Grid.toRows)
private def box17503_6_gram981_run0 : Option (Grid 11) := box17503_6_gram981_run0Rows.map Grid.ofRows
private theorem box17503_6_gram981_run0_eq : (box17503_6_gram980_left.bind (run row17503Orientation.signs 2 0x918484a1)) = box17503_6_gram981_run0 := by decide +kernel

private theorem box17503_6_gram981_run : box17503_6_gram980_left.bind (run row17503Orientation.signs 2 0x918484a1) = box17503_6_gram981_run0 :=
  box17503_6_gram981_run0_eq

private def box17503_6_gram981_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram981_run0 0 0 1 8 (123295766157314) false).map Grid.toRows)
private def box17503_6_gram981_left : Option (Grid 11) := box17503_6_gram981_leftRows.map Grid.ofRows
private theorem box17503_6_gram981_left_eq : splitChild? row17503Orientation.signs box17503_6_gram981_run0 0 0 1 8 (123295766157314) false = box17503_6_gram981_left := by decide +kernel

private def box17503_6_gram981_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram981_run0 0 0 1 8 (123295766157314) true).map Grid.toRows)
private def box17503_6_gram981_right : Option (Grid 11) := box17503_6_gram981_rightRows.map Grid.ofRows
private theorem box17503_6_gram981_right_eq : splitChild? row17503Orientation.signs box17503_6_gram981_run0 0 0 1 8 (123295766157314) true = box17503_6_gram981_right := by decide +kernel

private def box17503_6_gram982_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram981_left.bind (run row17503Orientation.signs 8 0x60736392609293819231903191802130321021a870a8a28587a39052a341923182a032a0958021304310321021a8a285938143819081904184a082a0a380a25050a891a440a1a981a0818031))).map Grid.toRows)
private def box17503_6_gram982_run0 : Option (Grid 11) := box17503_6_gram982_run0Rows.map Grid.ofRows
private theorem box17503_6_gram982_run0_eq : (box17503_6_gram981_left.bind (run row17503Orientation.signs 8 0x60736392609293819231903191802130321021a870a8a28587a39052a341923182a032a0958021304310321021a8a285938143819081904184a082a0a380a25050a891a440a1a981a0818031)) = box17503_6_gram982_run0 := by decide +kernel

private def box17503_6_gram982_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram982_run0.bind (run row17503Orientation.signs 8 0x60736392609293819231903191802130321021a870a8a28587a39052a341923182a032a0958021304310321021a8a285938143819081904184a082a0))).map Grid.toRows)
private def box17503_6_gram982_run8 : Option (Grid 11) := box17503_6_gram982_run8Rows.map Grid.ofRows
private theorem box17503_6_gram982_run8_eq : (box17503_6_gram982_run0.bind (run row17503Orientation.signs 8 0x60736392609293819231903191802130321021a870a8a28587a39052a341923182a032a0958021304310321021a8a285938143819081904184a082a0)) = box17503_6_gram982_run8 := by decide +kernel

private def box17503_6_gram982_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram982_run8.bind (run row17503Orientation.signs 8 0x60736392609293819231903191802130321021a870a8a28587a39052a341923182a032a09580213043103210))).map Grid.toRows)
private def box17503_6_gram982_run16 : Option (Grid 11) := box17503_6_gram982_run16Rows.map Grid.ofRows
private theorem box17503_6_gram982_run16_eq : (box17503_6_gram982_run8.bind (run row17503Orientation.signs 8 0x60736392609293819231903191802130321021a870a8a28587a39052a341923182a032a09580213043103210)) = box17503_6_gram982_run16 := by decide +kernel

private def box17503_6_gram982_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram982_run16.bind (run row17503Orientation.signs 8 0x60736392609293819231903191802130321021a870a8a28587a39052))).map Grid.toRows)
private def box17503_6_gram982_run24 : Option (Grid 11) := box17503_6_gram982_run24Rows.map Grid.ofRows
private theorem box17503_6_gram982_run24_eq : (box17503_6_gram982_run16.bind (run row17503Orientation.signs 8 0x60736392609293819231903191802130321021a870a8a28587a39052)) = box17503_6_gram982_run24 := by decide +kernel

private def box17503_6_gram982_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram982_run24.bind (run row17503Orientation.signs 6 0x607363926092938192319031))).map Grid.toRows)
private def box17503_6_gram982_run32 : Option (Grid 11) := box17503_6_gram982_run32Rows.map Grid.ofRows
private theorem box17503_6_gram982_run32_eq : (box17503_6_gram982_run24.bind (run row17503Orientation.signs 6 0x607363926092938192319031)) = box17503_6_gram982_run32 := by decide +kernel

private theorem box17503_6_gram982_run : box17503_6_gram981_left.bind (run row17503Orientation.signs 38 0x60736392609293819231903191802130321021a870a8a28587a39052a341923182a032a0958021304310321021a8a285938143819081904184a082a0a380a25050a891a440a1a981a0818031) = box17503_6_gram982_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x60736392609293819231903191802130321021a870a8a28587a39052a341923182a032a0958021304310321021a8a285938143819081904184a082a0a380a25050a891a440a1a981a0818031 box17503_6_gram982_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x60736392609293819231903191802130321021a870a8a28587a39052a341923182a032a0958021304310321021a8a285938143819081904184a082a0 box17503_6_gram982_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x60736392609293819231903191802130321021a870a8a28587a39052a341923182a032a09580213043103210 box17503_6_gram982_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x60736392609293819231903191802130321021a870a8a28587a39052 box17503_6_gram982_run24_eq (box17503_6_gram982_run32_eq))))

def box17503_6_gram982 : Tree 11 := .close 38 0x60736392609293819231903191802130321021a870a8a28587a39052a341923182a032a0958021304310321021a8a285938143819081904184a082a0a380a25050a891a440a1a981a0818031
private theorem box17503_6_gram982_checked : box17503_6_gram982.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram981_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram982_run (by decide +kernel)

private def box17503_6_gram983_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram981_right.bind (run row17503Orientation.signs 2 0xa0818031))).map Grid.toRows)
private def box17503_6_gram983_run0 : Option (Grid 11) := box17503_6_gram983_run0Rows.map Grid.ofRows
private theorem box17503_6_gram983_run0_eq : (box17503_6_gram981_right.bind (run row17503Orientation.signs 2 0xa0818031)) = box17503_6_gram983_run0 := by decide +kernel

private theorem box17503_6_gram983_run : box17503_6_gram981_right.bind (run row17503Orientation.signs 2 0xa0818031) = box17503_6_gram983_run0 :=
  box17503_6_gram983_run0_eq

private def box17503_6_gram983_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram983_run0 0 0 1 10 (133628207861626) false).map Grid.toRows)
private def box17503_6_gram983_left : Option (Grid 11) := box17503_6_gram983_leftRows.map Grid.ofRows
private theorem box17503_6_gram983_left_eq : splitChild? row17503Orientation.signs box17503_6_gram983_run0 0 0 1 10 (133628207861626) false = box17503_6_gram983_left := by decide +kernel

private def box17503_6_gram983_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram983_run0 0 0 1 10 (133628207861626) true).map Grid.toRows)
private def box17503_6_gram983_right : Option (Grid 11) := box17503_6_gram983_rightRows.map Grid.ofRows
private theorem box17503_6_gram983_right_eq : splitChild? row17503Orientation.signs box17503_6_gram983_run0 0 0 1 10 (133628207861626) true = box17503_6_gram983_right := by decide +kernel

private def box17503_6_gram984_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram983_left.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a174a19781748184a082a075a8a087718387a1a25151a887a340a1a381a081))).map Grid.toRows)
private def box17503_6_gram984_run0 : Option (Grid 11) := box17503_6_gram984_run0Rows.map Grid.ofRows
private theorem box17503_6_gram984_run0_eq : (box17503_6_gram983_left.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a174a19781748184a082a075a8a087718387a1a25151a887a340a1a381a081)) = box17503_6_gram984_run0 := by decide +kernel

private def box17503_6_gram984_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram984_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a174a19781748184a082a075a8a087))).map Grid.toRows)
private def box17503_6_gram984_run8 : Option (Grid 11) := box17503_6_gram984_run8Rows.map Grid.ofRows
private theorem box17503_6_gram984_run8_eq : (box17503_6_gram984_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a174a19781748184a082a075a8a087)) = box17503_6_gram984_run8 := by decide +kernel

private def box17503_6_gram984_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram984_run8.bind (run row17503Orientation.signs 7 0xa21021a99276a28572859184a974))).map Grid.toRows)
private def box17503_6_gram984_run16 : Option (Grid 11) := box17503_6_gram984_run16Rows.map Grid.ofRows
private theorem box17503_6_gram984_run16_eq : (box17503_6_gram984_run8.bind (run row17503Orientation.signs 7 0xa21021a99276a28572859184a974)) = box17503_6_gram984_run16 := by decide +kernel

private theorem box17503_6_gram984_run : box17503_6_gram983_left.bind (run row17503Orientation.signs 23 0xa21021a99276a28572859184a97475a174a19781748184a082a075a8a087718387a1a25151a887a340a1a381a081) = box17503_6_gram984_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa21021a99276a28572859184a97475a174a19781748184a082a075a8a087718387a1a25151a887a340a1a381a081 box17503_6_gram984_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa21021a99276a28572859184a97475a174a19781748184a082a075a8a087 box17503_6_gram984_run8_eq (box17503_6_gram984_run16_eq))

def box17503_6_gram984 : Tree 11 := .close 23 0xa21021a99276a28572859184a97475a174a19781748184a082a075a8a087718387a1a25151a887a340a1a381a081
private theorem box17503_6_gram984_checked : box17503_6_gram984.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram983_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram984_run (by decide +kernel)

private def box17503_6_gram985_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram983_right.bind (run row17503Orientation.signs 8 0x934242a132919381a27172619231213061203210429861987296a28591a421a4a9828652923182a021a032404298a285923182a042a021a032a8a28582a0a285938182a091844381a25184a051a851a440a1a381a041))).map Grid.toRows)
private def box17503_6_gram985_run0 : Option (Grid 11) := box17503_6_gram985_run0Rows.map Grid.ofRows
private theorem box17503_6_gram985_run0_eq : (box17503_6_gram983_right.bind (run row17503Orientation.signs 8 0x934242a132919381a27172619231213061203210429861987296a28591a421a4a9828652923182a021a032404298a285923182a042a021a032a8a28582a0a285938182a091844381a25184a051a851a440a1a381a041)) = box17503_6_gram985_run0 := by decide +kernel

private def box17503_6_gram985_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram985_run0.bind (run row17503Orientation.signs 8 0x934242a132919381a27172619231213061203210429861987296a28591a421a4a9828652923182a021a032404298a285923182a042a021a032a8a28582a0a285938182a09184))).map Grid.toRows)
private def box17503_6_gram985_run8 : Option (Grid 11) := box17503_6_gram985_run8Rows.map Grid.ofRows
private theorem box17503_6_gram985_run8_eq : (box17503_6_gram985_run0.bind (run row17503Orientation.signs 8 0x934242a132919381a27172619231213061203210429861987296a28591a421a4a9828652923182a021a032404298a285923182a042a021a032a8a28582a0a285938182a09184)) = box17503_6_gram985_run8 := by decide +kernel

private def box17503_6_gram985_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram985_run8.bind (run row17503Orientation.signs 8 0x934242a132919381a27172619231213061203210429861987296a28591a421a4a9828652923182a021a032404298a285923182a042a0))).map Grid.toRows)
private def box17503_6_gram985_run16 : Option (Grid 11) := box17503_6_gram985_run16Rows.map Grid.ofRows
private theorem box17503_6_gram985_run16_eq : (box17503_6_gram985_run8.bind (run row17503Orientation.signs 8 0x934242a132919381a27172619231213061203210429861987296a28591a421a4a9828652923182a021a032404298a285923182a042a0)) = box17503_6_gram985_run16 := by decide +kernel

private def box17503_6_gram985_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram985_run16.bind (run row17503Orientation.signs 8 0x934242a132919381a27172619231213061203210429861987296a28591a421a4a98286529231))).map Grid.toRows)
private def box17503_6_gram985_run24 : Option (Grid 11) := box17503_6_gram985_run24Rows.map Grid.ofRows
private theorem box17503_6_gram985_run24_eq : (box17503_6_gram985_run16.bind (run row17503Orientation.signs 8 0x934242a132919381a27172619231213061203210429861987296a28591a421a4a98286529231)) = box17503_6_gram985_run24 := by decide +kernel

private def box17503_6_gram985_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram985_run24.bind (run row17503Orientation.signs 8 0x934242a132919381a271726192312130612032104298))).map Grid.toRows)
private def box17503_6_gram985_run32 : Option (Grid 11) := box17503_6_gram985_run32Rows.map Grid.ofRows
private theorem box17503_6_gram985_run32_eq : (box17503_6_gram985_run24.bind (run row17503Orientation.signs 8 0x934242a132919381a271726192312130612032104298)) = box17503_6_gram985_run32 := by decide +kernel

private def box17503_6_gram985_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram985_run32.bind (run row17503Orientation.signs 3 0x934242a13291))).map Grid.toRows)
private def box17503_6_gram985_run40 : Option (Grid 11) := box17503_6_gram985_run40Rows.map Grid.ofRows
private theorem box17503_6_gram985_run40_eq : (box17503_6_gram985_run32.bind (run row17503Orientation.signs 3 0x934242a13291)) = box17503_6_gram985_run40 := by decide +kernel

private theorem box17503_6_gram985_run : box17503_6_gram983_right.bind (run row17503Orientation.signs 43 0x934242a132919381a27172619231213061203210429861987296a28591a421a4a9828652923182a021a032404298a285923182a042a021a032a8a28582a0a285938182a091844381a25184a051a851a440a1a381a041) = box17503_6_gram985_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x934242a132919381a27172619231213061203210429861987296a28591a421a4a9828652923182a021a032404298a285923182a042a021a032a8a28582a0a285938182a091844381a25184a051a851a440a1a381a041 box17503_6_gram985_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x934242a132919381a27172619231213061203210429861987296a28591a421a4a9828652923182a021a032404298a285923182a042a021a032a8a28582a0a285938182a09184 box17503_6_gram985_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x934242a132919381a27172619231213061203210429861987296a28591a421a4a9828652923182a021a032404298a285923182a042a0 box17503_6_gram985_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x934242a132919381a27172619231213061203210429861987296a28591a421a4a98286529231 box17503_6_gram985_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x934242a132919381a271726192312130612032104298 box17503_6_gram985_run32_eq (box17503_6_gram985_run40_eq)))))

def box17503_6_gram985 : Tree 11 := .close 43 0x934242a132919381a27172619231213061203210429861987296a28591a421a4a9828652923182a021a032404298a285923182a042a021a032a8a28582a0a285938182a091844381a25184a051a851a440a1a381a041
private theorem box17503_6_gram985_checked : box17503_6_gram985.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram983_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram985_run (by decide +kernel)

def box17503_6_gram983 : Tree 11 := .split 2 0xa0818031 1 10 (133628207861626) box17503_6_gram984 box17503_6_gram985
private theorem box17503_6_gram983_checked : box17503_6_gram983.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram981_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram983_run box17503_6_gram983_left_eq box17503_6_gram983_right_eq box17503_6_gram984_checked box17503_6_gram985_checked

def box17503_6_gram981 : Tree 11 := .split 2 0x918484a1 1 8 (123295766157314) box17503_6_gram982 box17503_6_gram983
private theorem box17503_6_gram981_checked : box17503_6_gram981.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram980_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram981_run box17503_6_gram981_left_eq box17503_6_gram981_right_eq box17503_6_gram982_checked box17503_6_gram983_checked

private def box17503_6_gram986_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram980_right.bind (run row17503Orientation.signs 3 0x40a1a081a083))).map Grid.toRows)
private def box17503_6_gram986_run0 : Option (Grid 11) := box17503_6_gram986_run0Rows.map Grid.ofRows
private theorem box17503_6_gram986_run0_eq : (box17503_6_gram980_right.bind (run row17503Orientation.signs 3 0x40a1a081a083)) = box17503_6_gram986_run0 := by decide +kernel

private theorem box17503_6_gram986_run : box17503_6_gram980_right.bind (run row17503Orientation.signs 3 0x40a1a081a083) = box17503_6_gram986_run0 :=
  box17503_6_gram986_run0_eq

private def box17503_6_gram986_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram986_run0 0 0 1 8 (123295766157314) false).map Grid.toRows)
private def box17503_6_gram986_left : Option (Grid 11) := box17503_6_gram986_leftRows.map Grid.ofRows
private theorem box17503_6_gram986_left_eq : splitChild? row17503Orientation.signs box17503_6_gram986_run0 0 0 1 8 (123295766157314) false = box17503_6_gram986_left := by decide +kernel

private def box17503_6_gram986_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram986_run0 0 0 1 8 (123295766157314) true).map Grid.toRows)
private def box17503_6_gram986_right : Option (Grid 11) := box17503_6_gram986_rightRows.map Grid.ofRows
private theorem box17503_6_gram986_right_eq : splitChild? row17503Orientation.signs box17503_6_gram986_run0 0 0 1 8 (123295766157314) true = box17503_6_gram986_right := by decide +kernel

private def box17503_6_gram987_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram986_left.bind (run row17503Orientation.signs 8 0x87a1a871873171a887a3a380a310a08187318031))).map Grid.toRows)
private def box17503_6_gram987_run0 : Option (Grid 11) := box17503_6_gram987_run0Rows.map Grid.ofRows
private theorem box17503_6_gram987_run0_eq : (box17503_6_gram986_left.bind (run row17503Orientation.signs 8 0x87a1a871873171a887a3a380a310a08187318031)) = box17503_6_gram987_run0 := by decide +kernel

private def box17503_6_gram987_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram987_run0.bind (run row17503Orientation.signs 2 0x87a1a871))).map Grid.toRows)
private def box17503_6_gram987_run8 : Option (Grid 11) := box17503_6_gram987_run8Rows.map Grid.ofRows
private theorem box17503_6_gram987_run8_eq : (box17503_6_gram987_run0.bind (run row17503Orientation.signs 2 0x87a1a871)) = box17503_6_gram987_run8 := by decide +kernel

private theorem box17503_6_gram987_run : box17503_6_gram986_left.bind (run row17503Orientation.signs 10 0x87a1a871873171a887a3a380a310a08187318031) = box17503_6_gram987_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x87a1a871873171a887a3a380a310a08187318031 box17503_6_gram987_run0_eq (box17503_6_gram987_run8_eq)

def box17503_6_gram987 : Tree 11 := .close 10 0x87a1a871873171a887a3a380a310a08187318031
private theorem box17503_6_gram987_checked : box17503_6_gram987.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram986_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram987_run (by decide +kernel)

private def box17503_6_gram988_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram986_right.bind (run row17503Orientation.signs 8 0x439887a3a341403184a043104398403184a043104398403184a043104398403184a043104398403184a043104398403184a043104398403184a0431043819031403184a0431093814381403184a0431091844031438184a0a380a0814081803184a0))).map Grid.toRows)
private def box17503_6_gram988_run0 : Option (Grid 11) := box17503_6_gram988_run0Rows.map Grid.ofRows
private theorem box17503_6_gram988_run0_eq : (box17503_6_gram986_right.bind (run row17503Orientation.signs 8 0x439887a3a341403184a043104398403184a043104398403184a043104398403184a043104398403184a043104398403184a043104398403184a0431043819031403184a0431093814381403184a0431091844031438184a0a380a0814081803184a0)) = box17503_6_gram988_run0 := by decide +kernel

private def box17503_6_gram988_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram988_run0.bind (run row17503Orientation.signs 8 0x439887a3a341403184a043104398403184a043104398403184a043104398403184a043104398403184a043104398403184a043104398403184a0431043819031403184a0431093814381403184a043109184))).map Grid.toRows)
private def box17503_6_gram988_run8 : Option (Grid 11) := box17503_6_gram988_run8Rows.map Grid.ofRows
private theorem box17503_6_gram988_run8_eq : (box17503_6_gram988_run0.bind (run row17503Orientation.signs 8 0x439887a3a341403184a043104398403184a043104398403184a043104398403184a043104398403184a043104398403184a043104398403184a0431043819031403184a0431093814381403184a043109184)) = box17503_6_gram988_run8 := by decide +kernel

private def box17503_6_gram988_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram988_run8.bind (run row17503Orientation.signs 8 0x439887a3a341403184a043104398403184a043104398403184a043104398403184a043104398403184a043104398403184a043104398403184a04310438190314031))).map Grid.toRows)
private def box17503_6_gram988_run16 : Option (Grid 11) := box17503_6_gram988_run16Rows.map Grid.ofRows
private theorem box17503_6_gram988_run16_eq : (box17503_6_gram988_run8.bind (run row17503Orientation.signs 8 0x439887a3a341403184a043104398403184a043104398403184a043104398403184a043104398403184a043104398403184a043104398403184a04310438190314031)) = box17503_6_gram988_run16 := by decide +kernel

private def box17503_6_gram988_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram988_run16.bind (run row17503Orientation.signs 8 0x439887a3a341403184a043104398403184a043104398403184a043104398403184a043104398403184a043104398403184a0))).map Grid.toRows)
private def box17503_6_gram988_run24 : Option (Grid 11) := box17503_6_gram988_run24Rows.map Grid.ofRows
private theorem box17503_6_gram988_run24_eq : (box17503_6_gram988_run16.bind (run row17503Orientation.signs 8 0x439887a3a341403184a043104398403184a043104398403184a043104398403184a043104398403184a043104398403184a0)) = box17503_6_gram988_run24 := by decide +kernel

private def box17503_6_gram988_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram988_run24.bind (run row17503Orientation.signs 8 0x439887a3a341403184a043104398403184a043104398403184a043104398403184a0))).map Grid.toRows)
private def box17503_6_gram988_run32 : Option (Grid 11) := box17503_6_gram988_run32Rows.map Grid.ofRows
private theorem box17503_6_gram988_run32_eq : (box17503_6_gram988_run24.bind (run row17503Orientation.signs 8 0x439887a3a341403184a043104398403184a043104398403184a043104398403184a0)) = box17503_6_gram988_run32 := by decide +kernel

private def box17503_6_gram988_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram988_run32.bind (run row17503Orientation.signs 8 0x439887a3a341403184a043104398403184a0))).map Grid.toRows)
private def box17503_6_gram988_run40 : Option (Grid 11) := box17503_6_gram988_run40Rows.map Grid.ofRows
private theorem box17503_6_gram988_run40_eq : (box17503_6_gram988_run32.bind (run row17503Orientation.signs 8 0x439887a3a341403184a043104398403184a0)) = box17503_6_gram988_run40 := by decide +kernel

private def box17503_6_gram988_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram988_run40.bind (run row17503Orientation.signs 1 0x4398))).map Grid.toRows)
private def box17503_6_gram988_run48 : Option (Grid 11) := box17503_6_gram988_run48Rows.map Grid.ofRows
private theorem box17503_6_gram988_run48_eq : (box17503_6_gram988_run40.bind (run row17503Orientation.signs 1 0x4398)) = box17503_6_gram988_run48 := by decide +kernel

private theorem box17503_6_gram988_run : box17503_6_gram986_right.bind (run row17503Orientation.signs 49 0x439887a3a341403184a043104398403184a043104398403184a043104398403184a043104398403184a043104398403184a043104398403184a0431043819031403184a0431093814381403184a0431091844031438184a0a380a0814081803184a0) = box17503_6_gram988_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x439887a3a341403184a043104398403184a043104398403184a043104398403184a043104398403184a043104398403184a043104398403184a0431043819031403184a0431093814381403184a0431091844031438184a0a380a0814081803184a0 box17503_6_gram988_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x439887a3a341403184a043104398403184a043104398403184a043104398403184a043104398403184a043104398403184a043104398403184a0431043819031403184a0431093814381403184a043109184 box17503_6_gram988_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x439887a3a341403184a043104398403184a043104398403184a043104398403184a043104398403184a043104398403184a043104398403184a04310438190314031 box17503_6_gram988_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x439887a3a341403184a043104398403184a043104398403184a043104398403184a043104398403184a043104398403184a0 box17503_6_gram988_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x439887a3a341403184a043104398403184a043104398403184a043104398403184a0 box17503_6_gram988_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x439887a3a341403184a043104398403184a0 box17503_6_gram988_run40_eq (box17503_6_gram988_run48_eq))))))

private def box17503_6_gram988_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram988_run48 0 0 1 10 (133628207861626) false).map Grid.toRows)
private def box17503_6_gram988_left : Option (Grid 11) := box17503_6_gram988_leftRows.map Grid.ofRows
private theorem box17503_6_gram988_left_eq : splitChild? row17503Orientation.signs box17503_6_gram988_run48 0 0 1 10 (133628207861626) false = box17503_6_gram988_left := by decide +kernel

private def box17503_6_gram988_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram988_run48 0 0 1 10 (133628207861626) true).map Grid.toRows)
private def box17503_6_gram988_right : Option (Grid 11) := box17503_6_gram988_rightRows.map Grid.ofRows
private theorem box17503_6_gram988_right_eq : splitChild? row17503Orientation.signs box17503_6_gram988_run48 0 0 1 10 (133628207861626) true = box17503_6_gram988_right := by decide +kernel

private def box17503_6_gram989_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram988_left.bind (run row17503Orientation.signs 2 0x817387a1))).map Grid.toRows)
private def box17503_6_gram989_run0 : Option (Grid 11) := box17503_6_gram989_run0Rows.map Grid.ofRows
private theorem box17503_6_gram989_run0_eq : (box17503_6_gram988_left.bind (run row17503Orientation.signs 2 0x817387a1)) = box17503_6_gram989_run0 := by decide +kernel

private theorem box17503_6_gram989_run : box17503_6_gram988_left.bind (run row17503Orientation.signs 2 0x817387a1) = box17503_6_gram989_run0 :=
  box17503_6_gram989_run0_eq

def box17503_6_gram989 : Tree 11 := .close 2 0x817387a1
private theorem box17503_6_gram989_checked : box17503_6_gram989.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram988_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram989_run (by decide +kernel)

private def box17503_6_gram990_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram988_right.bind (run row17503Orientation.signs 8 0x90769084607297629781923140313270723070a8729691849783718387a193814381923184a0918487a3a341a04184a04310))).map Grid.toRows)
private def box17503_6_gram990_run0 : Option (Grid 11) := box17503_6_gram990_run0Rows.map Grid.ofRows
private theorem box17503_6_gram990_run0_eq : (box17503_6_gram988_right.bind (run row17503Orientation.signs 8 0x90769084607297629781923140313270723070a8729691849783718387a193814381923184a0918487a3a341a04184a04310)) = box17503_6_gram990_run0 := by decide +kernel

private def box17503_6_gram990_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram990_run0.bind (run row17503Orientation.signs 8 0x90769084607297629781923140313270723070a8729691849783718387a193814381))).map Grid.toRows)
private def box17503_6_gram990_run8 : Option (Grid 11) := box17503_6_gram990_run8Rows.map Grid.ofRows
private theorem box17503_6_gram990_run8_eq : (box17503_6_gram990_run0.bind (run row17503Orientation.signs 8 0x90769084607297629781923140313270723070a8729691849783718387a193814381)) = box17503_6_gram990_run8 := by decide +kernel

private def box17503_6_gram990_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram990_run8.bind (run row17503Orientation.signs 8 0x907690846072976297819231403132707230))).map Grid.toRows)
private def box17503_6_gram990_run16 : Option (Grid 11) := box17503_6_gram990_run16Rows.map Grid.ofRows
private theorem box17503_6_gram990_run16_eq : (box17503_6_gram990_run8.bind (run row17503Orientation.signs 8 0x907690846072976297819231403132707230)) = box17503_6_gram990_run16 := by decide +kernel

private def box17503_6_gram990_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram990_run16.bind (run row17503Orientation.signs 1 0x9076))).map Grid.toRows)
private def box17503_6_gram990_run24 : Option (Grid 11) := box17503_6_gram990_run24Rows.map Grid.ofRows
private theorem box17503_6_gram990_run24_eq : (box17503_6_gram990_run16.bind (run row17503Orientation.signs 1 0x9076)) = box17503_6_gram990_run24 := by decide +kernel

private theorem box17503_6_gram990_run : box17503_6_gram988_right.bind (run row17503Orientation.signs 25 0x90769084607297629781923140313270723070a8729691849783718387a193814381923184a0918487a3a341a04184a04310) = box17503_6_gram990_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x90769084607297629781923140313270723070a8729691849783718387a193814381923184a0918487a3a341a04184a04310 box17503_6_gram990_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x90769084607297629781923140313270723070a8729691849783718387a193814381 box17503_6_gram990_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x907690846072976297819231403132707230 box17503_6_gram990_run16_eq (box17503_6_gram990_run24_eq)))

def box17503_6_gram990 : Tree 11 := .close 25 0x90769084607297629781923140313270723070a8729691849783718387a193814381923184a0918487a3a341a04184a04310
private theorem box17503_6_gram990_checked : box17503_6_gram990.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram988_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram990_run (by decide +kernel)

def box17503_6_gram988 : Tree 11 := .split 49 0x439887a3a341403184a043104398403184a043104398403184a043104398403184a043104398403184a043104398403184a043104398403184a0431043819031403184a0431093814381403184a0431091844031438184a0a380a0814081803184a0 1 10 (133628207861626) box17503_6_gram989 box17503_6_gram990
private theorem box17503_6_gram988_checked : box17503_6_gram988.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram986_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram988_run box17503_6_gram988_left_eq box17503_6_gram988_right_eq box17503_6_gram989_checked box17503_6_gram990_checked

def box17503_6_gram986 : Tree 11 := .split 3 0x40a1a081a083 1 8 (123295766157314) box17503_6_gram987 box17503_6_gram988
private theorem box17503_6_gram986_checked : box17503_6_gram986.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram980_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram986_run box17503_6_gram986_left_eq box17503_6_gram986_right_eq box17503_6_gram987_checked box17503_6_gram988_checked

def box17503_6_gram980 : Tree 11 := .split 2 0x51a4a041 8 10 (-19150761106381) box17503_6_gram981 box17503_6_gram986
private theorem box17503_6_gram980_checked : box17503_6_gram980.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram972_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram980_run box17503_6_gram980_left_eq box17503_6_gram980_right_eq box17503_6_gram981_checked box17503_6_gram986_checked

def box17503_6_gram972 : Tree 11 := .split 0 0x0 1 10 (120908491555488) box17503_6_gram973 box17503_6_gram980
theorem box17503_6_gram972_checked : box17503_6_gram972.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram971_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram972_run box17503_6_gram972_left_eq box17503_6_gram972_right_eq box17503_6_gram973_checked box17503_6_gram980_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
