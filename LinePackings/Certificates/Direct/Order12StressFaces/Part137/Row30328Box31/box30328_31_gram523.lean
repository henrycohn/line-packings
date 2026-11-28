module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box31.Bounds

/-! # Gram checks for row 30328 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_31_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram507_right.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_31_gram523_run0 : Option (Grid 12) := box30328_31_gram523_run0Rows.map Grid.ofRows
private theorem box30328_31_gram523_run0_eq : (box30328_31_gram507_right.bind (run row30328Orientation.signs 1 0xba75)) = box30328_31_gram523_run0 := by decide +kernel

private theorem box30328_31_gram523_run : box30328_31_gram507_right.bind (run row30328Orientation.signs 1 0xba75) = box30328_31_gram523_run0 :=
  box30328_31_gram523_run0_eq

private def box30328_31_gram523_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram523_run0 0 0 0 5 (153676122173985) false).map Grid.toRows)
private def box30328_31_gram523_left : Option (Grid 12) := box30328_31_gram523_leftRows.map Grid.ofRows
private theorem box30328_31_gram523_left_eq : splitChild? row30328Orientation.signs box30328_31_gram523_run0 0 0 0 5 (153676122173985) false = box30328_31_gram523_left := by decide +kernel

private def box30328_31_gram523_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram523_run0 0 0 0 5 (153676122173985) true).map Grid.toRows)
private def box30328_31_gram523_right : Option (Grid 12) := box30328_31_gram523_rightRows.map Grid.ofRows
private theorem box30328_31_gram523_right_eq : splitChild? row30328Orientation.signs box30328_31_gram523_run0 0 0 0 5 (153676122173985) true = box30328_31_gram523_right := by decide +kernel

private def box30328_31_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram523_left.bind (run row30328Orientation.signs 11 0x72b5b05272a0b2a6a0b5a672b05272b5b2a672a62150))).map Grid.toRows)
private def box30328_31_gram524_run0 : Option (Grid 12) := box30328_31_gram524_run0Rows.map Grid.ofRows
private theorem box30328_31_gram524_run0_eq : (box30328_31_gram523_left.bind (run row30328Orientation.signs 11 0x72b5b05272a0b2a6a0b5a672b05272b5b2a672a62150)) = box30328_31_gram524_run0 := by decide +kernel

private theorem box30328_31_gram524_run : box30328_31_gram523_left.bind (run row30328Orientation.signs 11 0x72b5b05272a0b2a6a0b5a672b05272b5b2a672a62150) = box30328_31_gram524_run0 :=
  box30328_31_gram524_run0_eq

private def box30328_31_gram524_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram524_run0 0 0 0 7 (108857933793623) false).map Grid.toRows)
private def box30328_31_gram524_left : Option (Grid 12) := box30328_31_gram524_leftRows.map Grid.ofRows
private theorem box30328_31_gram524_left_eq : splitChild? row30328Orientation.signs box30328_31_gram524_run0 0 0 0 7 (108857933793623) false = box30328_31_gram524_left := by decide +kernel

private def box30328_31_gram524_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram524_run0 0 0 0 7 (108857933793623) true).map Grid.toRows)
private def box30328_31_gram524_right : Option (Grid 12) := box30328_31_gram524_rightRows.map Grid.ofRows
private theorem box30328_31_gram524_right_eq : splitChild? row30328Orientation.signs box30328_31_gram524_run0 0 0 0 7 (108857933793623) true = box30328_31_gram524_right := by decide +kernel

private def box30328_31_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram524_left.bind (run row30328Orientation.signs 32 0x7265657375637263765353826372763265328250321063b853b782b680b680738653657272a0b37063703170531063b853a7a2b58675b27587656572a3723172607265b071b0b3a072a032a0a370a0b7b0a7a2b572b5b1a571a5b2756072b052a051a1b072a03120b210a0b7b0a7b052a051a120a0b7b3a7b2a6a672637272a03270))).map Grid.toRows)
private def box30328_31_gram525_run0 : Option (Grid 12) := box30328_31_gram525_run0Rows.map Grid.ofRows
private theorem box30328_31_gram525_run0_eq : (box30328_31_gram524_left.bind (run row30328Orientation.signs 32 0x7265657375637263765353826372763265328250321063b853b782b680b680738653657272a0b37063703170531063b853a7a2b58675b27587656572a3723172607265b071b0b3a072a032a0a370a0b7b0a7a2b572b5b1a571a5b2756072b052a051a1b072a03120b210a0b7b0a7b052a051a120a0b7b3a7b2a6a672637272a03270)) = box30328_31_gram525_run0 := by decide +kernel

private def box30328_31_gram525_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram525_run0.bind (run row30328Orientation.signs 32 0x7265657375637263765353826372763265328250321063b853b782b680b680738653657272a0b37063703170531063b853a7a2b58675b27587656572a37231726072))).map Grid.toRows)
private def box30328_31_gram525_run32 : Option (Grid 12) := box30328_31_gram525_run32Rows.map Grid.ofRows
private theorem box30328_31_gram525_run32_eq : (box30328_31_gram525_run0.bind (run row30328Orientation.signs 32 0x7265657375637263765353826372763265328250321063b853b782b680b680738653657272a0b37063703170531063b853a7a2b58675b27587656572a37231726072)) = box30328_31_gram525_run32 := by decide +kernel

private def box30328_31_gram525_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram525_run32.bind (run row30328Orientation.signs 1 0x7265))).map Grid.toRows)
private def box30328_31_gram525_run64 : Option (Grid 12) := box30328_31_gram525_run64Rows.map Grid.ofRows
private theorem box30328_31_gram525_run64_eq : (box30328_31_gram525_run32.bind (run row30328Orientation.signs 1 0x7265)) = box30328_31_gram525_run64 := by decide +kernel

private theorem box30328_31_gram525_run : box30328_31_gram524_left.bind (run row30328Orientation.signs 65 0x7265657375637263765353826372763265328250321063b853b782b680b680738653657272a0b37063703170531063b853a7a2b58675b27587656572a3723172607265b071b0b3a072a032a0a370a0b7b0a7a2b572b5b1a571a5b2756072b052a051a1b072a03120b210a0b7b0a7b052a051a120a0b7b3a7b2a6a672637272a03270) = box30328_31_gram525_run64 :=
  run_from_eq row30328Orientation.signs 32 33 0x7265657375637263765353826372763265328250321063b853b782b680b680738653657272a0b37063703170531063b853a7a2b58675b27587656572a3723172607265b071b0b3a072a032a0a370a0b7b0a7a2b572b5b1a571a5b2756072b052a051a1b072a03120b210a0b7b0a7b052a051a120a0b7b3a7b2a6a672637272a03270 box30328_31_gram525_run0_eq (run_from_eq row30328Orientation.signs 32 1 0x7265657375637263765353826372763265328250321063b853b782b680b680738653657272a0b37063703170531063b853a7a2b58675b27587656572a37231726072 box30328_31_gram525_run32_eq (box30328_31_gram525_run64_eq))

def box30328_31_gram525 : Tree 12 := .close 65 0x7265657375637263765353826372763265328250321063b853b782b680b680738653657272a0b37063703170531063b853a7a2b58675b27587656572a3723172607265b071b0b3a072a032a0a370a0b7b0a7a2b572b5b1a571a5b2756072b052a051a1b072a03120b210a0b7b0a7b052a051a120a0b7b3a7b2a6a672637272a03270
private theorem box30328_31_gram525_checked : box30328_31_gram525.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram524_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram525_run (by decide +kernel)

private def box30328_31_gram526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram524_right.bind (run row30328Orientation.signs 8 0xb0523120b2a6a073a672637232707230))).map Grid.toRows)
private def box30328_31_gram526_run0 : Option (Grid 12) := box30328_31_gram526_run0Rows.map Grid.ofRows
private theorem box30328_31_gram526_run0_eq : (box30328_31_gram524_right.bind (run row30328Orientation.signs 8 0xb0523120b2a6a073a672637232707230)) = box30328_31_gram526_run0 := by decide +kernel

private theorem box30328_31_gram526_run : box30328_31_gram524_right.bind (run row30328Orientation.signs 8 0xb0523120b2a6a073a672637232707230) = box30328_31_gram526_run0 :=
  box30328_31_gram526_run0_eq

private def box30328_31_gram526_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram526_run0 0 0 5 7 (-140781877456101) false).map Grid.toRows)
private def box30328_31_gram526_left : Option (Grid 12) := box30328_31_gram526_leftRows.map Grid.ofRows
private theorem box30328_31_gram526_left_eq : splitChild? row30328Orientation.signs box30328_31_gram526_run0 0 0 5 7 (-140781877456101) false = box30328_31_gram526_left := by decide +kernel

private def box30328_31_gram526_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram526_run0 0 0 5 7 (-140781877456101) true).map Grid.toRows)
private def box30328_31_gram526_right : Option (Grid 12) := box30328_31_gram526_rightRows.map Grid.ofRows
private theorem box30328_31_gram526_right_eq : splitChild? row30328Orientation.signs box30328_31_gram526_run0 0 0 5 7 (-140781877456101) true = box30328_31_gram526_right := by decide +kernel

private def box30328_31_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram526_left.bind (run row30328Orientation.signs 32 0x76535382653263b853b782b68653825363726532b3708230b3105310321063b853b78673b07380738753b3a063703170531063b8a3b753b7b1a5867565723172607271b0b3a072a032a0a3b7a0b7a2b572b571a5b052a051a1b0b3a0b2a0a0b7b0a7a2b5b1a5a372b052a051a1b0b2a072a03270a0b7b05272a0b3a7b0a7b2a6a0b5ba75))).map Grid.toRows)
private def box30328_31_gram527_run0 : Option (Grid 12) := box30328_31_gram527_run0Rows.map Grid.ofRows
private theorem box30328_31_gram527_run0_eq : (box30328_31_gram526_left.bind (run row30328Orientation.signs 32 0x76535382653263b853b782b68653825363726532b3708230b3105310321063b853b78673b07380738753b3a063703170531063b8a3b753b7b1a5867565723172607271b0b3a072a032a0a3b7a0b7a2b572b571a5b052a051a1b0b3a0b2a0a0b7b0a7a2b5b1a5a372b052a051a1b0b2a072a03270a0b7b05272a0b3a7b0a7b2a6a0b5ba75)) = box30328_31_gram527_run0 := by decide +kernel

private def box30328_31_gram527_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram527_run0.bind (run row30328Orientation.signs 32 0x76535382653263b853b782b68653825363726532b3708230b3105310321063b853b78673b07380738753b3a063703170531063b8a3b753b7b1a5867565723172607271b0))).map Grid.toRows)
private def box30328_31_gram527_run32 : Option (Grid 12) := box30328_31_gram527_run32Rows.map Grid.ofRows
private theorem box30328_31_gram527_run32_eq : (box30328_31_gram527_run0.bind (run row30328Orientation.signs 32 0x76535382653263b853b782b68653825363726532b3708230b3105310321063b853b78673b07380738753b3a063703170531063b8a3b753b7b1a5867565723172607271b0)) = box30328_31_gram527_run32 := by decide +kernel

private def box30328_31_gram527_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram527_run32.bind (run row30328Orientation.signs 2 0x76535382))).map Grid.toRows)
private def box30328_31_gram527_run64 : Option (Grid 12) := box30328_31_gram527_run64Rows.map Grid.ofRows
private theorem box30328_31_gram527_run64_eq : (box30328_31_gram527_run32.bind (run row30328Orientation.signs 2 0x76535382)) = box30328_31_gram527_run64 := by decide +kernel

private theorem box30328_31_gram527_run : box30328_31_gram526_left.bind (run row30328Orientation.signs 66 0x76535382653263b853b782b68653825363726532b3708230b3105310321063b853b78673b07380738753b3a063703170531063b8a3b753b7b1a5867565723172607271b0b3a072a032a0a3b7a0b7a2b572b571a5b052a051a1b0b3a0b2a0a0b7b0a7a2b5b1a5a372b052a051a1b0b2a072a03270a0b7b05272a0b3a7b0a7b2a6a0b5ba75) = box30328_31_gram527_run64 :=
  run_from_eq row30328Orientation.signs 32 34 0x76535382653263b853b782b68653825363726532b3708230b3105310321063b853b78673b07380738753b3a063703170531063b8a3b753b7b1a5867565723172607271b0b3a072a032a0a3b7a0b7a2b572b571a5b052a051a1b0b3a0b2a0a0b7b0a7a2b5b1a5a372b052a051a1b0b2a072a03270a0b7b05272a0b3a7b0a7b2a6a0b5ba75 box30328_31_gram527_run0_eq (run_from_eq row30328Orientation.signs 32 2 0x76535382653263b853b782b68653825363726532b3708230b3105310321063b853b78673b07380738753b3a063703170531063b8a3b753b7b1a5867565723172607271b0 box30328_31_gram527_run32_eq (box30328_31_gram527_run64_eq))

def box30328_31_gram527 : Tree 12 := .close 66 0x76535382653263b853b782b68653825363726532b3708230b3105310321063b853b78673b07380738753b3a063703170531063b8a3b753b7b1a5867565723172607271b0b3a072a032a0a3b7a0b7a2b572b571a5b052a051a1b0b3a0b2a0a0b7b0a7a2b5b1a5a372b052a051a1b0b2a072a03270a0b7b05272a0b3a7b0a7b2a6a0b5ba75
private theorem box30328_31_gram527_checked : box30328_31_gram527.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram526_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram527_run (by decide +kernel)

private def box30328_31_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram526_right.bind (run row30328Orientation.signs 32 0x5320321032a8a8b7a3b753b782b6876586536372653232a0b3703170531063b8a3b753b731b7a2b5b1a58675b275a175657271b0b3a072a0a370a0b7b0a7a2b572b5b1a571a5b052a051a120a0b7b3a7b2a6a2b5ba75))).map Grid.toRows)
private def box30328_31_gram528_run0 : Option (Grid 12) := box30328_31_gram528_run0Rows.map Grid.ofRows
private theorem box30328_31_gram528_run0_eq : (box30328_31_gram526_right.bind (run row30328Orientation.signs 32 0x5320321032a8a8b7a3b753b782b6876586536372653232a0b3703170531063b8a3b753b731b7a2b5b1a58675b275a175657271b0b3a072a0a370a0b7b0a7a2b572b5b1a571a5b052a051a120a0b7b3a7b2a6a2b5ba75)) = box30328_31_gram528_run0 := by decide +kernel

private def box30328_31_gram528_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram528_run0.bind (run row30328Orientation.signs 11 0x5320321032a8a8b7a3b753b782b68765865363726532))).map Grid.toRows)
private def box30328_31_gram528_run32 : Option (Grid 12) := box30328_31_gram528_run32Rows.map Grid.ofRows
private theorem box30328_31_gram528_run32_eq : (box30328_31_gram528_run0.bind (run row30328Orientation.signs 11 0x5320321032a8a8b7a3b753b782b68765865363726532)) = box30328_31_gram528_run32 := by decide +kernel

private theorem box30328_31_gram528_run : box30328_31_gram526_right.bind (run row30328Orientation.signs 43 0x5320321032a8a8b7a3b753b782b6876586536372653232a0b3703170531063b8a3b753b731b7a2b5b1a58675b275a175657271b0b3a072a0a370a0b7b0a7a2b572b5b1a571a5b052a051a120a0b7b3a7b2a6a2b5ba75) = box30328_31_gram528_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x5320321032a8a8b7a3b753b782b6876586536372653232a0b3703170531063b8a3b753b731b7a2b5b1a58675b275a175657271b0b3a072a0a370a0b7b0a7a2b572b5b1a571a5b052a051a120a0b7b3a7b2a6a2b5ba75 box30328_31_gram528_run0_eq (box30328_31_gram528_run32_eq)

def box30328_31_gram528 : Tree 12 := .close 43 0x5320321032a8a8b7a3b753b782b6876586536372653232a0b3703170531063b8a3b753b731b7a2b5b1a58675b275a175657271b0b3a072a0a370a0b7b0a7a2b572b5b1a571a5b052a051a120a0b7b3a7b2a6a2b5ba75
private theorem box30328_31_gram528_checked : box30328_31_gram528.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram526_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram528_run (by decide +kernel)

def box30328_31_gram526 : Tree 12 := .split 8 0xb0523120b2a6a073a672637232707230 5 7 (-140781877456101) box30328_31_gram527 box30328_31_gram528
private theorem box30328_31_gram526_checked : box30328_31_gram526.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram524_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram526_run box30328_31_gram526_left_eq box30328_31_gram526_right_eq box30328_31_gram527_checked box30328_31_gram528_checked

def box30328_31_gram524 : Tree 12 := .split 11 0x72b5b05272a0b2a6a0b5a672b05272b5b2a672a62150 0 7 (108857933793623) box30328_31_gram525 box30328_31_gram526
private theorem box30328_31_gram524_checked : box30328_31_gram524.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram523_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram524_run box30328_31_gram524_left_eq box30328_31_gram524_right_eq box30328_31_gram525_checked box30328_31_gram526_checked

private def box30328_31_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram523_right.bind (run row30328Orientation.signs 9 0x72b572a0b2a6a0b5a672b05272b5b2a62150))).map Grid.toRows)
private def box30328_31_gram529_run0 : Option (Grid 12) := box30328_31_gram529_run0Rows.map Grid.ofRows
private theorem box30328_31_gram529_run0_eq : (box30328_31_gram523_right.bind (run row30328Orientation.signs 9 0x72b572a0b2a6a0b5a672b05272b5b2a62150)) = box30328_31_gram529_run0 := by decide +kernel

private theorem box30328_31_gram529_run : box30328_31_gram523_right.bind (run row30328Orientation.signs 9 0x72b572a0b2a6a0b5a672b05272b5b2a62150) = box30328_31_gram529_run0 :=
  box30328_31_gram529_run0_eq

private def box30328_31_gram529_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram529_run0 0 0 0 7 (108857933793623) false).map Grid.toRows)
private def box30328_31_gram529_left : Option (Grid 12) := box30328_31_gram529_leftRows.map Grid.ofRows
private theorem box30328_31_gram529_left_eq : splitChild? row30328Orientation.signs box30328_31_gram529_run0 0 0 0 7 (108857933793623) false = box30328_31_gram529_left := by decide +kernel

private def box30328_31_gram529_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram529_run0 0 0 0 7 (108857933793623) true).map Grid.toRows)
private def box30328_31_gram529_right : Option (Grid 12) := box30328_31_gram529_rightRows.map Grid.ofRows
private theorem box30328_31_gram529_right_eq : splitChild? row30328Orientation.signs box30328_31_gram529_run0 0 0 0 7 (108857933793623) true = box30328_31_gram529_right := by decide +kernel

private def box30328_31_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram529_left.bind (run row30328Orientation.signs 10 0xb2a6b0a5a67272b5b052b2a6a672637272a03270))).map Grid.toRows)
private def box30328_31_gram530_run0 : Option (Grid 12) := box30328_31_gram530_run0Rows.map Grid.ofRows
private theorem box30328_31_gram530_run0_eq : (box30328_31_gram529_left.bind (run row30328Orientation.signs 10 0xb2a6b0a5a67272b5b052b2a6a672637272a03270)) = box30328_31_gram530_run0 := by decide +kernel

private theorem box30328_31_gram530_run : box30328_31_gram529_left.bind (run row30328Orientation.signs 10 0xb2a6b0a5a67272b5b052b2a6a672637272a03270) = box30328_31_gram530_run0 :=
  box30328_31_gram530_run0_eq

private def box30328_31_gram530_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram530_run0 0 0 5 7 (-140781877456101) false).map Grid.toRows)
private def box30328_31_gram530_left : Option (Grid 12) := box30328_31_gram530_leftRows.map Grid.ofRows
private theorem box30328_31_gram530_left_eq : splitChild? row30328Orientation.signs box30328_31_gram530_run0 0 0 5 7 (-140781877456101) false = box30328_31_gram530_left := by decide +kernel

private def box30328_31_gram530_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram530_run0 0 0 5 7 (-140781877456101) true).map Grid.toRows)
private def box30328_31_gram530_right : Option (Grid 12) := box30328_31_gram530_rightRows.map Grid.ofRows
private theorem box30328_31_gram530_right_eq : splitChild? row30328Orientation.signs box30328_31_gram530_run0 0 0 5 7 (-140781877456101) true = box30328_31_gram530_right := by decide +kernel

private def box30328_31_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram530_left.bind (run row30328Orientation.signs 32 0x765353825362653232a063b8a3b7658782b6a2b58675b275876572636572a07287326532a05172a0b3708730b31063b882b680b6a2b5b1a5b275a175867380738753b07171b082a072a063708230b3105310321063b8a0726072b052b071a05171b0b3a072a03170a8b7a2b5b1a58675b275a1758073a8536572a3723172a072b052a05187b0a1b071b0b2a072a032707210a0b7b3a7b0a7a2b572b5b1a571a5b275a175b052a051a1b071b0b2a072a0a2b5a0b5b1a571a5b0a58073b052a051a1b0b2a6a0b5b0a5ba75537071203120))).map Grid.toRows)
private def box30328_31_gram531_run0 : Option (Grid 12) := box30328_31_gram531_run0Rows.map Grid.ofRows
private theorem box30328_31_gram531_run0_eq : (box30328_31_gram530_left.bind (run row30328Orientation.signs 32 0x765353825362653232a063b8a3b7658782b6a2b58675b275876572636572a07287326532a05172a0b3708730b31063b882b680b6a2b5b1a5b275a175867380738753b07171b082a072a063708230b3105310321063b8a0726072b052b071a05171b0b3a072a03170a8b7a2b5b1a58675b275a1758073a8536572a3723172a072b052a05187b0a1b071b0b2a072a032707210a0b7b3a7b0a7a2b572b5b1a571a5b275a175b052a051a1b071b0b2a072a0a2b5a0b5b1a571a5b0a58073b052a051a1b0b2a6a0b5b0a5ba75537071203120)) = box30328_31_gram531_run0 := by decide +kernel

private def box30328_31_gram531_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram531_run0.bind (run row30328Orientation.signs 32 0x765353825362653232a063b8a3b7658782b6a2b58675b275876572636572a07287326532a05172a0b3708730b31063b882b680b6a2b5b1a5b275a175867380738753b07171b082a072a063708230b3105310321063b8a0726072b052b071a05171b0b3a072a03170a8b7a2b5b1a58675b275a1758073a8536572a3723172a072b052a05187b0a1b071b0b2a072a03270))).map Grid.toRows)
private def box30328_31_gram531_run32 : Option (Grid 12) := box30328_31_gram531_run32Rows.map Grid.ofRows
private theorem box30328_31_gram531_run32_eq : (box30328_31_gram531_run0.bind (run row30328Orientation.signs 32 0x765353825362653232a063b8a3b7658782b6a2b58675b275876572636572a07287326532a05172a0b3708730b31063b882b680b6a2b5b1a5b275a175867380738753b07171b082a072a063708230b3105310321063b8a0726072b052b071a05171b0b3a072a03170a8b7a2b5b1a58675b275a1758073a8536572a3723172a072b052a05187b0a1b071b0b2a072a03270)) = box30328_31_gram531_run32 := by decide +kernel

private def box30328_31_gram531_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram531_run32.bind (run row30328Orientation.signs 32 0x765353825362653232a063b8a3b7658782b6a2b58675b275876572636572a07287326532a05172a0b3708730b31063b882b680b6a2b5b1a5b275a175867380738753b07171b082a072a063708230b310))).map Grid.toRows)
private def box30328_31_gram531_run64 : Option (Grid 12) := box30328_31_gram531_run64Rows.map Grid.ofRows
private theorem box30328_31_gram531_run64_eq : (box30328_31_gram531_run32.bind (run row30328Orientation.signs 32 0x765353825362653232a063b8a3b7658782b6a2b58675b275876572636572a07287326532a05172a0b3708730b31063b882b680b6a2b5b1a5b275a175867380738753b07171b082a072a063708230b310)) = box30328_31_gram531_run64 := by decide +kernel

private def box30328_31_gram531_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram531_run64.bind (run row30328Orientation.signs 8 0x765353825362653232a063b8a3b76587))).map Grid.toRows)
private def box30328_31_gram531_run96 : Option (Grid 12) := box30328_31_gram531_run96Rows.map Grid.ofRows
private theorem box30328_31_gram531_run96_eq : (box30328_31_gram531_run64.bind (run row30328Orientation.signs 8 0x765353825362653232a063b8a3b76587)) = box30328_31_gram531_run96 := by decide +kernel

private theorem box30328_31_gram531_run : box30328_31_gram530_left.bind (run row30328Orientation.signs 104 0x765353825362653232a063b8a3b7658782b6a2b58675b275876572636572a07287326532a05172a0b3708730b31063b882b680b6a2b5b1a5b275a175867380738753b07171b082a072a063708230b3105310321063b8a0726072b052b071a05171b0b3a072a03170a8b7a2b5b1a58675b275a1758073a8536572a3723172a072b052a05187b0a1b071b0b2a072a032707210a0b7b3a7b0a7a2b572b5b1a571a5b275a175b052a051a1b071b0b2a072a0a2b5a0b5b1a571a5b0a58073b052a051a1b0b2a6a0b5b0a5ba75537071203120) = box30328_31_gram531_run96 :=
  run_from_eq row30328Orientation.signs 32 72 0x765353825362653232a063b8a3b7658782b6a2b58675b275876572636572a07287326532a05172a0b3708730b31063b882b680b6a2b5b1a5b275a175867380738753b07171b082a072a063708230b3105310321063b8a0726072b052b071a05171b0b3a072a03170a8b7a2b5b1a58675b275a1758073a8536572a3723172a072b052a05187b0a1b071b0b2a072a032707210a0b7b3a7b0a7a2b572b5b1a571a5b275a175b052a051a1b071b0b2a072a0a2b5a0b5b1a571a5b0a58073b052a051a1b0b2a6a0b5b0a5ba75537071203120 box30328_31_gram531_run0_eq (run_from_eq row30328Orientation.signs 32 40 0x765353825362653232a063b8a3b7658782b6a2b58675b275876572636572a07287326532a05172a0b3708730b31063b882b680b6a2b5b1a5b275a175867380738753b07171b082a072a063708230b3105310321063b8a0726072b052b071a05171b0b3a072a03170a8b7a2b5b1a58675b275a1758073a8536572a3723172a072b052a05187b0a1b071b0b2a072a03270 box30328_31_gram531_run32_eq (run_from_eq row30328Orientation.signs 32 8 0x765353825362653232a063b8a3b7658782b6a2b58675b275876572636572a07287326532a05172a0b3708730b31063b882b680b6a2b5b1a5b275a175867380738753b07171b082a072a063708230b310 box30328_31_gram531_run64_eq (box30328_31_gram531_run96_eq)))

def box30328_31_gram531 : Tree 12 := .close 104 0x765353825362653232a063b8a3b7658782b6a2b58675b275876572636572a07287326532a05172a0b3708730b31063b882b680b6a2b5b1a5b275a175867380738753b07171b082a072a063708230b3105310321063b8a0726072b052b071a05171b0b3a072a03170a8b7a2b5b1a58675b275a1758073a8536572a3723172a072b052a05187b0a1b071b0b2a072a032707210a0b7b3a7b0a7a2b572b5b1a571a5b275a175b052a051a1b071b0b2a072a0a2b5a0b5b1a571a5b0a58073b052a051a1b0b2a6a0b5b0a5ba75537071203120
private theorem box30328_31_gram531_checked : box30328_31_gram531.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram530_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram531_run (by decide +kernel)

private def box30328_31_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram530_right.bind (run row30328Orientation.signs 32 0x763063b88673607360a2a6b0b3706370b31063b8a0b7b0a7a2b58675b2758765657231726072b052a051b3a072a032a0a370b210a0b7b3a7b0a7a2b572b5b1a571a5b275a175b052a05172a0a1207120a0b7b2a6a2b572b571a5ba75a1b0))).map Grid.toRows)
private def box30328_31_gram532_run0 : Option (Grid 12) := box30328_31_gram532_run0Rows.map Grid.ofRows
private theorem box30328_31_gram532_run0_eq : (box30328_31_gram530_right.bind (run row30328Orientation.signs 32 0x763063b88673607360a2a6b0b3706370b31063b8a0b7b0a7a2b58675b2758765657231726072b052a051b3a072a032a0a370b210a0b7b3a7b0a7a2b572b5b1a571a5b275a175b052a05172a0a1207120a0b7b2a6a2b572b571a5ba75a1b0)) = box30328_31_gram532_run0 := by decide +kernel

private def box30328_31_gram532_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram532_run0.bind (run row30328Orientation.signs 15 0x763063b88673607360a2a6b0b3706370b31063b8a0b7b0a7a2b58675b275))).map Grid.toRows)
private def box30328_31_gram532_run32 : Option (Grid 12) := box30328_31_gram532_run32Rows.map Grid.ofRows
private theorem box30328_31_gram532_run32_eq : (box30328_31_gram532_run0.bind (run row30328Orientation.signs 15 0x763063b88673607360a2a6b0b3706370b31063b8a0b7b0a7a2b58675b275)) = box30328_31_gram532_run32 := by decide +kernel

private theorem box30328_31_gram532_run : box30328_31_gram530_right.bind (run row30328Orientation.signs 47 0x763063b88673607360a2a6b0b3706370b31063b8a0b7b0a7a2b58675b2758765657231726072b052a051b3a072a032a0a370b210a0b7b3a7b0a7a2b572b5b1a571a5b275a175b052a05172a0a1207120a0b7b2a6a2b572b571a5ba75a1b0) = box30328_31_gram532_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0x763063b88673607360a2a6b0b3706370b31063b8a0b7b0a7a2b58675b2758765657231726072b052a051b3a072a032a0a370b210a0b7b3a7b0a7a2b572b5b1a571a5b275a175b052a05172a0a1207120a0b7b2a6a2b572b571a5ba75a1b0 box30328_31_gram532_run0_eq (box30328_31_gram532_run32_eq)

def box30328_31_gram532 : Tree 12 := .close 47 0x763063b88673607360a2a6b0b3706370b31063b8a0b7b0a7a2b58675b2758765657231726072b052a051b3a072a032a0a370b210a0b7b3a7b0a7a2b572b5b1a571a5b275a175b052a05172a0a1207120a0b7b2a6a2b572b571a5ba75a1b0
private theorem box30328_31_gram532_checked : box30328_31_gram532.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram530_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram532_run (by decide +kernel)

def box30328_31_gram530 : Tree 12 := .split 10 0xb2a6b0a5a67272b5b052b2a6a672637272a03270 5 7 (-140781877456101) box30328_31_gram531 box30328_31_gram532
private theorem box30328_31_gram530_checked : box30328_31_gram530.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram529_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram530_run box30328_31_gram530_left_eq box30328_31_gram530_right_eq box30328_31_gram531_checked box30328_31_gram532_checked

private def box30328_31_gram533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram529_right.bind (run row30328Orientation.signs 32 0xa2b5a0b5b052b2a072a0a2b5a0b5b052b2a0a2b5a0b5b0a5b2a0b052b2a0a2b5a0b5b052b2a0a0b5b0a5b052b2a0a0b5b052b2a0a0b5b0a5a0736372b05232707230))).map Grid.toRows)
private def box30328_31_gram533_run0 : Option (Grid 12) := box30328_31_gram533_run0Rows.map Grid.ofRows
private theorem box30328_31_gram533_run0_eq : (box30328_31_gram529_right.bind (run row30328Orientation.signs 32 0xa2b5a0b5b052b2a072a0a2b5a0b5b052b2a0a2b5a0b5b0a5b2a0b052b2a0a2b5a0b5b052b2a0a0b5b0a5b052b2a0a0b5b052b2a0a0b5b0a5a0736372b05232707230)) = box30328_31_gram533_run0 := by decide +kernel

private def box30328_31_gram533_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram533_run0.bind (run row30328Orientation.signs 1 0xa2b5))).map Grid.toRows)
private def box30328_31_gram533_run32 : Option (Grid 12) := box30328_31_gram533_run32Rows.map Grid.ofRows
private theorem box30328_31_gram533_run32_eq : (box30328_31_gram533_run0.bind (run row30328Orientation.signs 1 0xa2b5)) = box30328_31_gram533_run32 := by decide +kernel

private theorem box30328_31_gram533_run : box30328_31_gram529_right.bind (run row30328Orientation.signs 33 0xa2b5a0b5b052b2a072a0a2b5a0b5b052b2a0a2b5a0b5b0a5b2a0b052b2a0a2b5a0b5b052b2a0a0b5b0a5b052b2a0a0b5b052b2a0a0b5b0a5a0736372b05232707230) = box30328_31_gram533_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0xa2b5a0b5b052b2a072a0a2b5a0b5b052b2a0a2b5a0b5b0a5b2a0b052b2a0a2b5a0b5b052b2a0a0b5b0a5b052b2a0a0b5b052b2a0a0b5b0a5a0736372b05232707230 box30328_31_gram533_run0_eq (box30328_31_gram533_run32_eq)

private def box30328_31_gram533_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram533_run32 0 0 5 7 (-140781877456101) false).map Grid.toRows)
private def box30328_31_gram533_left : Option (Grid 12) := box30328_31_gram533_leftRows.map Grid.ofRows
private theorem box30328_31_gram533_left_eq : splitChild? row30328Orientation.signs box30328_31_gram533_run32 0 0 5 7 (-140781877456101) false = box30328_31_gram533_left := by decide +kernel

private def box30328_31_gram533_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram533_run32 0 0 5 7 (-140781877456101) true).map Grid.toRows)
private def box30328_31_gram533_right : Option (Grid 12) := box30328_31_gram533_rightRows.map Grid.ofRows
private theorem box30328_31_gram533_right_eq : splitChild? row30328Orientation.signs box30328_31_gram533_run32 0 0 5 7 (-140781877456101) true = box30328_31_gram533_right := by decide +kernel

private def box30328_31_gram534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram533_left.bind (run row30328Orientation.signs 32 0x807676858675876580736073605265b08730652063b887656073865380526052653263b882b6867380738753825382a063705310321063b8a2b58073a85387b086a0b3a03170531053b78073a853a3723172b052605287b0a6b071b0b3a0b2a072a032a0531053b7a2b5a0b5a87580736572a3723172b052605271b0b3a0b2a072a032a082307120a8b7a2b572b5a0b571a56572a372b05287b0a1b0b2a072a032a0a370b3a7a2b5a0b5b0a5ba758073))).map Grid.toRows)
private def box30328_31_gram534_run0 : Option (Grid 12) := box30328_31_gram534_run0Rows.map Grid.ofRows
private theorem box30328_31_gram534_run0_eq : (box30328_31_gram533_left.bind (run row30328Orientation.signs 32 0x807676858675876580736073605265b08730652063b887656073865380526052653263b882b6867380738753825382a063705310321063b8a2b58073a85387b086a0b3a03170531053b78073a853a3723172b052605287b0a6b071b0b3a0b2a072a032a0531053b7a2b5a0b5a87580736572a3723172b052605271b0b3a0b2a072a032a082307120a8b7a2b572b5a0b571a56572a372b05287b0a1b0b2a072a032a0a370b3a7a2b5a0b5b0a5ba758073)) = box30328_31_gram534_run0 := by decide +kernel

private def box30328_31_gram534_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram534_run0.bind (run row30328Orientation.signs 32 0x807676858675876580736073605265b08730652063b887656073865380526052653263b882b6867380738753825382a063705310321063b8a2b58073a85387b086a0b3a03170531053b78073a853a3723172b052605287b0a6b071b0b3a0b2a072a032a0531053b7a2b5a0b5a8758073))).map Grid.toRows)
private def box30328_31_gram534_run32 : Option (Grid 12) := box30328_31_gram534_run32Rows.map Grid.ofRows
private theorem box30328_31_gram534_run32_eq : (box30328_31_gram534_run0.bind (run row30328Orientation.signs 32 0x807676858675876580736073605265b08730652063b887656073865380526052653263b882b6867380738753825382a063705310321063b8a2b58073a85387b086a0b3a03170531053b78073a853a3723172b052605287b0a6b071b0b3a0b2a072a032a0531053b7a2b5a0b5a8758073)) = box30328_31_gram534_run32 := by decide +kernel

private def box30328_31_gram534_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram534_run32.bind (run row30328Orientation.signs 24 0x807676858675876580736073605265b08730652063b887656073865380526052653263b882b6867380738753825382a0))).map Grid.toRows)
private def box30328_31_gram534_run64 : Option (Grid 12) := box30328_31_gram534_run64Rows.map Grid.ofRows
private theorem box30328_31_gram534_run64_eq : (box30328_31_gram534_run32.bind (run row30328Orientation.signs 24 0x807676858675876580736073605265b08730652063b887656073865380526052653263b882b6867380738753825382a0)) = box30328_31_gram534_run64 := by decide +kernel

private theorem box30328_31_gram534_run : box30328_31_gram533_left.bind (run row30328Orientation.signs 88 0x807676858675876580736073605265b08730652063b887656073865380526052653263b882b6867380738753825382a063705310321063b8a2b58073a85387b086a0b3a03170531053b78073a853a3723172b052605287b0a6b071b0b3a0b2a072a032a0531053b7a2b5a0b5a87580736572a3723172b052605271b0b3a0b2a072a032a082307120a8b7a2b572b5a0b571a56572a372b05287b0a1b0b2a072a032a0a370b3a7a2b5a0b5b0a5ba758073) = box30328_31_gram534_run64 :=
  run_from_eq row30328Orientation.signs 32 56 0x807676858675876580736073605265b08730652063b887656073865380526052653263b882b6867380738753825382a063705310321063b8a2b58073a85387b086a0b3a03170531053b78073a853a3723172b052605287b0a6b071b0b3a0b2a072a032a0531053b7a2b5a0b5a87580736572a3723172b052605271b0b3a0b2a072a032a082307120a8b7a2b572b5a0b571a56572a372b05287b0a1b0b2a072a032a0a370b3a7a2b5a0b5b0a5ba758073 box30328_31_gram534_run0_eq (run_from_eq row30328Orientation.signs 32 24 0x807676858675876580736073605265b08730652063b887656073865380526052653263b882b6867380738753825382a063705310321063b8a2b58073a85387b086a0b3a03170531053b78073a853a3723172b052605287b0a6b071b0b3a0b2a072a032a0531053b7a2b5a0b5a8758073 box30328_31_gram534_run32_eq (box30328_31_gram534_run64_eq))

def box30328_31_gram534 : Tree 12 := .close 88 0x807676858675876580736073605265b08730652063b887656073865380526052653263b882b6867380738753825382a063705310321063b8a2b58073a85387b086a0b3a03170531053b78073a853a3723172b052605287b0a6b071b0b3a0b2a072a032a0531053b7a2b5a0b5a87580736572a3723172b052605271b0b3a0b2a072a032a082307120a8b7a2b572b5a0b571a56572a372b05287b0a1b0b2a072a032a0a370b3a7a2b5a0b5b0a5ba758073
private theorem box30328_31_gram534_checked : box30328_31_gram534.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram533_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram534_run (by decide +kernel)

private def box30328_31_gram535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram533_right.bind (run row30328Orientation.signs 32 0x82b7b2a772868276a2b5768572858675b27582758765726387327632653265b0637087305310321063b882b680b660738653b0526532b3a032a063703170531063b853b7a2b5a0b571a58675b275a17580736572a37231726072b05271b0b3a082a072a032a082b6a2b5a0b5b1a571a5a8758675b27587658073a372b052a1b072a032a071203120a8b765a7b3a7b0a787b5a2b572b5a0b5b1a5ba75b2756572a372b052a1b0b2a072a03270))).map Grid.toRows)
private def box30328_31_gram535_run0 : Option (Grid 12) := box30328_31_gram535_run0Rows.map Grid.ofRows
private theorem box30328_31_gram535_run0_eq : (box30328_31_gram533_right.bind (run row30328Orientation.signs 32 0x82b7b2a772868276a2b5768572858675b27582758765726387327632653265b0637087305310321063b882b680b660738653b0526532b3a032a063703170531063b853b7a2b5a0b571a58675b275a17580736572a37231726072b05271b0b3a082a072a032a082b6a2b5a0b5b1a571a5a8758675b27587658073a372b052a1b072a032a071203120a8b765a7b3a7b0a787b5a2b572b5a0b5b1a5ba75b2756572a372b052a1b0b2a072a03270)) = box30328_31_gram535_run0 := by decide +kernel

private def box30328_31_gram535_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram535_run0.bind (run row30328Orientation.signs 32 0x82b7b2a772868276a2b5768572858675b27582758765726387327632653265b0637087305310321063b882b680b660738653b0526532b3a032a063703170531063b853b7a2b5a0b571a58675b275a17580736572a37231726072b05271b0b3a082a072a032a082b6a2b5a0b5))).map Grid.toRows)
private def box30328_31_gram535_run32 : Option (Grid 12) := box30328_31_gram535_run32Rows.map Grid.ofRows
private theorem box30328_31_gram535_run32_eq : (box30328_31_gram535_run0.bind (run row30328Orientation.signs 32 0x82b7b2a772868276a2b5768572858675b27582758765726387327632653265b0637087305310321063b882b680b660738653b0526532b3a032a063703170531063b853b7a2b5a0b571a58675b275a17580736572a37231726072b05271b0b3a082a072a032a082b6a2b5a0b5)) = box30328_31_gram535_run32 := by decide +kernel

private def box30328_31_gram535_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram535_run32.bind (run row30328Orientation.signs 22 0x82b7b2a772868276a2b5768572858675b27582758765726387327632653265b0637087305310321063b882b6))).map Grid.toRows)
private def box30328_31_gram535_run64 : Option (Grid 12) := box30328_31_gram535_run64Rows.map Grid.ofRows
private theorem box30328_31_gram535_run64_eq : (box30328_31_gram535_run32.bind (run row30328Orientation.signs 22 0x82b7b2a772868276a2b5768572858675b27582758765726387327632653265b0637087305310321063b882b6)) = box30328_31_gram535_run64 := by decide +kernel

private theorem box30328_31_gram535_run : box30328_31_gram533_right.bind (run row30328Orientation.signs 86 0x82b7b2a772868276a2b5768572858675b27582758765726387327632653265b0637087305310321063b882b680b660738653b0526532b3a032a063703170531063b853b7a2b5a0b571a58675b275a17580736572a37231726072b05271b0b3a082a072a032a082b6a2b5a0b5b1a571a5a8758675b27587658073a372b052a1b072a032a071203120a8b765a7b3a7b0a787b5a2b572b5a0b5b1a5ba75b2756572a372b052a1b0b2a072a03270) = box30328_31_gram535_run64 :=
  run_from_eq row30328Orientation.signs 32 54 0x82b7b2a772868276a2b5768572858675b27582758765726387327632653265b0637087305310321063b882b680b660738653b0526532b3a032a063703170531063b853b7a2b5a0b571a58675b275a17580736572a37231726072b05271b0b3a082a072a032a082b6a2b5a0b5b1a571a5a8758675b27587658073a372b052a1b072a032a071203120a8b765a7b3a7b0a787b5a2b572b5a0b5b1a5ba75b2756572a372b052a1b0b2a072a03270 box30328_31_gram535_run0_eq (run_from_eq row30328Orientation.signs 32 22 0x82b7b2a772868276a2b5768572858675b27582758765726387327632653265b0637087305310321063b882b680b660738653b0526532b3a032a063703170531063b853b7a2b5a0b571a58675b275a17580736572a37231726072b05271b0b3a082a072a032a082b6a2b5a0b5 box30328_31_gram535_run32_eq (box30328_31_gram535_run64_eq))

def box30328_31_gram535 : Tree 12 := .close 86 0x82b7b2a772868276a2b5768572858675b27582758765726387327632653265b0637087305310321063b882b680b660738653b0526532b3a032a063703170531063b853b7a2b5a0b571a58675b275a17580736572a37231726072b05271b0b3a082a072a032a082b6a2b5a0b5b1a571a5a8758675b27587658073a372b052a1b072a032a071203120a8b765a7b3a7b0a787b5a2b572b5a0b5b1a5ba75b2756572a372b052a1b0b2a072a03270
private theorem box30328_31_gram535_checked : box30328_31_gram535.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram533_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram535_run (by decide +kernel)

def box30328_31_gram533 : Tree 12 := .split 33 0xa2b5a0b5b052b2a072a0a2b5a0b5b052b2a0a2b5a0b5b0a5b2a0b052b2a0a2b5a0b5b052b2a0a0b5b0a5b052b2a0a0b5b052b2a0a0b5b0a5a0736372b05232707230 5 7 (-140781877456101) box30328_31_gram534 box30328_31_gram535
private theorem box30328_31_gram533_checked : box30328_31_gram533.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram529_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram533_run box30328_31_gram533_left_eq box30328_31_gram533_right_eq box30328_31_gram534_checked box30328_31_gram535_checked

def box30328_31_gram529 : Tree 12 := .split 9 0x72b572a0b2a6a0b5a672b05272b5b2a62150 0 7 (108857933793623) box30328_31_gram530 box30328_31_gram533
private theorem box30328_31_gram529_checked : box30328_31_gram529.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram523_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram529_run box30328_31_gram529_left_eq box30328_31_gram529_right_eq box30328_31_gram530_checked box30328_31_gram533_checked

def box30328_31_gram523 : Tree 12 := .split 1 0xba75 0 5 (153676122173985) box30328_31_gram524 box30328_31_gram529
theorem box30328_31_gram523_checked : box30328_31_gram523.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram507_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram523_run box30328_31_gram523_left_eq box30328_31_gram523_right_eq box30328_31_gram524_checked box30328_31_gram529_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
